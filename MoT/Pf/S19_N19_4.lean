import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.N13_1FinUniq
import IGBlueprint.Lib.N34_4BandLiftProof
import IGBlueprint.Lib.N36_2FinWidSwp
import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S32Walls
import IGBlueprint.S76WeldingData
import MoT.Sec19N4
import MoT.SrfCut
import MoT.SfcLength

/-!
# Node 19.N19.4, first half: the walk in the chart of a block

Text: Section 19, proof of Lemma 19.2; reading node N19.4: "The walk of colour `i` from `z` stays in `F_0` (it does not
cross the wall, N18.1) and in the closed block (the block is left only through its closing point, which is not reached
before the merger)."

`n19_4_walk` is proved from the following named inputs, none of which is proved here.

* `StaysInBlocks`: the clause "stays in the closed block" of `JNH.n19_3_blocks`, at time `0`.
* `BlocksArePieces`: every block of a half is a piece cut out by the root walls (from `n19_1_pieces`).
* `MarkedCharts`, `BankPoints`, `FillingFacts`: the rows `n19_8_marks`, `n19_8_banks`, `n19_8_filling` of 19.N19.8.
* `WalkArc`: what `walk_arc` gives: the walk up to the merger is carried in the chart by an arc which ends at
  `x_i(u)`. It is the identification of the walk with the ray of the field recovered from the filling.
  `walkArc_of` derives it from the statement of `walk_arc`.

The deterministic core is `walk_good`: the conclusion at one good time of one good realization.

Also used, from the files of the model: `lemma18_1` (through `GoodWalks`), `n17_1_balls`, `Pf.S17_N17_3.quantum_clock`.

No chart is assumed injective on the boundary: that is false for `2 < γ² < 4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_4

open MoT MoT.Sfc IGBlueprint.Lib
open MoT.S19 (BlockChart axisSet axisEnd chartSide)

attribute [local instance] sphMetric sph_secondCountable

/-! ### The named inputs -/

section
variable (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)

/-- Between two times of a block the curve stays in the closed block. -/
def StaysInBlocks : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (U : Set Sph), IsComp (onSphere (win (halfImage η 0 e))) U →
      ∀ s₁ s₂ s : ℝ, 0 < s₁ → pt (η.η (e.sign * s₁)) ∈ U → pt (η.η (e.sign * s₂)) ∈ U → s ∈ Icc s₁ s₂ →
        pt (η.η (e.sign * s)) ∈ closure U

/-- Every block of a half is a piece cut out by the root walls. -/
def BlocksArePieces : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (V : Region), IsComp (onSphere (win (halfImage η 0 e))) V →
      ∃ p : Piece, IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p ∧ p.U = V

/-- `n19_8_marks`: a block chart and the chart of the piece differ by a dilation. -/
def MarkedCharts : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
      IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
      IsComp (onSphere (win (halfImage η 0 e))) p.U → BlockChart (outward η 0 e) p.U f b →
      ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half)

/-- `n19_8_banks`: bank points with one preimage which are not limits of the rest of the half. -/
def BankPoints : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (V : Region) (f : SphereMap) (y z : Sph), IsComp (onSphere (win (halfImage η 0 e))) V →
      ChordChart f V y z → ∀ (σ : Side) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ →
        ∃ r ∈ Ioo r₁ r₂, (∀ w ∈ closure half, f w = f (realPt (σ.sign * r)) → w = realPt (σ.sign * r)) ∧
          f (realPt (σ.sign * r)) ∉ closure (pt '' halfImage η 0 e \ closure V)

/-- `n19_8_filling`: the filling of a block in the chart. -/
def FillingFacts : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
      BlockChart (outward η 0 e) V f b →
        b.times pole = {1} ∧ RayStart b ∧ (∀ (σ : Side), ∀ u ∈ Ioo (0 : ℝ) 1, 0 < axisEnd b u σ) ∧
          ∀ (σ : Side), ∀ u ∈ Ioo (0 : ℝ) 1, ∀ r₁, 0 ≤ r₁ → r₁ < axisEnd b u σ →
            ∃ r ∈ Ioo r₁ (axisEnd b u σ), realPt (σ.sign * r) ∉ b.run '' Icc u 1

/-- What `walk_arc` gives: the walk up to the merger is carried by an arc in the chart which ends at `x_i(u)`. -/
def WalkArc : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
      BlockChart (outward η 0 e) V f b → ∀ i : Side,
      ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
        ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
          let B := walk (γ ^ 2) η (e.sign * s) i
          let σ := chartSide e i
          ∃ α : Curve, α.trace ⊆ closure half ∧ α.finish = realPt (σ.sign * axisEnd b u σ) ∧
            α.map f = B.part 0 (B.merger (walk (γ ^ 2) η 0 i)).1

end

/-! ### General facts on curves -/

theorem run_coe (c : Curve) (t : unitInterval) : c.run t = c.rep t := by
  unfold Curve.run
  rw [dif_pos t.2]

theorem continuous_run' (c : Curve) : Continuous c.run := IGBlueprint.Lib.N17_2Window.continuous_run c

/-- A curve given by a continuous formula is the class of this formula. -/
theorem ofFun_eq {F : ℝ → Sph} (q : RawCurve) (hq : ∀ t : unitInterval, q t = F t) : Curve.ofFun F = Curve.ofRaw q :=
  N1_2.ofFun_eq_ofRaw hq

/-- The trace of a piece of a curve. -/
theorem trace_part (c : Curve) {a b : ℝ} (hab : a ≤ b) : (c.part a b).trace = c.run '' Icc a b := by
  let q : RawCurve := ⟨fun t => c.run (a + (b - a) * t), (continuous_run' c).comp (by fun_prop)⟩
  have h1 : c.part a b = Curve.ofRaw q := ofFun_eq q fun _ => rfl
  have h2 : (Curve.ofRaw q).trace = range q := by
    have h3 : (Curve.ofRaw q).trace = (fun t => (Curve.ofRaw q).run t) '' unitInterval := rfl
    rw [h3]
    exact IGBlueprint.Lib.N19_2.trace_ofRaw q
  rw [h1, h2]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    refine ⟨a + (b - a) * t, ⟨?_, ?_⟩, rfl⟩
    · nlinarith [t.2.1]
    · nlinarith [t.2.2]
  · rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le hab with h | h
    · refine ⟨0, show c.run _ = c.run t from ?_⟩
      have : t = a := le_antisymm (h ▸ ht.2) ht.1
      rw [this, ← h]; simp
    have hb : (t - a) / (b - a) ∈ unitInterval :=
      ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
    refine ⟨⟨_, hb⟩, show c.run _ = c.run t from ?_⟩
    congr 1
    show a + (b - a) * ((t - a) / (b - a)) = t
    rw [mul_div_cancel₀ _ (by linarith : b - a ≠ 0)]; ring

theorem le_swap_of_isLeast {A B : Curve} {m m' : ℝ × ℝ} (hm : IsLeast (B.tailPairs A) m)
    (hm' : IsLeast (A.tailPairs B) m') : m' = (m.2, m.1) := by
  have sw : ∀ (C D : Curve) (p : ℝ × ℝ), p ∈ C.tailPairs D → (p.2, p.1) ∈ D.tailPairs C := fun C D p hp =>
    ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  have h1 := hm'.2 (sw _ _ _ hm.1)
  have h2 := hm.2 (sw _ _ _ hm'.1)
  exact Prod.ext (le_antisymm h1.1 h2.2) (le_antisymm h1.2 h2.1)

/-! ### The theorem for one good time -/

/-- The outward curve of a half of a proper contour. -/
theorem outward_raw {c : Contour} (hc : c.proper) (e : Side) :
    ∃ pG : RawCurve, outward c 0 e = Curve.ofRaw pG ∧ (∀ q : unitInterval, (q : ℝ) < 1 →
      pG q = pt (c.η (e.sign * (q / (1 - q))))) ∧ ∀ q : unitInterval, ¬ (q : ℝ) < 1 → pG q = pole := by
  set F : ℝ → Sph := fun t => if t < 1 then pt (c.η (0 + e.sign * t / (1 - t))) else pole with hF
  have hcont : ContinuousOn F unitInterval := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h1 | h1
    · have : F =ᶠ[𝓝 t] fun t => pt (c.η (0 + e.sign * t / (1 - t))) := by
        filter_upwards [gt_mem_nhds h1] with x hx
        rw [hF]; exact if_pos hx
      refine (ContinuousAt.congr ?_ this.symm).continuousWithinAt
      exact OnePoint.continuous_coe.continuousAt.comp (hc.1.continuousAt.comp
        (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (by simp; linarith))))
    · have h2 : F t = pole := by rw [hF]; exact if_neg (by rw [h1]; exact lt_irrefl _)
      rw [← continuousWithinAt_diff_self, ContinuousWithinAt, h2]
      have h3 : 𝓝[unitInterval \ {t}] t ≤ 𝓝[<] (1 : ℝ) := by
        rw [h1]
        exact nhdsWithin_mono _ fun x hx => lt_of_le_of_ne hx.1.2 hx.2
      refine Tendsto.mono_left ?_ h3
      have hden : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
          exact show (0 : ℝ) < 1 - x by linarith
      have hq : Tendsto (fun x : ℝ => x / (1 - x)) (𝓝[<] 1) atTop := by
        have h4 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hden
        exact (tendsto_id.mono_left nhdsWithin_le_nhds).pos_mul_atTop one_pos h4
      have hev : F =ᶠ[𝓝[<] 1] fun x => pt (c.η (e.sign * (x / (1 - x)))) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
        rw [hF]; simp only [if_pos hx, zero_add, mul_div_assoc]
      refine Tendsto.congr' hev.symm ?_
      cases e with
      | left =>
        have h5 : Tendsto (fun x : ℝ => Side.left.sign * (x / (1 - x))) (𝓝[<] 1) atBot := by
          simp only [Side.sign, neg_one_mul]
          exact tendsto_neg_atTop_atBot.comp hq
        exact hc.2.1.comp h5
      | right =>
        have h5 : Tendsto (fun x : ℝ => Side.right.sign * (x / (1 - x))) (𝓝[<] 1) atTop := by
          simpa only [Side.sign, one_mul] using hq
        exact hc.2.2.comp h5
  refine ⟨⟨fun q => F q, hcont.comp_continuous continuous_subtype_val fun q => q.2⟩, ?_, fun q hq => ?_,
    fun q hq => ?_⟩
  · exact ofFun_eq _ fun _ => rfl
  · show F q = _
    rw [hF]; simp only [if_pos hq, zero_add, mul_div_assoc]
  · show F q = _
    rw [hF]; exact if_neg hq

/-! ### The ray and the walls -/

theorem continuous_realPt (σ : Side) : Continuous fun r : ℝ => realPt (σ.sign * r) :=
  OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

theorem pole_ne_pt (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

/-- A filled initial segment: it is bounded, closed at its end, and left at once beyond it. -/
theorem axis_facts {b : Curve} {u : ℝ} {σ : Side} (hfin : b.times pole = {1}) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hpos : 0 < axisEnd b u σ) :
    BddAbove (axisSet b u σ) ∧ (∀ r ∈ Icc 0 (axisEnd b u σ), realPt (σ.sign * r) ∈ b.run '' Icc 0 u) ∧
      ∀ r2, axisEnd b u σ < r2 → ∃ r3 r4, axisEnd b u σ < r3 ∧ r3 < r4 ∧ r4 ≤ r2 ∧
        ∀ r ∈ Ioo r3 r4, realPt (σ.sign * r) ∉ b.run '' Icc 0 u := by
  set K1 := b.run '' Icc 0 u with hK1
  have hK : IsCompact K1 := isCompact_Icc.image (continuous_run' b)
  have hpole : pole ∉ K1 := by
    rintro ⟨t, ht, hrun⟩
    have : t ∈ b.times pole := ⟨⟨ht.1, ht.2.trans hu.2.le⟩, hrun⟩
    rw [hfin] at this
    exact absurd ht.2 (not_le.2 (this ▸ hu.2))
  have hbdd : BddAbove (axisSet b u σ) := by
    have hsub : K1 ⊆ range (pt : ℂ → Sph) := fun x hx => by
      rcases OnePoint.ne_infty_iff_exists.1 (show x ≠ pole from fun h => hpole (h ▸ hx)) with ⟨z, hz⟩
      exact ⟨z, hz⟩
    have hc : IsCompact (pt ⁻¹' K1) := by
      refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_iff).2 ?_
      have : (OnePoint.some '' (pt ⁻¹' K1) : Set Sph) = K1 := image_preimage_eq_of_subset hsub
      rw [this]; exact hK
    obtain ⟨M, hM⟩ := hc.isBounded.subset_closedBall 0
    refine ⟨M, fun r hr => ?_⟩
    have h1 : ((σ.sign * r : ℝ) : ℂ) ∈ pt ⁻¹' K1 := hr.2 r ⟨hr.1, le_rfl⟩
    have h2 := mem_closedBall_zero_iff.1 (hM h1)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul] at h2
    have h3 : |σ.sign| = 1 := by cases σ <;> simp [Side.sign]
    rw [h3, one_mul] at h2
    exact (le_abs_self r).trans h2
  have hne : (axisSet b u σ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [axisEnd, h, Real.sSup_empty] at hpos
    exact lt_irrefl _ hpos
  have hbelow : ∀ r, 0 ≤ r → r < axisEnd b u σ → realPt (σ.sign * r) ∈ K1 := by
    intro r hr hlt
    obtain ⟨r1, hr1, h1⟩ := exists_lt_of_lt_csSup hne hlt
    exact hr1.2 r ⟨hr, h1.le⟩
  have hfill : ∀ r ∈ Icc 0 (axisEnd b u σ), realPt (σ.sign * r) ∈ K1 := by
    intro r hr
    have hcl : IsClosed {r : ℝ | realPt (σ.sign * r) ∈ K1} := hK.isClosed.preimage (continuous_realPt σ)
    have h1 : Ico 0 (axisEnd b u σ) ⊆ {r : ℝ | realPt (σ.sign * r) ∈ K1} := fun x hx => hbelow x hx.1 hx.2
    have h2 := closure_minimal h1 hcl
    rw [closure_Ico hpos.ne] at h2
    exact h2 hr
  refine ⟨hbdd, hfill, fun r2 hr2 => ?_⟩
  have h1 : ∃ r ∈ Ioo (axisEnd b u σ) r2, realPt (σ.sign * r) ∉ K1 := by
    by_contra h
    push Not at h
    have hm : (axisEnd b u σ + r2) / 2 ∈ axisSet b u σ := by
      refine ⟨by linarith, fun r hr => ?_⟩
      rcases le_or_gt r (axisEnd b u σ) with h' | h'
      · exact hfill r ⟨hr.1, h'⟩
      · exact h r ⟨h', lt_of_le_of_lt hr.2 (by linarith)⟩
    have h2 := le_csSup hbdd hm
    rw [← axisEnd] at h2
    linarith
  obtain ⟨r, hr, hrK⟩ := h1
  have hop : IsOpen ({r : ℝ | realPt (σ.sign * r) ∉ K1} ∩ Ioo (axisEnd b u σ) r2) :=
    (hK.isClosed.isOpen_compl.preimage (continuous_realPt σ)).inter isOpen_Ioo
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop r ⟨hrK, hr⟩
  have hmem : ∀ x ∈ Icc (r - ε / 2) (r + ε / 2), x ∈ Metric.ball r ε := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have h3 := (hb (hmem (r - ε / 2) ⟨le_rfl, by linarith⟩)).2
  have h4 := (hb (hmem (r + ε / 2) ⟨by linarith, le_rfl⟩)).2
  exact ⟨r - ε / 2, r + ε / 2, h3.1, by linarith, h4.2.le,
    fun x hx => (hb (hmem x (Ioo_subset_Icc_self hx))).1⟩

theorem clock_pos_of_ne {p : RawCurve} {a b : unitInterval} (h : p a ≠ p b) : 0 < Curve.clock p 1 := by
  refine lt_of_le_of_ne (N4_3Rep.clock_nonneg p 1) fun h0 => h ?_
  have key : ∀ t : unitInterval, p 0 = p t := fun t => by
    refine N4_3Rep.eq_of_clock_eq p t.2.1 ?_
    rw [N4_3Rep.clock_zero]
    refine le_antisymm (N4_3Rep.clock_nonneg p t) ?_
    have := N4_3Rep.clock_mono p (show t ≤ 1 from t.2.2)
    rwa [← h0] at this
  rw [← key a, ← key b]

theorem halfImage_inter (c : Contour) (t : ℝ) (e : Side) : halfImage c t e ∩ halfImage c t e.opp = Sfc.cut c t := by
  cases e
  · rfl
  · exact inter_comm _ _

theorem halfImage_opp_mono (c : Contour) (e : Side) {s : ℝ} (hs : 0 < s) :
    halfImage c 0 e.opp ⊆ halfImage c (e.sign * s) e.opp := by
  cases e
  · exact image_mono (Ici_subset_Ici.2 (show Side.left.sign * s ≤ 0 by simp only [Side.sign]; linarith))
  · exact image_mono (Iic_subset_Iic.2 (show 0 ≤ Side.right.sign * s by simp only [Side.sign]; linarith))

theorem mem_halfImage_of {c : Contour} {e : Side} {s q : ℝ} (hq : s ≤ q) :
    c.η (e.sign * q) ∈ halfImage c (e.sign * s) e := by
  cases e
  · exact ⟨_, show Side.left.sign * q ≤ Side.left.sign * s by simp only [Side.sign]; linarith, rfl⟩
  · exact ⟨_, show Side.right.sign * s ≤ Side.right.sign * q by simp only [Side.sign]; linarith, rfl⟩

theorem of_mem_halfImage {c : Contour} {e : Side} {s : ℝ} {g : ℂ} (hg : g ∈ halfImage c (e.sign * s) e) :
    ∃ q, s ≤ q ∧ c.η (e.sign * q) = g := by
  cases e
  · obtain ⟨t, ht, rfl⟩ := hg
    have ht' : t ≤ (-1) * s := ht
    exact ⟨-t, by linarith, by simp only [Side.sign, neg_mul_neg, one_mul]⟩
  · obtain ⟨t, ht, rfl⟩ := hg
    have ht' : 1 * s ≤ t := ht
    exact ⟨t, by linarith, by simp only [Side.sign, one_mul]⟩

/-- A point of the other half at the time of `e s` which is not in the other half at time `0`. -/
theorem of_mem_opp {c : Contour} (hsur : Function.Surjective c.η) {e : Side} {s : ℝ} {g : ℂ}
    (hg : g ∈ halfImage c (e.sign * s) e.opp) (hn : g ∉ halfImage c 0 e.opp) :
    ∃ q, 0 < q ∧ q ≤ s ∧ c.η (e.sign * q) = g := by
  cases e
  · obtain ⟨t, ht, rfl⟩ := hg
    have ht' : (-1) * s ≤ t := ht
    have h1 : t < 0 := lt_of_not_ge fun h => hn ⟨t, h, rfl⟩
    exact ⟨-t, by linarith, by linarith, by simp only [Side.sign, neg_mul_neg, one_mul]⟩
  · obtain ⟨t, ht, rfl⟩ := hg
    have ht' : t ≤ 1 * s := ht
    have h1 : 0 < t := lt_of_not_ge fun h => hn ⟨t, h, rfl⟩
    exact ⟨t, h1, by linarith, by simp only [Side.sign, one_mul]⟩

/-! ### At almost every time -/

theorem halfImage_retime (c : Contour) (τ : ℝ ≃o ℝ) (t : ℝ) (e : Side) :
    halfImage (retime c τ) t e = halfImage c (τ t) e := by
  cases e
  · show (c.η ∘ τ) '' Iic t = c.η '' Iic (τ t)
    rw [image_comp, τ.image_Iic]
  · show (c.η ∘ τ) '' Ici t = c.η '' Ici (τ t)
    rw [image_comp, τ.image_Ici]

theorem dilation_realPt (a x : ℝ) : dilation a (realPt x) = realPt (a * x) := by
  show pt ((a : ℂ) * (x : ℂ)) = pt ((a * x : ℝ) : ℂ)
  rw [Complex.ofReal_mul]

variable {Ω : Type} [MeasurableSpace Ω]

/-- `WalkArc` follows from the statement of `walk_arc`, whatever its Borel function. -/
theorem walkArc_of (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (a : Side → Curve × ℝ → Curve)
    (H : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b → ∀ i : Side,
        ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
          ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
            let B := walk (γ ^ 2) η (e.sign * s) i
            let σ := chartSide e i
            (a σ (b, u)).trace ⊆ closure half ∧ (a σ (b, u)).finish = realPt (σ.sign * axisEnd b u σ) ∧
              (a σ (b, u)).map f = B.part 0 (B.merger (walk (γ ^ 2) η 0 i)).1) :
    WalkArc γ P h ξ := by
  refine H.mono fun x hx e V f b hV hb i => ?_
  refine (hx e V f b hV hb i).mono fun s hs h0 hsV u hu z hz hbu hfz => ?_
  exact ⟨_, hs h0 hsV u hu z hz hbu hfz⟩

end MoT.Pf.S19_N19_4
