import MoT.Sec19N4
import MoT.Pf.S19_N19_4a
import MoT.Pf.S19_N19_4c
import MoT.Pf.S17_N1
import MoT.Pf.S17_N17_3
import MoT.SrfCut
import IGBlueprint.CounterBands
import IGBlueprint.Lib.N19_2Geo
import MoT.Pf.S18_main

/-!
# Node 19.N19.4, first half: the walk in the chart of a block

Text: Section 19, proof of Lemma 19.2; reading node N19.4: "The walk of colour `i` from `z` stays in `F_0` (it does not
cross the wall, N18.1) and in the closed block (the block is left only through its closing point, which is not reached
before the merger)."

`n19_4_walk` is proved from the following named inputs, none of which is proved here.

* `StaysInBlocks`: the clause "stays in the closed block" of `n19_3_blocks`, at time `0`.
* `BlocksArePieces`: every block of a half is a piece cut out by the root walls (from `n19_1_pieces`).
* `MarkedCharts`, `BankPoints`, `FillingFacts`: the rows `n19_8_marks`, `n19_8_banks`, `n19_8_filling` of 19.N19.8.
* `WalkArc`: what `walk_arc` gives: the walk up to the merger is carried in the chart by an arc which ends at
  `x_i(u)`. It is the identification of the walk with the ray of the field recovered from the filling.
  `walkArc_of` derives it from the statement of `walk_arc`.

The deterministic core is `walk_core`: the conclusion at one good time of one good realization.

Also used, from the files of the model: `lemma18_1` (through `GoodWalks`), `n17_1_balls`, `quantum_clock`.

No chart is assumed injective on the boundary: that is false for `2 < γ² < 4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel MoT.Pf.S19_N19_U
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

/-! ### One good time -/

/-- **19.N19.4, first half, at one good time.** The arc is asked for only where it is used, under `Q`. -/
theorem walk_core (γ : ℝ) {h : PlaneField} {c : Contour} (hc : c.proper) (hsur : Function.Surjective c.η)
    (reg : ∀ t e, halfImage c t e = closure (interior (halfImage c t e)))
    {S : Set ℝ} (hG : GoodWalks γ h c S) (h0S : (0 : ℝ) ∈ S) (e : Side) {s : ℝ} (hs : 0 < s) (hsS : e.sign * s ∈ S)
    (stays : ∀ U, IsComp (onSphere (win (halfImage c 0 e))) U →
      ∀ s₁ s₂ q : ℝ, 0 < s₁ → pt (c.η (e.sign * s₁)) ∈ U → pt (c.η (e.sign * s₂)) ∈ U → q ∈ Icc s₁ s₂ →
        pt (c.η (e.sign * q)) ∈ closure U)
    {V : Region} (hV : IsComp (onSphere (win (halfImage c 0 e))) V) {f : SphereMap} {b : Curve}
    (hb : BlockChart (outward c 0 e) V f b) (hfin : b.times pole = {1}) (i : Side)
    (banks : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → ∃ r ∈ Ioo r₁ r₂,
      (∀ w ∈ closure half, f w = f (realPt ((chartSide e i).sign * r)) → w = realPt ((chartSide e i).sign * r)) ∧
        f (realPt ((chartSide e i).sign * r)) ∉ closure (pt '' halfImage c 0 e \ closure V))
    (fill0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < axisEnd b u (chartSide e i))
    (fill3 : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ r₁, 0 ≤ r₁ → r₁ < axisEnd b u (chartSide e i) →
      ∃ r ∈ Ioo r₁ (axisEnd b u (chartSide e i)), realPt ((chartSide e i).sign * r) ∉ b.run '' Icc u 1)
    {τ : ℝ → ℝ} (τmono : StrictMonoOn τ (Ici 0)) (τcont : ContinuousOn τ (Ioi 0))
    (τrun : ∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ (walk (γ ^ 2) c 0 i).run (τ r) = f (realPt ((chartSide e i).sign * r)))
    (hsV : pt (c.η (e.sign * s)) ∈ V) {u : ℝ} (hu : u ∈ unitInterval) {z : Sph} (hz : z ∈ half) (hbu : b.run u = z)
    (hfz : f z = pt (c.η (e.sign * s)))
    (Q : Prop) (arc : Q → ∃ α : Curve, α.trace ⊆ closure half ∧
      α.finish = realPt ((chartSide e i).sign * axisEnd b u (chartSide e i)) ∧
      α.map f = (walk (γ ^ 2) c (e.sign * s) i).part 0
        ((walk (γ ^ 2) c (e.sign * s) i).merger (walk (γ ^ 2) c 0 i)).1) :
    let σ := chartSide e i
    let B := walk (γ ^ 2) c (e.sign * s) i
    let B₀ := walk (γ ^ 2) c 0 i
    let m := B.merger B₀
    let X := axisEnd b u σ
    BddAbove (axisSet b u σ) ∧ 0 < X ∧ IsLeast (B.tailPairs B₀) m ∧ m.2 = τ X ∧
      (Q → ∃ α : Curve, α.start = z ∧ α.finish = realPt (σ.sign * X) ∧
        α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1 ∧ α.map f = B.part 0 m.1) ∧
      ∀ (n : ℝ) (α : Curve), 0 < n → n ≤ m.1 → α.trace ⊆ closure half → α.map f = B.part 0 n →
        α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1 := by
  intro σ B B₀ m X
  set y0 : Sph := pt (c.η (e.sign * s)) with hy0
  obtain ⟨⟨x0, x1, hchart⟩, hbstart, hbfin, hbtr, hbmap⟩ := hb
  have hf : Extended f half V := hchart.1
  have hfc : ContinuousOn f (closure half) := hf.2
  have hVo : IsOpen V := hf.1.2.1.1
  have hinj : InjOn f half := hf.1.2.2.1.injOn
  have hpoleV : pole ∉ V := by
    obtain ⟨z0, -, rfl⟩ := hV
    intro h
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ h
    exact pole_ne_pt w hw
  have pre : ∀ w ∈ closure half, f w ∈ V → w ∈ half := fun w hw hwV => by
    by_contra h
    exact chart_outside hf hpoleV hw h hwV
  -- the parameter is inside the interval
  have huI : u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hu.1 fun h => ?_, lt_of_le_of_ne hu.2 fun h => ?_⟩
    · have : z = pt 0 := by rw [← hbu, ← h]; exact hbstart
      exact realPt_not_half 0 (by rw [show realPt 0 = pt 0 from rfl, ← this]; exact hz)
    · have : z = pole := by rw [← hbu, h]; exact hbfin
      obtain ⟨w, -, hw⟩ := this ▸ hz
      exact pole_ne_pt w hw
  have hbrun : ∀ v : unitInterval, b.run v ∈ closure half := fun v => hbtr ▸ mem_image_of_mem _ v.2
  -- the two curves of the block
  let p₁ : RawCurve := ⟨fun v => f (b.run v),
    hfc.comp_continuous ((continuous_run' b).comp continuous_subtype_val) hbrun⟩
  obtain ⟨pG, hA, hpG, hpG1⟩ := outward_raw hc e
  set A := outward c 0 e with hAdef
  set α₀ := A.firstIn V with hα₀
  set β := A.lastIn V with hβ
  let p₂ : RawCurve := ⟨fun v => A.run (α₀ + (β - α₀) * v), (continuous_run' A).comp (by fun_prop)⟩
  have heq : Curve.ofRaw p₁ = Curve.ofRaw p₂ := by
    have h1 : b.map f = Curve.ofRaw p₁ := ofFun_eq p₁ fun _ => rfl
    have h2 : A.inBlock V = Curve.ofRaw p₂ := by
      show Curve.ofFun (fun x => A.run (α₀ + (β - α₀) * x)) = _
      exact ofFun_eq p₂ fun _ => rfl
    rw [← h1, ← h2]; exact hbmap
  -- the time of the tip
  have hq0I : s / (1 + s) ∈ unitInterval :=
    ⟨div_nonneg hs.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  set q0 : unitInterval := ⟨_, hq0I⟩ with hq0
  have hq01 : (q0 : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have timeq : ∀ q : ℝ, 0 ≤ q → ∃ t : unitInterval, (t : ℝ) < 1 ∧ (t : ℝ) / (1 - t) = q ∧ (t : ℝ) = q / (1 + q) := by
    intro q hq
    have h1 : q / (1 + q) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine ⟨⟨q / (1 + q), div_nonneg hq (by linarith), h1.le⟩, h1, ?_, rfl⟩
    have h2 : (1 : ℝ) + q ≠ 0 := by linarith
    show q / (1 + q) / (1 - q / (1 + q)) = q
    field_simp
    ring
  have order : ∀ q q' : ℝ, 0 ≤ q → q ≤ q' → q / (1 + q) ≤ q' / (1 + q') := fun q q' hq hqq => by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hpq0 : pG q0 = y0 := by
    rw [hpG q0 hq01, hy0]
    have h2 : (1 : ℝ) + s ≠ 0 := by linarith
    have : (q0 : ℝ) / (1 - q0) = s := by
      show s / (1 + s) / (1 - s / (1 + s)) = s
      field_simp
      ring
    rw [this]
  have honly : ∀ q : unitInterval, pG q = y0 → q = q0 := by
    intro q hq
    by_cases h1 : (q : ℝ) < 1
    · rw [hpG q h1] at hq
      have h2 : c.η (e.sign * (q / (1 - q))) = c.η (e.sign * s) := OnePoint.coe_injective hq
      have h3 : e.sign * (q / (1 - q)) ∈ c.η ⁻¹' {c.η (e.sign * s)} := h2
      rw [hG.single _ hsS] at h3
      have h4 : (q : ℝ) / (1 - q) = s := by
        have : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
        exact mul_left_cancel₀ this h3
      have h5 : (1 : ℝ) - q ≠ 0 := by linarith
      rw [div_eq_iff h5] at h4
      refine Subtype.ext ?_
      show (q : ℝ) = s / (1 + s)
      rw [eq_div_iff (by linarith)]
      nlinarith
    · rw [hpG1 q h1] at hq
      exact absurd hq.symm (pole_ne_pt _)
  have hL : 0 < Curve.clock pG 1 := by
    refine clock_pos_of_ne (a := q0) (b := 1) ?_
    rw [hpq0, hpG1 1 (by simp)]
    exact pole_ne_pt _
  set Φ := N4_3Rep.Phi pG with hΦ
  have hAΦ : ∀ q, A.run (Φ q) = pG q := fun q => by
    rw [run_coe, hA]; exact IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hL q
  have Φmono : Monotone Φ := N4_3Rep.Phi_mono pG
  have Φsurj : Function.Surjective Φ := N4_3Rep.Phi_surj pG hL
  set v0 := Φ q0 with hv0
  have hAv0 : A.run v0 = y0 := by rw [hv0, hAΦ, hpq0]
  have hAonly : ∀ v : unitInterval, A.run v = y0 → v = v0 := by
    intro v hv
    obtain ⟨q, rfl⟩ := Φsurj v
    rw [hAΦ] at hv
    rw [honly q hv]
  -- the times of the block
  have hin : ∀ v : unitInterval, A.run v ∈ V → α₀ ≤ (v : ℝ) ∧ (v : ℝ) ≤ β := fun v hv =>
    ⟨csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨v.2, hv⟩, le_csSup ⟨1, fun t ht => ht.1.2⟩ ⟨v.2, hv⟩⟩
  have hv0V : A.run v0 ∈ V := hAv0 ▸ hsV
  have hα0 : 0 ≤ α₀ := le_csInf ⟨v0, v0.2, hv0V⟩ fun t ht => ht.1.1
  have hβ1 : β ≤ 1 := csSup_le ⟨v0, v0.2, hv0V⟩ fun t ht => ht.1.2
  have hv0i := hin v0 hv0V
  have hp1u : p₁ ⟨u, hu⟩ = y0 := by
    show f (b.run u) = y0
    rw [hbu, hfz]
  have hαβ : α₀ < β := by
    refine lt_of_le_of_ne (hv0i.1.trans hv0i.2) fun hab => ?_
    have h1 : range p₁ = range p₂ := by
      rw [← IGBlueprint.Lib.N19_2.trace_ofRaw, ← IGBlueprint.Lib.N19_2.trace_ofRaw, heq]
    have h2 : ∀ x ∈ range p₁, x = y0 := by
      intro x hx
      rw [h1] at hx
      obtain ⟨t, rfl⟩ := hx
      show A.run (α₀ + (β - α₀) * t) = y0
      rw [show α₀ + (β - α₀) * (t : ℝ) = v0 by rw [← hab]; linarith [hv0i.1, hv0i.2.trans hab.ge]]
      exact hAv0
    have two : ∀ w ∈ half, f w = y0 := by
      intro w hw
      obtain ⟨v, hv, hbv⟩ : w ∈ b.run '' unitInterval := by
        rw [show b.run '' unitInterval = b.trace from rfl, hbtr]; exact subset_closure hw
      exact h2 _ ⟨⟨v, hv⟩, show f (b.run v) = f w by rw [hbv]⟩
    have mem : ∀ k : ℝ, 0 < k → pt (k * Complex.I) ∈ half := fun k hk =>
      mem_image_of_mem pt (show 0 < ((k : ℂ) * Complex.I).im by simpa using hk)
    have h3 := hinj (mem 1 one_pos) (mem 2 two_pos) ((two _ (mem 1 one_pos)).trans (two _ (mem 2 two_pos)).symm)
    have h4 := congrArg Complex.im (OnePoint.coe_injective h3)
    simp at h4
  have hdβ : 0 < β - α₀ := sub_pos.2 hαβ
  have hs0I : ((v0 : ℝ) - α₀) / (β - α₀) ∈ unitInterval :=
    ⟨div_nonneg (by linarith [hv0i.1]) hdβ.le, (div_le_one hdβ).2 (by linarith [hv0i.2])⟩
  set s0 : unitInterval := ⟨_, hs0I⟩ with hs0def
  have hback : ∀ v : ℝ, α₀ + (β - α₀) * ((v - α₀) / (β - α₀)) = v := fun v => by
    rw [mul_div_cancel₀ _ hdβ.ne']; ring
  have huniq : ∀ x : unitInterval, p₂ x = y0 → x = s0 := by
    intro x hx
    have hxI : α₀ + (β - α₀) * x ∈ unitInterval :=
      ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
    have h1 := congrArg (fun t : unitInterval => (t : ℝ)) (hAonly ⟨_, hxI⟩ hx)
    refine Subtype.ext ?_
    show (x : ℝ) = ((v0 : ℝ) - α₀) / (β - α₀)
    rw [eq_div_iff hdβ.ne', ← h1]
    ring
  obtain ⟨T1, T2, T3, T4⟩ := transfer heq hp1u huniq
  -- what is filled before and after the tip
  have preim_le : ∀ v : unitInterval, v ≤ v0 → ∃ q ≤ q0, Φ q = v := by
    intro v hv
    obtain ⟨q, hq⟩ := Φsurj v
    rcases le_total q q0 with h | h
    · exact ⟨q, h, hq⟩
    · exact ⟨q0, le_rfl, le_antisymm (hq ▸ Φmono h) hv⟩
  have preim_ge : ∀ v : unitInterval, v0 ≤ v → ∃ q, q0 ≤ q ∧ Φ q = v := by
    intro v hv
    obtain ⟨q, hq⟩ := Φsurj v
    rcases le_total q0 q with h | h
    · exact ⟨q, h, hq⟩
    · exact ⟨q0, le_rfl, le_antisymm hv (hq ▸ Φmono h)⟩
  have F2 : ∀ v : unitInterval, ⟨u, hu⟩ ≤ v → ∃ q, q0 ≤ q ∧ p₁ v = pG q := by
    intro v hv
    obtain ⟨x, hx, hxv⟩ := T4 v hv
    have hxI : α₀ + (β - α₀) * x ∈ unitInterval :=
      ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
    have h1 : v0 ≤ (⟨_, hxI⟩ : unitInterval) := by
      show (v0 : ℝ) ≤ α₀ + (β - α₀) * x
      have h2 : ((v0 : ℝ) - α₀) / (β - α₀) ≤ x := hx
      rw [div_le_iff₀ hdβ] at h2
      linarith
    obtain ⟨q, hq, hΦq⟩ := preim_ge _ h1
    refine ⟨q, hq, ?_⟩
    rw [← hxv, ← hAΦ, hΦq]
    rfl
  have F3 : ∀ q ≤ q0, pG q ∈ V → ∃ v ≤ (⟨u, hu⟩ : unitInterval), p₁ v = pG q := by
    intro q hq hqV
    have h1 := hin (Φ q) (by rw [hAΦ]; exact hqV)
    have h2 : ((Φ q : ℝ) - α₀) / (β - α₀) ∈ unitInterval :=
      ⟨div_nonneg (by linarith [h1.1]) hdβ.le, (div_le_one hdβ).2 (by linarith [h1.2])⟩
    have h3 : (⟨_, h2⟩ : unitInterval) ≤ s0 := by
      have h4 : (Φ q : ℝ) ≤ v0 := Φmono hq
      exact div_le_div_of_nonneg_right (by linarith) hdβ.le
    obtain ⟨v, hv, hpv⟩ := T1 _ h3
    refine ⟨v, hv, hpv.trans ?_⟩
    show A.run (α₀ + (β - α₀) * (((Φ q : ℝ) - α₀) / (β - α₀))) = pG q
    rw [hback, hAΦ]
  have F4 : ∀ q, q0 ≤ q → pG q ∈ V → ∃ v, (⟨u, hu⟩ : unitInterval) ≤ v ∧ p₁ v = pG q := by
    intro q hq hqV
    have h1 := hin (Φ q) (by rw [hAΦ]; exact hqV)
    have h2 : ((Φ q : ℝ) - α₀) / (β - α₀) ∈ unitInterval :=
      ⟨div_nonneg (by linarith [h1.1]) hdβ.le, (div_le_one hdβ).2 (by linarith [h1.2])⟩
    have h3 : s0 ≤ (⟨_, h2⟩ : unitInterval) := by
      have h4 : (v0 : ℝ) ≤ Φ q := Φmono hq
      exact div_le_div_of_nonneg_right (by linarith) hdβ.le
    obtain ⟨v, hv, hpv⟩ := T2 _ h3
    refine ⟨v, hv, hpv.trans ?_⟩
    show A.run (α₀ + (β - α₀) * (((Φ q : ℝ) - α₀) / (β - α₀))) = pG q
    rw [hback, hAΦ]
  -- the end of the filled segment and the merger
  have hX : 0 < X := fill0 u huI
  obtain ⟨hbdd, hfilled, hbeyond⟩ := axis_facts hfin huI hX
  have hm : IsLeast (B.tailPairs B₀) m := by
    have hne : e.sign * s ≠ 0 := by
      cases e <;> simp only [Side.sign] <;> intro h <;> linarith
    exact hG.merge _ hsS 0 h0S hne i
  have hm' : IsLeast (B₀.tailPairs B) (B₀.merger B) := by
    have hne : (0 : ℝ) ≠ e.sign * s := by
      cases e <;> simp only [Side.sign] <;> intro h <;> linarith
    exact hG.merge 0 h0S _ hsS hne i
  have hswap : B₀.merger B = (m.2, m.1) := le_swap_of_isLeast hm hm'
  have hmI : m.1 ∈ Ioo (0 : ℝ) 1 ∧ m.2 ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.1, hm.1.2.1⟩
  have htail : B.run '' Icc m.1 1 = B₀.run '' Icc m.2 1 := by
    rw [← trace_part B hmI.1.2.le, ← trace_part B₀ hmI.2.2.le, hm.1.2.2]
  have hcut : ∀ t ∈ S, ∀ g : ℂ, g ∈ Sfc.cut c t ↔ pt g ∈ (walk (γ ^ 2) c t i).trace ∨ pt g ∈ (walk (γ ^ 2) c t i.opp).trace := by
    intro t ht g
    rw [hG.frontier t ht]
    cases i
    · rfl
    · exact Or.comm
  have hnotpole : ∀ t ∈ S, ∀ a : ℝ, a ∈ Ico (0 : ℝ) 1 → (walk (γ ^ 2) c t i).run a ≠ pole := by
    intro t ht a ha hpa
    have h1 : a ∈ (walk (γ ^ 2) c t i).times pole := ⟨⟨ha.1, ha.2.le⟩, hpa⟩
    rw [(hG.ends t ht i).2.2] at h1
    exact ha.2.ne h1
  have pG_pt : ∀ q : unitInterval, pG q ≠ pole → (q : ℝ) < 1 ∧ pG q = pt (c.η (e.sign * (q / (1 - q)))) := by
    intro q hq
    by_cases h1 : (q : ℝ) < 1
    · exact ⟨h1, hpG q h1⟩
    · exact absurd (hpG1 q h1) hq
  have htime : ∀ q : unitInterval, (q : ℝ) < 1 → q0 ≤ q → s ≤ (q : ℝ) / (1 - q) := by
    intro q h1 hq
    have h2 : s / (1 + s) ≤ (q : ℝ) := hq
    rw [div_le_iff₀ (by linarith)] at h2
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hτX : τ X ∈ unitInterval := (τrun X hX.le).1
  have hle : m.2 ≤ τ X := by
    by_contra hlt
    rw [not_le] at hlt
    have hcX : ContinuousAt τ X := τcont.continuousAt (isOpen_Ioi.mem_nhds hX)
    obtain ⟨r2, hr2, hr2X⟩ : ∃ r2, τ r2 < m.2 ∧ X < r2 := by
      have h1 : ∀ᶠ r in 𝓝[>] X, τ r < m.2 ∧ X < r :=
        (((hcX.eventually (gt_mem_nhds hlt))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      exact h1.exists
    obtain ⟨r3, r4, h3, h34, h42, hout⟩ := hbeyond r2 hr2X
    have h30 : 0 ≤ r3 := hX.le.trans h3.le
    have h34' : τ r3 < τ r4 := τmono h30 (h30.trans h34.le) h34
    have hsub : Ioo (τ r3) (τ r4) ⊆ {a ∈ Ioo 0 (B₀.merger B).1 | B₀.run a ∈ B.trace} ∪
        {a ∈ Ioo 0 1 | B₀.run a ∈ (walk (γ ^ 2) c (e.sign * s) i.opp).trace} := by
      intro a ha
      obtain ⟨r, hr, hra⟩ := intermediate_value_Ioo h34.le
        (τcont.mono fun x hx => lt_of_lt_of_le (hX.trans h3) hx.1) ha
      have hr0 : 0 ≤ r := h30.trans hr.1.le
      have ha0 : 0 < a := lt_of_le_of_lt (τrun r3 h30).1.1 ha.1
      have ha2 : a < m.2 := by
        refine lt_trans ha.2 (lt_of_le_of_lt ?_ hr2)
        exact τmono.monotoneOn (h30.trans h34.le) (hX.le.trans hr2X.le) h42
      have ha1 : a < 1 := ha2.trans hmI.2.2
      have h1 : B₀.run a = f (realPt (σ.sign * r)) := by rw [← hra]; exact (τrun r hr0).2
      obtain ⟨v, hv, hbv⟩ : realPt (σ.sign * r) ∈ b.run '' unitInterval := by
        rw [show b.run '' unitInterval = b.trace from rfl, hbtr]; exact realPt_mem_closure_half _
      have huv : (⟨u, hu⟩ : unitInterval) ≤ ⟨v, hv⟩ := by
        refine le_of_lt (lt_of_not_ge fun hvu => hout r hr ⟨v, ⟨hv.1, hvu⟩, hbv⟩)
      obtain ⟨q, hq, hpq⟩ := F2 ⟨v, hv⟩ huv
      have h2 : pG q = B₀.run a := by rw [← hpq, h1]; show f (b.run v) = _; rw [hbv]
      have h4 : pG q ≠ pole := h2 ▸ hnotpole 0 h0S a ⟨ha0.le, ha1⟩
      obtain ⟨hq1, h5⟩ := pG_pt q h4
      set g := c.η (e.sign * (q / (1 - q))) with hg
      have h6 : pt g = B₀.run a := h5 ▸ h2
      have h7 : g ∈ Sfc.cut c 0 := (hcut 0 h0S g).2 (Or.inl (h6 ▸ mem_image_of_mem _ ⟨ha0.le, ha1.le⟩))
      have h8 : g ∈ Sfc.cut c (e.sign * s) := by
        rw [← halfImage_inter c _ e]
        refine ⟨mem_halfImage_of (htime q hq1 hq), halfImage_opp_mono c e hs ?_⟩
        have h9 : g ∈ halfImage c 0 e ∩ halfImage c 0 e.opp := by rw [halfImage_inter]; exact h7
        exact h9.2
      rcases (hcut _ hsS g).1 h8 with h9 | h9
      · exact Or.inl ⟨⟨ha0, by rw [hswap]; exact ha2⟩, h6 ▸ h9⟩
      · exact Or.inr ⟨⟨ha0, ha1⟩, h6 ▸ h9⟩
    have hpos := (hG.common 0 h0S i).2.2.1 (τ r3) (τ r4) (τrun r3 h30).1.1 h34' (τrun r4 (h30.trans h34.le)).1.2
    have hne : (0 : ℝ) ≠ e.sign * s := by
      cases e <;> simp only [Side.sign] <;> intro h <;> linarith
    exact hpos.ne' (measure_mono_null hsub
      (measure_union_null (hG.same 0 h0S _ hsS hne i) (hG.other 0 h0S _ hsS i)))
  have hge : τ X ≤ m.2 := by
    by_contra hlt
    rw [not_le] at hlt
    have hcX : ContinuousAt τ X := τcont.continuousAt (isOpen_Ioi.mem_nhds hX)
    obtain ⟨r1, hr1, hr1X, hr10⟩ : ∃ r1, m.2 < τ r1 ∧ r1 < X ∧ 0 < r1 := by
      have h1 : ∀ᶠ r in 𝓝[<] X, m.2 < τ r ∧ r < X ∧ 0 < r :=
        ((hcX.eventually (lt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds).and
          (eventually_mem_nhdsWithin.and ((lt_mem_nhds hX).filter_mono nhdsWithin_le_nhds))
      exact h1.exists
    obtain ⟨r, hr, hrb⟩ := fill3 u huI r1 hr10.le hr1X
    set K2 := b.run '' Icc u 1 with hK2
    have hK2c : IsCompact K2 := isCompact_Icc.image (continuous_run' b)
    have hop : IsOpen ({x : ℝ | realPt (σ.sign * x) ∉ K2} ∩ Ioo r1 X) :=
      (hK2c.isClosed.isOpen_compl.preimage (continuous_realPt σ)).inter isOpen_Ioo
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop r ⟨hrb, hr⟩
    have hmem : ∀ x ∈ Icc (r - ε / 2) (r + ε / 2), x ∈ Metric.ball r ε := fun x hx => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have h3 := (hball (hmem (r - ε / 2) ⟨le_rfl, by linarith⟩)).2
    obtain ⟨r5, hr5, huq, hnc⟩ := banks (r - ε / 2) (r + ε / 2) (hr10.le.trans h3.1.le) (by linarith)
    have h5 := hball (hmem r5 (Ioo_subset_Icc_self hr5))
    have hr50 : 0 ≤ r5 := hr10.le.trans h5.2.1.le
    set y5 := f (realPt (σ.sign * r5)) with hy5
    have h6 : B₀.run (τ r5) = y5 := (τrun r5 hr50).2
    have h7 : m.2 < τ r5 := lt_trans hr1 (τmono hr10.le hr50 h5.2.1)
    have h8 : τ r5 < 1 := lt_of_lt_of_le (τmono hr50 hX.le h5.2.2) hτX.2
    have h9 : y5 ∈ B.run '' Icc m.1 1 := by
      rw [htail, ← h6]; exact mem_image_of_mem _ ⟨h7.le, h8.le⟩
    have h10 : y5 ∈ B.trace := by
      obtain ⟨x, hx, hxy⟩ := h9
      exact ⟨x, ⟨hmI.1.1.le.trans hx.1, hx.2⟩, hxy⟩
    have h11 : y5 ≠ pole := h6 ▸ hnotpole 0 h0S _ ⟨(τrun r5 hr50).1.1, h8⟩
    obtain ⟨z5, hz5⟩ := OnePoint.ne_infty_iff_exists.1 h11
    have hz5' : pt z5 = y5 := hz5
    have h12 : z5 ∈ closure (interior (halfImage c (e.sign * s) e)) := by
      rw [← reg]
      have : z5 ∈ Sfc.cut c (e.sign * s) := (hcut _ hsS z5).2 (Or.inl (hz5' ▸ h10))
      rw [← halfImage_inter c _ e] at this
      exact this.1
    have h13 : y5 ∈ f '' (closure half ∩ K2) := by
      have hcomp : IsCompact (f '' (closure half ∩ K2)) :=
        (isClosed_closure.isCompact.inter_right hK2c.isClosed).image_of_continuousOn (hfc.mono inter_subset_left)
      rw [← hcomp.isClosed.closure_eq]
      refine mem_closure_iff.2 fun N hN hyN => ?_
      set O : Set Sph := (closure (pt '' halfImage c 0 e \ closure V))ᶜ with hO
      have hOo : IsOpen O := isClosed_closure.isOpen_compl
      set G : Set ℂ := pt ⁻¹' (N ∩ O) ∩ interior (halfImage c (e.sign * s) e) with hGdef
      have hGo : IsOpen G := ((hN.inter hOo).preimage OnePoint.continuous_coe).inter isOpen_interior
      have hGne : G.Nonempty := by
        have : z5 ∈ pt ⁻¹' (N ∩ O) := by
          show pt z5 ∈ N ∩ O
          rw [hz5']; exact ⟨hyN, hnc⟩
        exact mem_closure_iff.1 h12 _ ((hN.inter hOo).preimage OnePoint.continuous_coe) this
      have hmono : halfImage c (e.sign * s) e ⊆ halfImage c 0 e := by
        intro g hg
        obtain ⟨q, hq, rfl⟩ := of_mem_halfImage hg
        have h0 := mem_halfImage_of (c := c) (e := e) (s := 0) (q := q) (hs.le.trans hq)
        rwa [mul_zero] at h0
      have hsubV : (pt '' G : Set Sph) ⊆ closure V := by
        rintro x ⟨g, hg, rfl⟩
        by_contra hx
        exact hg.1.2 (subset_closure ⟨mem_image_of_mem pt (hmono (interior_subset hg.2)), hx⟩)
      obtain ⟨x, hxG, hxV⟩ : ((pt '' G : Set Sph) ∩ V).Nonempty := by
        have hpo : IsOpen (pt '' G : Set Sph) := OnePoint.isOpenMap_coe _ hGo
        obtain ⟨g, hg⟩ := hGne
        exact mem_closure_iff.1 (hsubV (mem_image_of_mem pt hg)) _ hpo (mem_image_of_mem pt hg)
      obtain ⟨g, hg, rfl⟩ := hxG
      obtain ⟨q, hq, hqg⟩ := of_mem_halfImage (interior_subset hg.2)
      obtain ⟨t, ht1, htq, htv⟩ := timeq q (hs.le.trans hq)
      have hpt : pG t = pt g := by rw [hpG t ht1, htq, hqg]
      have hq0t : q0 ≤ t := by
        show s / (1 + s) ≤ (t : ℝ)
        rw [htv]; exact order s q hs.le hq
      obtain ⟨v, hv, hpv⟩ := F4 t hq0t (hpt ▸ hxV)
      refine ⟨pt g, hg.1.1, b.run v, ⟨hbrun v, ⟨v, ⟨hv, v.2.2⟩, rfl⟩⟩, ?_⟩
      rw [← hpt, ← hpv]; rfl
    obtain ⟨w, ⟨hwcl, hwK⟩, hfw⟩ := h13
    exact h5.1 (huq w hwcl hfw ▸ hwK)
  have sides : ∀ (n : ℝ) (α : Curve), 0 < n → n ≤ m.1 → α.trace ⊆ closure half → α.map f = B.part 0 n →
      α.start = z ∧ α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1 := by
    intro n α hn0' hnm hαtr hαmap
    have hn1' : n < 1 := hnm.trans_lt hmI.1.2
    have hαrun : ∀ x : unitInterval, α.rep x ∈ closure half := fun x => by
      rw [← run_coe]; exact hαtr (mem_image_of_mem _ x.2)
    let fα : RawCurve := ⟨fun x => f (α.rep x), hfc.comp_continuous α.rep.continuous hαrun⟩
    let G : RawCurve := ⟨fun x => B.run (n * x), (continuous_run' B).comp (by fun_prop)⟩
    have hfαG : Curve.ofRaw fα = Curve.ofRaw G := by
      have h1 : α.map f = Curve.ofRaw fα := ofFun_eq fα fun x => by
        show f (α.rep x) = f (α.run x)
        rw [run_coe]
      have h2 : B.part 0 n = Curve.ofRaw G := ofFun_eq G fun x => by
        show B.run (n * x) = B.run (0 + (n - 0) * x)
        rw [zero_add, sub_zero]
      rw [← h1, ← h2]; exact hαmap
    have hG0 : G 0 = y0 := by
      show B.run (n * ((0 : unitInterval) : ℝ)) = y0
      rw [show n * ((0 : unitInterval) : ℝ) = 0 by simp]
      exact (hG.ends _ hsS i).1
    set K : Set Sph := b.run '' Icc 0 u ∩ b.run '' Icc u 1 with hK
    have hKc : IsClosed K := (isCompact_Icc.image (continuous_run' b)).isClosed.inter
      (isCompact_Icc.image (continuous_run' b)).isClosed
    have hgood : ∀ a a' : unitInterval, a < a' → ∃ x ∈ Ioo a a', G x ∈ V ∧ ∃ w ∈ half, w ∈ K ∧ f w = G x := by
      intro a a' haa
      have haa' : (a : ℝ) < a' := haa
      have hIoo : 0 < wallLen γ h B (Ioo (n * a) (n * a')) :=
        (hG.common _ hsS i).2.2.1 _ _ (mul_nonneg hn0'.le a.2.1) (mul_lt_mul_of_pos_left haa' hn0')
          (by nlinarith [a'.2.2, hn0', hn1'])
      have hne : e.sign * s ≠ 0 := by
        cases e <;> simp only [Side.sign] <;> intro h <;> linarith
      have hnull : wallLen γ h B ({x ∈ Ioo 0 (B.merger B₀).1 | B.run x ∈ B₀.trace} ∪
          {x ∈ Ioo 0 1 | B.run x ∈ (walk (γ ^ 2) c 0 i.opp).trace}) = 0 :=
        measure_union_null (hG.same _ hsS 0 h0S hne i) (hG.other _ hsS 0 h0S i)
      obtain ⟨x, hx, hxn⟩ : ∃ x ∈ Ioo (n * a) (n * a'),
          x ∉ {x ∈ Ioo 0 (B.merger B₀).1 | B.run x ∈ B₀.trace} ∪
            {x ∈ Ioo 0 1 | B.run x ∈ (walk (γ ^ 2) c 0 i.opp).trace} := by
        by_contra hcon
        push Not at hcon
        exact hIoo.ne' (measure_mono_null hcon hnull)
      have hx0 : 0 < x := lt_of_le_of_lt (mul_nonneg hn0'.le a.2.1) hx.1
      have hxm : x < n := lt_of_lt_of_le hx.2 (by nlinarith [a'.2.2, hn0'])
      have hx1 : x < 1 := hxm.trans hn1'
      have hxa : x / n ∈ unitInterval := ⟨div_nonneg hx0.le hn0'.le, (div_le_one hn0').2 hxm.le⟩
      have hGx : G ⟨x / n, hxa⟩ = B.run x := by
        show B.run (n * (x / n)) = B.run x
        rw [mul_div_cancel₀ _ hn0'.ne']
      have hn0 : B.run x ∉ B₀.trace := fun h => hxn (Or.inl ⟨⟨hx0, hxm.trans_le hnm⟩, h⟩)
      have hn1 : B.run x ∉ (walk (γ ^ 2) c 0 i.opp).trace := fun h => hxn (Or.inr ⟨⟨hx0, hx1⟩, h⟩)
      obtain ⟨g, hg⟩ := OnePoint.ne_infty_iff_exists.1 (hnotpole _ hsS x ⟨hx0.le, hx1⟩)
      have hg' : pt g = B.run x := hg
      have hgcut : g ∈ Sfc.cut c (e.sign * s) :=
        (hcut _ hsS g).2 (Or.inl (hg' ▸ mem_image_of_mem _ ⟨hx0.le, hx1.le⟩))
      have hgcut0 : g ∉ Sfc.cut c 0 := fun h => by
        rcases (hcut 0 h0S g).1 h with h | h
        exacts [hn0 (hg' ▸ h), hn1 (hg' ▸ h)]
      obtain ⟨q2, hq2, hq2g⟩ : ∃ q2, s ≤ q2 ∧ c.η (e.sign * q2) = g := by
        have := cut_subset_from c 0 e s (show g ∈ Sfc.cut c (0 + e.sign * s) by rwa [zero_add])
        obtain ⟨q2, hq2, h⟩ := this
        exact ⟨q2, hq2, by simpa only [zero_add] using h⟩
      have hg2 := hgcut
      rw [← halfImage_inter c _ e] at hg2
      have hg0 : g ∈ halfImage c 0 e := by
        have h0 := mem_halfImage_of (c := c) (e := e) (s := 0) (q := q2) (hs.le.trans hq2)
        rwa [mul_zero, hq2g] at h0
      have hg0' : g ∉ halfImage c 0 e.opp := fun h => hgcut0 (by rw [← halfImage_inter c _ e]; exact ⟨hg0, h⟩)
      obtain ⟨q1, hq10, hq1, hq1g⟩ := of_mem_opp hsur hg2.2 hg0'
      have hgint : g ∈ interior (halfImage c 0 e) := by
        have hcl : IsClosed (halfImage c 0 e.opp) := by rw [reg 0 e.opp]; exact isClosed_closure
        refine interior_maximal (fun w hw => ?_) hcl.isOpen_compl hg0'
        have h1 : w ∈ past c 0 ∪ future c 0 := by rw [past_union_future hsur]; trivial
        cases e
        exacts [h1.resolve_right hw, h1.resolve_left hw]
      set W := onSphere (win (halfImage c 0 e)) with hW
      have hgW : pt g ∈ W := mem_image_of_mem pt hgint
      set V' := connectedComponentIn W (pt g) with hV'
      have hcompV' : IsComp W V' := ⟨_, hgW, rfl⟩
      have hgV' : pt g ∈ V' := mem_connectedComponentIn hgW
      have hcl : y0 ∈ closure V' :=
        stays V' hcompV' q1 q2 s hq10 (by rw [hq1g]; exact hgV') (by rw [hq2g]; exact hgV') ⟨hq1, hq2⟩
      obtain ⟨x', hx'V, hx'V'⟩ := mem_closure_iff.1 hcl V hVo hsV
      have hVV' : V = V' := by
        obtain ⟨z0, -, hVz⟩ := hV
        rw [hVz] at hx'V ⊢
        exact (connectedComponentIn_eq hx'V).trans (connectedComponentIn_eq hx'V').symm
      have hgV : pt g ∈ V := hVV' ▸ hgV'
      obtain ⟨t1, ht11, ht1q, ht1v⟩ := timeq q1 hq10.le
      obtain ⟨t2, ht21, ht2q, ht2v⟩ := timeq q2 (hs.le.trans hq2)
      have hp1 : pG t1 = pt g := by rw [hpG t1 ht11, ht1q, hq1g]
      have hp2 : pG t2 = pt g := by rw [hpG t2 ht21, ht2q, hq2g]
      have ht1le : t1 ≤ q0 := by
        show (t1 : ℝ) ≤ s / (1 + s)
        rw [ht1v]; exact order q1 s hq10.le hq1
      have ht2ge : q0 ≤ t2 := by
        show s / (1 + s) ≤ (t2 : ℝ)
        rw [ht2v]; exact order s q2 hs.le hq2
      obtain ⟨v1, hv1, hpv1⟩ := F3 t1 ht1le (hp1 ▸ hgV)
      obtain ⟨v2, hv2, hpv2⟩ := F4 t2 ht2ge (hp2 ▸ hgV)
      have e1 : f (b.run v1) = pt g := by rw [← hp1, ← hpv1]; rfl
      have e2 : f (b.run v2) = pt g := by rw [← hp2, ← hpv2]; rfl
      have w1 : b.run v1 ∈ half := pre _ (hbrun v1) (e1 ▸ hgV)
      have w2 : b.run v2 ∈ half := pre _ (hbrun v2) (e2 ▸ hgV)
      have w12 : b.run v1 = b.run v2 := hinj w1 w2 (e1.trans e2.symm)
      have hgx : G ⟨x / n, hxa⟩ = pt g := hGx.trans hg'.symm
      refine ⟨⟨x / n, hxa⟩, ⟨?_, ?_⟩, hgx ▸ hgV, b.run v1, w1, ⟨?_, ?_⟩, e1.trans hgx.symm⟩
      · show (a : ℝ) < x / n
        rw [lt_div_iff₀ hn0', mul_comm]; exact hx.1
      · show x / n < (a' : ℝ)
        rw [div_lt_iff₀ hn0', mul_comm]; exact hx.2
      · exact ⟨v1, ⟨v1.2.1, hv1⟩, rfl⟩
      · exact w12 ▸ ⟨v2, ⟨hv2, v2.2.2⟩, rfl⟩
    have hαK := lift_mem hf hpoleV (α := α.rep) (G := G) (fα := fα) hαrun (fun _ => rfl) hfαG hKc
      (hG0 ▸ hsV) hgood
    have hstart : α.start = z := by
      have h0 : fα 0 = G 0 := by
        rw [← N4_3Rep.start_ofRaw fα, ← N4_3Rep.start_ofRaw G, hfαG]
      have h1 : f (α.rep 0) = y0 := h0.trans hG0
      have h2 : α.rep 0 ∈ half := pre _ (hαrun 0) (h1 ▸ hsV)
      show α.run ((0 : unitInterval) : ℝ) = z
      rw [run_coe]
      exact hinj h2 hz (h1.trans hfz.symm)
    refine ⟨hstart, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have := hαK ⟨t, ht⟩
    rwa [← run_coe] at this
  refine ⟨hbdd, hX, hm, le_antisymm hle hge, fun hQ => ?_,
    fun n α hn hnm htr hmap => (sides n α hn hnm htr hmap).2⟩
  -- the arc lies where the walk is in the block
  obtain ⟨α, hαtr, hαfin, hαmap⟩ := arc hQ
  obtain ⟨hstart, hsub⟩ := sides _ α hmI.1.1 le_rfl hαtr hαmap
  exact ⟨α, hstart, hαfin, hsub, hαmap⟩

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

/-- The walls along the bank of a block chart, read as parameters of the root walk of colour `i`. -/
theorem wall_reading {p : Piece} {A : Side → Curve} (hp : IsPiece planeRegion A p) {f : SphereMap} {a : ℝ}
    (ha : 0 < a) (hf : EqOn f (p.F ∘ dilation a) (closure half)) (σ : Side) :
    ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ici 0) ∧ ContinuousOn τ (Ioi 0) ∧
      ∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ (A σ).run (τ r) = f (realPt (σ.sign * r)) := by
  obtain ⟨hchart, ha0, hab, hb1, hcont, hmono, himg, hrun⟩ := hp.2 σ
  set v := p.u σ with hv
  set τ : ℝ → ℝ := fun r => if r = 0 then p.a σ else v (a * r) with hτ
  have τ0 : τ 0 = p.a σ := if_pos rfl
  have τpos : ∀ r, 0 < r → τ r = v (a * r) := fun r hr => if_neg hr.ne'
  have mem : ∀ r, 0 < r → v (a * r) ∈ Ioo (p.a σ) (p.b σ) := fun r hr =>
    himg ▸ mem_image_of_mem _ (mul_pos ha hr)
  have hfr : ∀ r, f (realPt (σ.sign * r)) = p.F (realPt (σ.sign * (a * r))) := fun r => by
    rw [hf (realPt_mem_closure_half _), Function.comp_apply, dilation_realPt]
    congr 2
    ring
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro r hr r' _ hrr
    have hr' : 0 < r' := lt_of_le_of_lt hr hrr
    rw [τpos r' hr']
    rcases (show (0 : ℝ) ≤ r from hr).eq_or_lt with h0 | h0
    · rw [← h0, τ0]; exact (mem r' hr').1
    · rw [τpos r h0]
      exact hmono (mul_pos ha h0) (mul_pos ha hr') (mul_lt_mul_of_pos_left hrr ha)
  · have h1 : ContinuousOn (fun r => v (a * r)) (Ioi 0) :=
      hcont.comp (continuous_const.mul continuous_id).continuousOn fun r hr => mul_pos ha hr
    exact h1.congr fun r hr => τpos r hr
  · intro r hr
    rcases hr.eq_or_lt with h0 | h0
    · subst h0
      refine ⟨by rw [τ0]; exact ⟨ha0, hab.le.trans hb1⟩, ?_⟩
      rw [τ0, hfr 0, mul_zero, mul_zero]
      exact hchart.2.1.symm
    · rw [τpos r h0]
      have h1 := mem r h0
      refine ⟨⟨ha0.trans h1.1.le, h1.2.le.trans hb1⟩, ?_⟩
      rw [hfr r]
      exact (hrun _ (mul_pos ha h0)).symm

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

/-- **19.N19.4, first half**, from the named inputs. -/
theorem n19_4_walk (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hStays : StaysInBlocks γ P h ξ) (hPieces : BlocksArePieces γ P h ξ)
    (hMarks : MarkedCharts γ P h ξ) (hBanks : BankPoints γ P h ξ) (hFill : FillingFacts γ P h ξ)
    (hArc : WalkArc γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b → ∀ i : Side,
        let σ := chartSide e i
        let B₀ := walk (γ ^ 2) η 0 i
        ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ici 0) ∧ (∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ B₀.run (τ r) = f (realPt (σ.sign * r))) ∧
          ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
            ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
              let B := walk (γ ^ 2) η (e.sign * s) i
              let m := B.merger B₀
              let X := axisEnd b u σ
              BddAbove (axisSet b u σ) ∧ 0 < X ∧ IsLeast (B.tailPairs B₀) m ∧ m.2 = τ X ∧
                ∃ α : Curve, α.start = z ∧ α.finish = realPt (σ.sign * X) ∧
                  α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1 ∧ α.map f = B.part 0 m.1 := by
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1,
    MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hballs, hStays, hPieces, hMarks, hBanks, hFill, hArc]
    with x hG hq hb1 hst hpc hmk hbk hfl harc
  intro η e V f b hV hb i σ B₀
  obtain ⟨-, hproper, hsur, -, -, ρ, -, -, hρ⟩ := hq
  have reg : ∀ t e, halfImage η t e = closure (interior (halfImage η t e)) := fun t e => by
    have h1 := hb1.2.2 (ρ.symm t) e
    rwa [hρ, halfImage_retime, ρ.apply_symm_apply] at h1
  obtain ⟨p, hp, hpU⟩ := hpc e V hV
  obtain ⟨a, ha, hfa⟩ := hmk e p f b hp (hpU ▸ hV) (hpU ▸ hb)
  obtain ⟨τ, τmono, τcont, τrun⟩ := wall_reading hp ha hfa σ
  have hcol : walk (γ ^ 2) η 0 (e.select σ.opp σ) = B₀ := by
    have : e.select σ.opp σ = i := by
      show e.select (e.select i.opp i).opp (e.select i.opp i) = i
      cases e <;> cases i <;> rfl
    rw [this]
  replace τrun : ∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ B₀.run (τ r) = f (realPt (σ.sign * r)) := fun r hr =>
    hcol ▸ τrun r hr
  refine ⟨τ, τmono, τrun, ?_⟩
  have hgood : ∀ᵐ s : ℝ, GoodWalks γ (h x) η
      (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => e.sign * s)) := by
    have h1 : ∀ᵐ t : ℝ, GoodWalks γ (h x) η
        (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => t)) :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae hG
    cases e
    · simp only [Side.sign, neg_one_mul]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h1
    · simpa only [Side.sign, one_mul] using h1
  obtain ⟨hbfin, -, fill0, fill3⟩ := hfl e V f b hV hb
  obtain ⟨y1, y2, hchart⟩ := hb.1
  filter_upwards [hgood, harc e V f b hV hb i] with s hGs harcs
  intro hs hsV u hu z hz hbu hfz
  have h := walk_core γ hproper hsur reg hGs (Or.inl (Or.inr ⟨0, rfl⟩)) e hs (Or.inr ⟨0, rfl⟩) (hst e) hV hb hbfin i
    (hbk e V f y1 y2 hV hchart σ) (fill0 σ) (fill3 σ) τmono τcont τrun hsV hu hz hbu hfz True
    (fun _ => harcs hs hsV u hu z hz hbu hfz)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1 trivial⟩

end MoT.Pf.S19_N19_4
