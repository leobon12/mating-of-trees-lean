import MoT.S21BRA
import MoT.Pf.S21_H2
import MoT.S19BRA

/-!
# Bridge 21.H1, 21.H2: our forms (`SkBa`) from other forms (`Sec21H1`)

* `S21BR.n21_H1`: from `Pf.S21_H1.h21_1`.
* `S21BR.n21_H2`: from `Pf.S21_H2.h21_2_record`, for the charts of the given list, and the reading of the half, `S19BRA.n19_3_read`.
* `S21BR.n21_H2_onto`: the bank points from `Pf.S21_H2.h21_2_onto`; that every level is reached, which is not in their form, from the continuity of `Z`
  and its infimum `-∞` on both sides (`JNH.n20_5`).

Same types as in `SkBa`. `S21BR.n21_H1` uses also the proved clock
`Pf.S17_N17_3.quantum_clock`, which itself still rests on numbered statements of Sections 3 and 4 (`GEN.exists_latC`, `anc_3_1`, `anc_3_text_fields`,
`anc_4_text_level`, `anc_4_text_decay`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.SkB MoT.Sec21H MoT.Pf.S19_N19_U

namespace MoT.S21BR

/-- **21.H1**, our form. -/
theorem n21_H1 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ i, ∀ u ≥ 0, ∀ v ≥ 0,
        (a + e.sign * u, a + e.sign * v) ∈ treeRel (fun t => coord i (Z t)) → SameHat η a e r V b u v := by
  intro Ω _ γ hγ P h ξ hC a e
  filter_upwards [MoT.Pf.S21_H1.h21_1 γ hγ P h ξ hC fun _ => a, curve_facts hγ hC] with x hx hc
  intro η Z r V F b H i u hu v hv huv
  exact sameHat_of_halfSame H hc.1 hc.2.1 hc.2.2 (hx a (Or.inl ⟨0, rfl⟩) e i u v hu hv huv)

theorem realPt_ne {s : Side} {X : ℝ} (hX : X ≠ 0) : realPt (s.sign * X) ≠ pt 0 := by
  intro h
  have h1 : ((s.sign * X : ℝ) : ℂ) = 0 := OnePoint.coe_injective h
  have h2 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  exact mul_ne_zero h2 hX (Complex.ofReal_eq_zero.1 h1)

/-- A landing point in the chart of the list is the value of the timed curve. -/
theorem landing_self {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} {V : ℕ → Region}
    {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph} (H : HalfLift γ h c a e r V F b) {n : ℕ} (hn : (r n).isSome) {w : Sph} {u : ℝ}
    (hw : (w, u) ∈ landing c a e (chartOf r V F (V n))) : u ∈ beadTimes c a e (V n) ∧ b n u = w := by
  obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
  have hL := (H.entry n l p hlp).2
  obtain ⟨x, y, hF⟩ := hL.chart
  rw [chartOf_eq H hn] at hw
  exact landing_read hL hF.1.1.2.2.1.mapsTo continuous_id (mapsTo_id _) (fun _ _ => rfl) hw

theorem halfZ_nonpos {Z : ℝ → ℝ × ℝ} {a : ℝ} {e i : Side} {u : ℝ} (hu : IsRecord (halfZ Z a e i) u) : halfZ Z a e i u ≤ 0 := by
  have h1 := hu.2 0 ⟨le_rfl, hu.1⟩
  have h2 : halfZ Z a e i 0 = 0 := by cases i <;> simp [halfZ, coord, Side.select]
  exact h2 ▸ h1

/-- **21.H2, records**, our form. -/
theorem n21_H2 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ i u, IsRecord (halfZ Z a e i) u →
        OnBank γ η a e r V b (bankOf e i) u (-halfZ Z a e i u) := by
  intro Ω _ γ hγ P h ξ hC a e
  filter_upwards [MoT.Pf.S21_H2.h21_2_record γ hγ P h ξ hC fun _ => a, MoT.S19BRA.n19_3_read γ hγ P h ξ hC a e] with x hx hR
  intro η Z r V F b H i u hu
  have R := hR r V F b H
  obtain ⟨-, h1⟩ := hx a (Or.inl ⟨0, rfl⟩) e
  obtain ⟨hin, hout⟩ := h1 (chartOf r V F) (chartOf_block H) i u hu
  refine ⟨neg_nonneg.2 (halfZ_nonpos hu), ?_⟩
  by_cases hI : ∃ n, (r n).isSome ∧ u ∈ interior (beadTimes η a e (V n))
  · obtain ⟨n, hn, hnu⟩ := hI
    obtain ⟨X, hX, hl, hlen⟩ := hin (V n) (comp_of H hn) (times_both R hn hnu).1 (times_both R hn hnu).2
    obtain ⟨-, hbu⟩ := landing_self H hn hl
    have hX0 : X ≠ 0 := by
      rintro rfl
      exact opening_notMem R hn hnu (hbu.trans (by simp [realPt]))
    exact Or.inl ⟨n, X, hn, hnu, lt_of_le_of_ne hX hX0.symm, hbu, (bankPos_eq H R hn _ X).trans hlen.symm⟩
  · push Not at hI
    refine Or.inr ⟨hI, ?_⟩
    refine (hout fun U hU => ?_).trans ?_
    · obtain ⟨n, ⟨hn, rfl⟩, -⟩ := H.all U hU
      exact side_of_notMem R hn (hI n hn)
    refine (tsum_blocks H (fun U => bankTotal γ (chg γ hWin (localCoord (chartOf r V F U)) (h x)) (bankOf e i))
      (fun U => ∀ v ∈ timesIn η a e U, v ≤ u) (fun j => beadTimes η a e (V j) ⊆ Iic u) fun j hj => ?_).trans
      (tsum_congr fun j => ite_congr rfl (fun hj => by rw [fieldAt_eq H hj.1]) fun _ => rfl)
    rw [← closure_timesIn R hj]
    exact ⟨fun h v hv => h (subset_closure hv), fun h => closure_minimal h isClosed_Iic⟩

/-- Every level is reached at a record time. -/
theorem level_reached {z : ℝ → ℝ × ℝ} {i : Side} (hc : Continuous fun t => coord i (z t))
    (h1 : Tendsto (fun t => sInf ((fun t => coord i (z t)) '' Icc 0 t)) atTop atBot)
    (h2 : Tendsto (fun t => sInf ((fun t => coord i (z t)) '' Icc t 0)) atBot atBot) (a : ℝ) (e : Side) {y : ℝ} (hy : 0 ≤ y) :
    ∃ u, IsRecord (halfZ z a e i) u ∧ halfZ z a e i u = -y := by
  set g : ℝ → ℝ := fun t => coord i (z t) with hg
  have hZ : ∀ u, halfZ z a e i u = g (a + e.sign * u) - g a := fun u => by cases i <;> rfl
  have hZc : Continuous (halfZ z a e i) := by
    rw [show halfZ z a e i = fun u => g (a + e.sign * u) - g a from funext hZ]
    exact (hc.comp (by fun_prop)).sub continuous_const
  have h0 : halfZ z a e i 0 = 0 := by rw [hZ]; simp
  have low : ∃ u, 0 ≤ u ∧ halfZ z a e i u ≤ -y := by
    by_contra hno
    push Not at hno
    obtain ⟨m, hm⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := a)).bddBelow_image hc.continuousOn
    have hm' : ∀ s ∈ uIcc 0 a, m ≤ g s := fun s hs => hm (mem_image_of_mem _ hs)
    have hside : ∀ s, (∃ u, 0 ≤ u ∧ s = a + e.sign * u) → g a - y ≤ g s := by
      rintro s ⟨u, hu, rfl⟩
      have := hno u hu
      rw [hZ] at this
      linarith
    cases e with
    | right =>
      obtain ⟨t, ht, ht0⟩ := ((h1.eventually (eventually_lt_atBot (min m (g a - y)))).and (eventually_ge_atTop 0)).exists
      refine absurd ht (not_lt.2 (le_csInf ((nonempty_Icc.2 ht0).image _) ?_))
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total a s with has | has
      · exact (min_le_right _ _).trans (hside s ⟨s - a, sub_nonneg.2 has, by simp [Side.sign]⟩)
      · exact (min_le_left _ _).trans (hm' s (mem_uIcc.2 (Or.inl ⟨hs.1, has⟩)))
    | left =>
      obtain ⟨t, ht, ht0⟩ := ((h2.eventually (eventually_lt_atBot (min m (g a - y)))).and (eventually_le_atBot 0)).exists
      refine absurd ht (not_lt.2 (le_csInf ((nonempty_Icc.2 ht0).image _) ?_))
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total s a with has | has
      · exact (min_le_right _ _).trans (hside s ⟨a - s, sub_nonneg.2 has, by simp [Side.sign]⟩)
      · exact (min_le_left _ _).trans (hm' s (mem_uIcc.2 (Or.inr ⟨has, hs.2⟩)))
  have ivt : ∀ v, 0 ≤ v → halfZ z a e i v ≤ -y → ∃ w ∈ Icc 0 v, halfZ z a e i w = -y := fun v hv hvy =>
    intermediate_value_Icc' hv hZc.continuousOn ⟨hvy, by rw [h0]; linarith⟩
  obtain ⟨u1, hu1, hu1y⟩ := low
  obtain ⟨w1, hw1, hw1y⟩ := ivt u1 hu1 hu1y
  set A : Set ℝ := {u | 0 ≤ u ∧ halfZ z a e i u = -y} with hA
  have hAc : IsClosed A := isClosed_Ici.inter (isClosed_eq hZc continuous_const)
  have hAb : BddBelow A := ⟨0, fun u hu => hu.1⟩
  have hmem : sInf A ∈ A := hAc.csInf_mem ⟨w1, hw1.1, hw1y⟩ hAb
  refine ⟨sInf A, ⟨hmem.1, fun v hv => ?_⟩, hmem.2⟩
  by_contra hlt
  rw [hmem.2, not_le] at hlt
  obtain ⟨w, hw, hwy⟩ := ivt v hv.1 hlt.le
  have h3 : sInf A ≤ w := csInf_le hAb ⟨hw.1, hwy⟩
  have h4 : w = v := le_antisymm hw.2 (hv.2.trans h3)
  rw [← h4, hwy] at hlt
  exact lt_irrefl _ hlt

/-- **21.H2, onto**, our form. -/
theorem n21_H2_onto : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ i,
        (∀ y ≥ 0, ∃ u, IsRecord (halfZ Z a e i) u ∧ halfZ Z a e i u = -y) ∧
          ∀ n, (r n).isSome → ∀ X > 0, bankPos γ (forget r) (bankOf e i) n X < ⊤ ∧
            ∃ u ∈ interior (beadTimes η a e (V n)), IsRecord (halfZ Z a e i) u ∧ b n u = realPt ((bankOf e i).sign * X) ∧
              halfZ Z a e i u = -(bankPos γ (forget r) (bankOf e i) n X).toReal := by
  intro Ω _ γ hγ P h ξ hC a e
  filter_upwards [MoT.Pf.S21_H2.h21_2_onto γ hγ P h ξ hC fun _ => a, MoT.S19BRA.n19_3_read γ hγ P h ξ hC a e,
    MoT.JNH.n20_5 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) (TopologicalSpace.denseRange_denseSeq ℂ)] with x hx hR hT
  intro η Z r V F b H i
  have R := hR r V F b H
  refine ⟨fun y hy => level_reached (hT i).1 (hT i).2.1.1 (hT i).2.1.2 a e hy, fun n hn X hX => ?_⟩
  obtain ⟨-, -, -, h1⟩ := hx a (Or.inl ⟨0, rfl⟩) e (chartOf r V F) (chartOf_block H) i (V n) (comp_of H hn)
  obtain ⟨u, hu, hl, hlen⟩ := h1 X hX.le
  obtain ⟨huB, hbu⟩ := landing_self H hn hl
  have hu' : IsRecord (halfZ Z a e i) u := hu
  have hpos : bankPos γ (forget r) (bankOf e i) n X = ENNReal.ofReal (-halfZ Z a e i u) :=
    (bankPos_eq H R hn _ X).trans hlen.symm
  refine ⟨hpos ▸ ENNReal.ofReal_lt_top, u, mem_interior_of R hn huB ?_ ?_, hu', hbu, ?_⟩
  · exact hbu ▸ realPt_ne hX.ne'
  · exact hbu ▸ OnePoint.coe_ne_infty _
  · rw [hpos, ENNReal.toReal_ofReal (neg_nonneg.2 (halfZ_nonpos hu')), neg_neg]

end MoT.S21BR
