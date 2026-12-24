import MoT.S32L1BF
import MoT.Pf.S02_B1a
import MoT.Pf.S02_B6b

/-!
# 32.L1b, part G: the law of the next points, for all spaces at once

`exists_phi` (see part F) and `wgt_add`: if `φ₁(s,t) + φ₂(t-s,t) = 1` for `0 < s < t`, the two indices add up to `1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1B

open MoT.Lev MoT.S32L1A MoT.Pf.S02_B3b

/-- Fubini on `0 < s < t`. -/
theorem tri_swap {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 t, f s t = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi s, f s t := by
  set D : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < q.2} with hD
  have mD : MeasurableSet D := (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  have h1 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 t, f s t = ∫⁻ t, ∫⁻ s, D.indicator (Function.uncurry f) (s, t) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioo]
      rfl
    · rw [indicator_of_notMem ht]
      refine ((lintegral_congr fun s => indicator_of_notMem (fun h => ht (h.1.trans h.2)) _).trans lintegral_zero).symm
  have h2 : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi s, f s t = ∫⁻ s, ∫⁻ t, D.indicator (Function.uncurry f) (s, t) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioi s
      · rw [indicator_of_mem ht, indicator_of_mem (show (s, t) ∈ D from ⟨hs, ht⟩)]; rfl
      · rw [indicator_of_notMem ht, indicator_of_notMem fun h => ht h.2]
    · rw [indicator_of_notMem hs]
      exact ((lintegral_congr fun t => indicator_of_notMem (fun h => hs h.1) _).trans lintegral_zero).symm
  rw [h1, h2]
  exact lintegral_lintegral_swap ((hf.indicator mD).comp measurable_swap).aemeasurable

theorem meas_wgt {φ : ℝ≥0 → ℝ≥0 → ℝ≥0∞} (h : Measurable (Function.uncurry φ)) :
    Measurable (Function.uncurry fun s t : ℝ => ENNReal.ofReal (Real.exp (-t)) * φ s.toNNReal t.toNNReal) := by
  have h1 : Measurable fun q : ℝ × ℝ => (q.1.toNNReal, q.2.toNNReal) := by fun_prop
  exact (by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (Real.exp (-q.2))).mul (h.comp h1)

/-- **The two indices add up to one.** -/
theorem wgt_add {φ₁ φ₂ : ℝ≥0 → ℝ≥0 → ℝ≥0∞} (h1 : Measurable (Function.uncurry φ₁))
    (h : ∀ s t, 0 < s → s < t → φ₁ s t + φ₂ (t - s) t = 1) : wgt φ₁ + wgt φ₂ = 1 := by
  have m1 := meas_wgt h1
  have e2 : wgt φ₂ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-t)) * φ₂ (t - s).toNNReal t.toNNReal := by
    refine lintegral_congr fun t => ?_
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← lintegral_sub_left_eq_self _ t]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs, indicator_of_mem (show t - s ∈ Ioo 0 t from ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
    · rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs ⟨by linarith [h.2], by linarith [h.1]⟩]
  have m1' : Measurable fun t : ℝ => ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-t)) * φ₁ s.toNNReal t.toNNReal := by
    have : ∀ t : ℝ, ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-t)) * φ₁ s.toNNReal t.toNNReal =
        ∫⁻ s, {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator (fun q => ENNReal.ofReal (Real.exp (-q.1)) * φ₁ q.2.toNNReal q.1.toNNReal) (t, s) := fun t => by
      rw [← lintegral_indicator measurableSet_Ioo]; rfl
    simp only [this]
    exact Measurable.lintegral_prod_right' ((m1.comp measurable_swap).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)))
  rw [e2]
  unfold wgt
  rw [← lintegral_add_left m1']
  have e3 : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-t)) * φ₁ s.toNNReal t.toNNReal) +
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-t)) * φ₂ (t - s).toNNReal t.toNNReal = ∫⁻ _ in Ioo 0 t, ENNReal.ofReal (Real.exp (-t)) := by
    intro t ht
    have m3 : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-t)) * φ₁ s.toNNReal t.toNNReal := m1.comp measurable_prodMk_right
    rw [← lintegral_add_left m3]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [← mul_add, (by rw [NNReal.sub_def, Real.coe_toNNReal _ (le_of_lt ht), Real.coe_toNNReal _ hs.1.le] : (t - s).toNNReal = t.toNNReal - s.toNNReal),
      h _ _ (Real.toNNReal_pos.2 hs.1) ((Real.toNNReal_lt_toNNReal_iff (hs.1.trans hs.2)).2 hs.2), mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi e3, tri_swap (f := fun _ t => ENNReal.ofReal (Real.exp (-t))) (by fun_prop)]
  simp only [lint_exp, neg_zero, Real.exp_zero, ENNReal.ofReal_one]

section Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} {T : ℝ≥0 → Ω → ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem meas_nTm (h : Sub β P T) (s : ℝ≥0) : Measurable (nTm T s) :=
  Measurable.comp (g := Function.uncurry (nTm T)) (f := fun ω => (s, ω)) (measurable_nTm h) measurable_prodMk_left

/-- `φ(s,t) = P(D_s ≤ t)`. -/
def ph (P : Measure Ω) (T : ℝ≥0 → Ω → ℝ≥0) (s t : ℝ≥0) : ℝ≥0∞ := P {ω | nTm T s ω ≤ t}

theorem meas_ph (h : Sub β P T) : Measurable (Function.uncurry (ph P T)) := by
  have h1 : Measurable fun q : (ℝ≥0 × ℝ≥0) × Ω => nTm T q.1.1 q.2 :=
    Measurable.comp (g := Function.uncurry (nTm T)) (f := fun q : (ℝ≥0 × ℝ≥0) × Ω => (q.1.1, q.2)) (measurable_nTm h) (by fun_prop)
  have h2 : MeasurableSet {q : (ℝ≥0 × ℝ≥0) × Ω | nTm T q.1.1 q.2 ≤ q.1.2} := measurableSet_le h1 (by fun_prop)
  exact measurable_measure_prodMk_left (ν := P) h2

/-- One time `s`. -/
theorem int_ph (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (Real.exp (-t)) * ph P T s.toNNReal t.toNNReal =
      ENNReal.ofReal (∫ ω, Real.exp (-1 * (nT T s.toNNReal ω : ℝ)) ∂P) := by
  set A : Set (ℝ × Ω) := {q | nTm T s.toNNReal q.2 ≤ q.1.toNNReal} with hA
  have mA : MeasurableSet A := measurableSet_le ((meas_nTm h _).comp measurable_snd) (measurable_real_toNNReal.comp measurable_fst)
  have mI : Measurable fun q : ℝ × Ω => ENNReal.ofReal (Real.exp (-q.1)) * A.indicator 1 q :=
    (by fun_prop : Measurable fun q : ℝ × Ω => ENNReal.ofReal (Real.exp (-q.1))).mul (measurable_one.indicator mA)
  have e1 : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-t)) * ph P T s.toNNReal t.toNNReal =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-t)) * A.indicator 1 (t, ω) ∂P := fun t => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact (lintegral_indicator_one (measurableSet_le (meas_nTm h _) measurable_const)).symm
  simp only [e1]
  rw [lintegral_lintegral_swap (f := fun t ω => ENNReal.ofReal (Real.exp (-t)) * A.indicator 1 (t, ω)) mI.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_expneg (f := nT T s.toNNReal) (measurable_coe_nnreal_real.comp_aemeasurable (next_thm h hβ s.toNNReal).1) zero_le_one)
      (.of_forall fun _ => (Real.exp_pos _).le)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_path h] with ω h2
  have h1 := nTm_eq h2 s.toNNReal
  have h4 : s ≤ nT T s.toNNReal ω := Real.toNNReal_le_iff_le_coe.1 (nT_spec h2 s.toNNReal).2
  generalize nT T s.toNNReal ω = d at h1 h4
  rw [neg_one_mul, ← lint_exp d, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (d : ℝ)] with t ht
  by_cases hdt : (d : ℝ) < t
  · rw [indicator_of_mem (show t ∈ Ioi s from h4.trans_lt hdt), indicator_of_mem (show t ∈ Ioi (d : ℝ) from hdt),
      indicator_of_mem (show (t, ω) ∈ A by
        show nTm T s.toNNReal ω ≤ t.toNNReal
        rw [h1]; exact NNReal.le_toNNReal_of_coe_le hdt.le), Pi.one_apply, mul_one]
  · rw [indicator_of_notMem (show t ∉ Ioi (d : ℝ) from hdt)]
    by_cases hst : t ∈ Ioi s
    · rw [indicator_of_mem hst, indicator_of_notMem, mul_zero]
      show ¬ nTm T s.toNNReal ω ≤ t.toNNReal
      rw [h1]
      intro h5
      have h6 := NNReal.coe_le_coe.2 h5
      rw [Real.coe_toNNReal t (le_of_lt (lt_trans hs hst))] at h6
      exact hdt (lt_of_le_of_ne h6 (Ne.symm ht))
    · rw [indicator_of_notMem hst]

theorem wgt_ph (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) : wgt (ph P T) = ENNReal.ofReal β := by
  unfold wgt
  rw [tri_swap (meas_wgt (meas_ph h)), ← int_next h hβ]
  exact setLIntegral_congr_fun measurableSet_Ioi fun s hs => int_ph h hβ hs

/-- The law of the next points is the same for all stable subordinators of index `β`. -/
theorem law_ph (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T' : ℝ≥0 → Ω' → ℝ≥0} (hT' : IsStableSub β 1 (fun v ω => (T' v ω : ℝ)) P') (hpath : ∀ᵐ ω ∂P', Path fun v => T' v ω) :
    (∀ s t, P' {ω | next (closure (range fun v => T' v ω)) s ≤ t} = ph P T s t) ∧
      ∀ s, 0 < s → ∀ᵐ ω ∂P', s ∉ closure (range fun v => T' v ω) := by
  have hone : ∀ v, IdentDistrib (fun ω => (T' v ω : ℝ)) (fun ω => (T v ω : ℝ)) P' P := fun v => by
    refine Pf.S27_F1.identDistrib_of_laplace (hT'.meas v) (h.stable.meas v) (fun l hl => integrable_expneg (hT'.meas v) hl)
      (fun l hl => integrable_expneg (h.stable.meas v) hl) fun l hl => ?_
    rw [hT'.laplace v l hl, h.stable.laplace v l hl]
  set G : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ≥0 := fun y => (Pf.S02_B6b.Psi y).1 with hG
  have hlaw := (Pf.S27_F1.identDistrib_of_isLevy hT'.toIsLevy h.stable.toIsLevy hone).comp
    (show Measurable G from measurable_fst.comp Pf.S02_B6b.measurable_Psi)
  have h1 : ∀ᵐ ω ∂P', G (path (fun v ω => (T' v ω : ℝ)) ω) = fun s => nT T' s ω :=
    hpath.mono fun ω h => congrArg Prod.fst (Pf.S02_B6b.Psi_path h)
  have h2 : ∀ᵐ ω ∂P, G (path (fun v ω => (T v ω : ℝ)) ω) = fun s => nT T s ω :=
    (ae_path h).mono fun ω h => congrArg Prod.fst (Pf.S02_B6b.Psi_path h)
  refine ⟨fun s t => ?_, fun s hs => ?_⟩
  · have h3 := hlaw.measure_mem_eq (s := {d : ℝ≥0 → ℝ≥0 | d s ≤ t}) (measurableSet_le (measurable_pi_apply s) measurable_const)
    have h4 : P' {ω | next (closure (range fun v => T' v ω)) s ≤ t} =
        P' ((G ∘ path fun v ω => (T' v ω : ℝ)) ⁻¹' {d : ℝ≥0 → ℝ≥0 | d s ≤ t}) := measure_congr (h1.mono fun ω h5 => by
      refine propext ?_
      show nT T' s ω ≤ t ↔ G (path (fun v ω => (T' v ω : ℝ)) ω) s ≤ t
      rw [h5])
    have h6 : ph P T s t = P ((G ∘ path fun v ω => (T v ω : ℝ)) ⁻¹' {d : ℝ≥0 → ℝ≥0 | d s ≤ t}) := measure_congr (by
      filter_upwards [h2, ae_path h] with ω h5 h7
      refine propext ?_
      show nTm T s ω ≤ t ↔ G (path (fun v ω => (T v ω : ℝ)) ω) s ≤ t
      rw [h5, nTm_eq h7])
    rw [h4, h6]
    exact h3
  · have h3 : ∀ᵐ ω ∂P, (G ∘ path fun v ω => (T v ω : ℝ)) ω ∈ {d : ℝ≥0 → ℝ≥0 | d s ≠ s} := by
      filter_upwards [h2, notMem h hβ hs, ae_path h] with ω h4 h5 h6
      show G (path (fun v ω => (T v ω : ℝ)) ω) s ≠ s
      rw [h4]
      intro h7
      have h8 := (nT_spec h6 s).1
      have h9 : nT T s ω = s := h7
      rw [h9] at h8
      exact h5 h8
    have h4 := hlaw.symm.ae_mem_snd (t := {d : ℝ≥0 → ℝ≥0 | d s ≠ s}) 
      ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ≥0) s) (measurableSet_singleton s)).compl h3
    filter_upwards [h1, h4, hpath] with ω h5 h6 h7 h8
    have h9 : G (path (fun v ω => (T' v ω : ℝ)) ω) s ≠ s := h6
    rw [h5] at h9
    exact h9 (le_antisymm (nT_le h8 le_rfl) (nT_spec h7 s).2)

end Model

universe u

/-- **The law of the next points.** -/
theorem exists_phi {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) : ∃ φ, Phi.{u} β φ := by
  obtain ⟨Ω₀, _, P₀, N, hP, -, hN⟩ := Pf.S02_B1a.exists_poisson (Pf.S02_B3.stableInt β)
  obtain ⟨T, hT, -⟩ := bridge hβ hN
  exact ⟨ph P₀ T, meas_ph hT, wgt_ph hT hβ, fun h1 h2 => law_ph hT hβ h1 h2⟩

end MoT.S32L1B
