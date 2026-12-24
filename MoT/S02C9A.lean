import MoT.Pf.S27_F1b
import MoT.S32L5M

/-!
# 2.C9, part A: the centred Poisson integral of a signed function

`campbell`: the mean of `∫ g dN` is `∫ g dM`. `centred_le`: the mean of `|∫ g dN - ∫ g dM|` is at most
`2 (∫_C g² dM)^{1/2} + 2 ∫_{Cᶜ} |g| dM`, for `g` with support of finite mass. `integral_mark`: integrals of a point measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S27_F1
open scoped NNReal ENNReal

namespace MoT.S02C9

section

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {N : Ω → Measure S} {M : Measure S}

lemma ae_integrable [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {g : S → ℝ} (hg : Measurable g)
    (hi : Integrable g M) : ∀ᵐ ω ∂P, Integrable g (N ω) := by
  have h1 := mean_lintegral h hN (f := fun x => ‖g x‖ₑ) hg.enorm
  have h2 : ∀ᵐ ω ∂P, ∫⁻ x, ‖g x‖ₑ ∂N ω < ⊤ :=
    ae_lt_top' ((Measure.measurable_lintegral hg.enorm).comp_aemeasurable hN) (by rw [h1]; exact hi.2.ne)
  exact h2.mono fun ω hω => ⟨hg.aestronglyMeasurable, hω⟩

lemma aemeasurable_integral [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {g : S → ℝ} (hg : Measurable g)
    (hi : Integrable g M) : AEMeasurable (fun ω => ∫ x, g x ∂N ω) P := by
  have h1 : AEMeasurable (fun ω => (∫⁻ x, ENNReal.ofReal (g x) ∂N ω).toReal - (∫⁻ x, ENNReal.ofReal (-g x) ∂N ω).toReal) P :=
    ((Measure.measurable_lintegral hg.ennreal_ofReal).comp_aemeasurable hN).ennreal_toReal.sub
      ((Measure.measurable_lintegral hg.neg.ennreal_ofReal).comp_aemeasurable hN).ennreal_toReal
  refine h1.congr ?_
  filter_upwards [ae_integrable h hN hg hi] with ω hω
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω).symm

/-- Campbell's formula for a signed function, with the bound of the first moment. -/
lemma campbell [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {g : S → ℝ} (hg : Measurable g)
    (hi : Integrable g M) :
    ∫⁻ ω, ‖∫ x, g x ∂N ω‖ₑ ∂P ≤ ∫⁻ x, ‖g x‖ₑ ∂M ∧ Integrable (fun ω => ∫ x, g x ∂N ω) P ∧
      ∫ ω, ∫ x, g x ∂N ω ∂P = ∫ x, g x ∂M := by
  have h1 := mean_lintegral h hN (f := fun x => ‖g x‖ₑ) hg.enorm
  have hle : ∫⁻ ω, ‖∫ x, g x ∂N ω‖ₑ ∂P ≤ ∫⁻ x, ‖g x‖ₑ ∂M := by
    rw [← h1]
    exact lintegral_mono fun ω => enorm_integral_le_lintegral_enorm _
  refine ⟨hle, ⟨(aemeasurable_integral h hN hg hi).aestronglyMeasurable, hle.trans_lt hi.2⟩, ?_⟩
  have key : ∀ f : S → ℝ, Measurable f → Integrable f M →
      Integrable (fun ω => (∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal) P ∧
        ∫ ω, (∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal ∂P = (∫⁻ x, ENNReal.ofReal (f x) ∂M).toReal := by
    intro f hf hfi
    have h2 := mean_lintegral h hN (f := fun x => ENNReal.ofReal (f x)) hf.ennreal_ofReal
    have h3 : ∫⁻ x, ENNReal.ofReal (f x) ∂M ≠ ⊤ :=
      ((lintegral_mono fun x => Real.ofReal_le_enorm (f x)).trans_lt hfi.2).ne
    have h4 : AEMeasurable (fun ω => ∫⁻ x, ENNReal.ofReal (f x) ∂N ω) P :=
      (Measure.measurable_lintegral hf.ennreal_ofReal).comp_aemeasurable hN
    refine ⟨integrable_toReal_of_lintegral_ne_top h4 (by rw [h2]; exact h3), ?_⟩
    rw [integral_toReal h4 (ae_lt_top' h4 (by rw [h2]; exact h3)), h2]
  obtain ⟨a1, a2⟩ := key g hg hi
  obtain ⟨b1, b2⟩ := key (fun x => -g x) hg.neg hi.neg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, ← a2, ← b2, ← integral_sub a1 b1]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable h hN hg hi] with ω hω
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω

/-- One sign: the first moment of the centred integral over `B` is at most the root of `∫_B f²`. -/
lemma centred_one [SigmaFinite M] (h : IsPoisson N M P) (hN : Measurable N) {B : Set S} (hB : MeasurableSet B) (hM : M B ≠ ⊤)
    {f : S → ℝ≥0∞} (hf : Measurable f) (h1 : ∫⁻ x in B, f x ∂M ≠ ⊤) (h2 : ∫⁻ x in B, f x ^ 2 ∂M ≠ ⊤) :
    ∫⁻ ω, ‖(∫⁻ x in B, f x ∂N ω).toReal - (∫⁻ x in B, f x ∂M).toReal‖ₑ ∂P ≤ (∫⁻ x in B, f x ^ 2 ∂M) ^ (1 / 2 : ℝ) := by
  have := MoT.POIA.isProbabilityMeasure h
  obtain ⟨hm, h3, -, h4⟩ := centred h hN hB hM hf h1 h2
  set Y := fun ω => (∫⁻ x in B, f x ∂N ω).toReal - (∫⁻ x in B, f x ∂M).toReal
  have h5 : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P = ∫⁻ x in B, f x ^ 2 ∂M := by
    rw [← ENNReal.ofReal_toReal h2, ← h4, ofReal_integral_eq_lintegral_ofReal h3.integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  have h6 := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (p := 1) (q := 2) one_le_two hm.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top] at h6
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, h5] at h6
  exact h6

/-- **The bound of the centred integral**: square integrable on `C`, integrable outside. -/
lemma centred_le [SigmaFinite M] (h : IsPoisson N M P) (hN : Measurable N) {g : S → ℝ} (hg : Measurable g)
    (hi : Integrable g M) {C D : Set S} (hC : MeasurableSet C) (hD : MeasurableSet D) (hMD : M D ≠ ⊤) (h0 : ∀ x ∉ D, g x = 0)
    (h2 : ∫⁻ x in C, ‖g x‖ₑ ^ 2 ∂M ≠ ⊤) :
    ∫⁻ ω, ‖∫ x, g x ∂N ω - ∫ x, g x ∂M‖ₑ ∂P ≤
      2 * (∫⁻ x in C, ‖g x‖ₑ ^ 2 ∂M) ^ (1 / 2 : ℝ) + 2 * ∫⁻ x in Cᶜ, ‖g x‖ₑ ∂M := by
  have := MoT.POIA.isProbabilityMeasure h
  set B := C ∩ D with hBd
  have hB : MeasurableSet B := hC.inter hD
  have hMB : M B ≠ ⊤ := measure_ne_top_of_subset inter_subset_right hMD
  have split : ∀ ν : Measure S, Integrable g ν → ∫ x, g x ∂ν =
      (∫⁻ x in B, ENNReal.ofReal (g x) ∂ν).toReal - (∫⁻ x in B, ENNReal.ofReal (-g x) ∂ν).toReal + ∫ x in Cᶜ, g x ∂ν := by
    intro ν hν
    rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hν.integrableOn, ← integral_add_compl hC hν]
    congr 1
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hC inter_subset_left fun x hx => ?_)
    exact h0 x fun hxD => hx.2 ⟨hx.1, hxD⟩
  have part : ∀ f : S → ℝ, Measurable f → (∀ x, ‖f x‖ₑ = ‖g x‖ₑ) →
      ∫⁻ ω, ‖(∫⁻ x in B, ENNReal.ofReal (f x) ∂N ω).toReal - (∫⁻ x in B, ENNReal.ofReal (f x) ∂M).toReal‖ₑ ∂P ≤
        (∫⁻ x in C, ‖g x‖ₑ ^ 2 ∂M) ^ (1 / 2 : ℝ) := by
    intro f hf hfg
    have a1 : ∫⁻ x in B, ENNReal.ofReal (f x) ∂M ≠ ⊤ := by
      refine ((lintegral_mono fun x => ?_).trans_lt ((setLIntegral_le_lintegral B _).trans_lt hi.2)).ne
      rw [← hfg]; exact Real.ofReal_le_enorm _
    have a2 : ∫⁻ x in B, ENNReal.ofReal (f x) ^ 2 ∂M ≤ ∫⁻ x in C, ‖g x‖ₑ ^ 2 ∂M := by
      refine (lintegral_mono fun x => ?_).trans (lintegral_mono_set inter_subset_left)
      rw [← hfg]; gcongr; exact Real.ofReal_le_enorm _
    exact (centred_one h hN hB hMB hf.ennreal_ofReal a1 (a2.trans_lt h2.lt_top).ne).trans (by gcongr)
  have p1 := part g hg fun _ => rfl
  have p2 := part (fun x => -g x) hg.neg fun x => enorm_neg _
  have p3 : ∫⁻ ω, ‖∫ x in Cᶜ, g x ∂N ω‖ₑ ∂P ≤ ∫⁻ x in Cᶜ, ‖g x‖ₑ ∂M := by
    have hm := mean_lintegral h hN.aemeasurable (f := Cᶜ.indicator fun x => ‖g x‖ₑ) (hg.enorm.indicator hC.compl)
    simp only [lintegral_indicator hC.compl] at hm
    rw [← hm]
    exact lintegral_mono fun ω => enorm_integral_le_lintegral_enorm _
  have mL : ∀ f : S → ℝ, Measurable f → Measurable fun ω => ∫⁻ x in B, ENNReal.ofReal (f x) ∂N ω := by
    intro f hf
    simp_rw [← lintegral_indicator hB]
    exact (Measure.measurable_lintegral (hf.ennreal_ofReal.indicator hB)).comp hN
  set X1 : Ω → ℝ := fun ω => (∫⁻ x in B, ENNReal.ofReal (g x) ∂N ω).toReal - (∫⁻ x in B, ENNReal.ofReal (g x) ∂M).toReal
  set X2 : Ω → ℝ := fun ω => (∫⁻ x in B, ENNReal.ofReal (-g x) ∂N ω).toReal - (∫⁻ x in B, ENNReal.ofReal (-g x) ∂M).toReal
  have m1 : Measurable X1 := (mL g hg).ennreal_toReal.sub_const _
  have m2 : Measurable X2 := (mL _ hg.neg).ennreal_toReal.sub_const _
  calc ∫⁻ ω, ‖∫ x, g x ∂N ω - ∫ x, g x ∂M‖ₑ ∂P
      ≤ ∫⁻ ω, (‖X1 ω‖ₑ + ‖X2 ω‖ₑ + (‖∫ x in Cᶜ, g x ∂N ω‖ₑ + ‖∫ x in Cᶜ, g x ∂M‖ₑ)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_integrable h hN.aemeasurable hg hi] with ω hω
        rw [split _ hω, split _ hi]
        refine le_trans (le_of_eq (congrArg _ (?_ : _ = (X1 ω - X2 ω) + (∫ x in Cᶜ, g x ∂N ω - ∫ x in Cᶜ, g x ∂M)))) ?_
        · simp only [X1, X2]; ring
        · exact (enorm_add_le _ _).trans (add_le_add enorm_sub_le enorm_sub_le)
    _ = (∫⁻ ω, ‖X1 ω‖ₑ ∂P + ∫⁻ ω, ‖X2 ω‖ₑ ∂P) + (∫⁻ ω, ‖∫ x in Cᶜ, g x ∂N ω‖ₑ ∂P + ‖∫ x in Cᶜ, g x ∂M‖ₑ) := by
        rw [lintegral_add_left (f := fun ω => ‖X1 ω‖ₑ + ‖X2 ω‖ₑ) (m1.enorm.add m2.enorm),
          lintegral_add_left (f := fun ω => ‖X1 ω‖ₑ) m1.enorm, lintegral_add_right _ measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
        rw [two_mul, two_mul]
        exact add_le_add (add_le_add p1 p2) (add_le_add p3 (enorm_integral_le_lintegral_enorm _))

end

/-- The integral of a point measure over the labels where the function is not zero. -/
lemma integral_mark {S : Type*} [MeasurableSpace S] {J : Set ℝ≥0} (hJ : J.Countable) {m : ℝ≥0 → S} {f : ℝ≥0 × S → ℝ} (hf : Measurable f)
    {K : Finset ℝ≥0} (hK : ∀ w, w ∈ K → w ∈ J) (h0 : ∀ w ∈ J, w ∉ K → f (w, m w) = 0) :
    Integrable f (markMeasure J m) ∧ ∫ x, f x ∂markMeasure J m = ∑ w ∈ K, f (w, m w) := by
  classical
  have : Countable J := hJ.to_subtype
  set K' : Finset J := K.subtype (· ∈ J) with hK'
  have hout : ∀ w : J, w ∉ K' → f ((w : ℝ≥0), m w) = 0 := fun w hw => h0 w w.2 fun h => hw (Finset.mem_subtype.2 h)
  have hi : Integrable f (markMeasure J m) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, S32L5.lintegral_markMeasure J m hf.enorm, tsum_eq_sum (s := K') fun w hw => by rw [hout w hw, enorm_zero]]
    exact ENNReal.sum_lt_top.2 fun _ _ => enorm_lt_top
  refine ⟨hi, ?_⟩
  rw [markMeasure, integral_sum_measure (by exact hi)]
  simp only [integral_dirac' _ _ hf.stronglyMeasurable]
  rw [tsum_eq_sum (s := K') hout, hK', Finset.sum_subtype_of_mem (fun w => f (w, m w)) hK]

end MoT.S02C9
