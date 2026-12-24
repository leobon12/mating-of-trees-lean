import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S17CutData
import IGBlueprint.S76QuantumData
import MoT.Pf.S27_F1

/-!
# 27.F4, part F: two integrals of the exponential law; the mean of the stable process
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec27
open scoped NNReal ENNReal

namespace MoT.S27F4

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}

/-! ## The exponential law -/

lemma lintegral_exp {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * f t ∂leb = ∫⁻ s, f s.toNNReal ∂expMeasure 1 := by
  have h1 : Measurable fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-t)) * f t := by fun_prop
  rw [leb, lintegral_map h1 measurable_real_toNNReal, ← lintegral_indicator measurableSet_Ici]
  have h2 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have h3 : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [h2, lintegral_withDensity_eq_lintegral_mul volume h3 (g := fun s : ℝ => f s.toNNReal) (hf.comp measurable_real_toNNReal)]
  refine lintegral_congr fun s => ?_
  rcases lt_or_ge s 0 with h | h
  · rw [indicator_of_notMem (by simpa using h), Pi.mul_apply, exponentialPDF_of_neg h, zero_mul]
  · rw [indicator_of_mem (by simpa using h), Pi.mul_apply, exponentialPDF_of_nonneg h, one_mul, one_mul, Real.coe_toNNReal s h]

/-- `∫ (z - u)⁺ Π(dz)`. -/
def ovr (p u : ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (z - u) ∂levyUp p

lemma ovr_anti (p : ℝ) : Antitone (ovr p) := fun _ _ h =>
  lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (by linarith)

lemma ovr_eq {p u : ℝ} (hp : 1 < p ∧ p < 2) (hu : 0 < u) :
    ovr p u = ENNReal.ofReal (cStable p * u ^ (1 - p) / (p * (p - 1))) := by
  have h1 := Pf.S27_F1.inner_int one_pos hp hu
  rw [one_mul] at h1
  rw [← h1, ovr, Pf.S27_F1.levyUp_eq, ← setLIntegral_eq_of_support_subset (s := Ioi u),
    Pf.S27_F1.setLIntegral_PiSt 1 p measurableSet_Ioi (Ioi_subset_Ioi hu.le) (by fun_prop)]
  · simp only [one_mul]
  · intro z hz
    by_contra h
    exact hz (ENNReal.ofReal_of_nonpos (sub_nonpos.2 (not_lt.1 h)))

lemma exp_ovr {p : ℝ} (hp : 1 < p ∧ p < 2) : ∫⁻ u, ovr p u ∂expMeasure 1 = 1 := by
  have h2 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have h3 : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [h2, lintegral_withDensity_eq_lintegral_mul _ h3 (ovr_anti p).measurable,
    ← lintegral_gammaPDF_eq_one (show 0 < 2 - p by linarith [hp.2]) one_pos]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := 0))] with u hu
  have hu' : u ≠ 0 := hu
  rcases hu'.lt_or_gt with h | h
  · rw [Pi.mul_apply, exponentialPDF_of_neg h, zero_mul, gammaPDF_of_neg h]
  · rw [Pi.mul_apply, exponentialPDF_of_nonneg h.le, gammaPDF_of_nonneg h.le, ovr_eq hp h, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hG : Real.Gamma (2 - p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hp.2])).ne'
    have h4 : p ≠ 0 := by linarith [hp.1]
    have h5 : p - 1 ≠ 0 := by linarith [hp.1]
    rw [cStable, Real.one_rpow, show 2 - p - 1 = 1 - p by ring]
    field_simp

lemma exp_mean : ∫⁻ u, ENNReal.ofReal u ∂expMeasure 1 = 1 := by
  have h2 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have h3 : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [h2, lintegral_withDensity_eq_lintegral_mul _ h3 (by fun_prop), ← lintegral_gammaPDF_eq_one (zero_lt_two' ℝ) one_pos]
  refine lintegral_congr fun u => ?_
  rcases lt_or_ge u 0 with h | h
  · rw [Pi.mul_apply, exponentialPDF_of_neg h, zero_mul, gammaPDF_of_neg h]
  · rw [Pi.mul_apply, exponentialPDF_of_nonneg h, gammaPDF_of_nonneg h, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.one_rpow, Real.Gamma_two]
    ring

/-! ## The mean -/

/-- The mean of `X_t` is at most zero (it is zero). -/
theorem mean_le {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) :
    Integrable (X t) P ∧ ∫ ω, X t ω ∂P ≤ 0 := by
  set f : ℕ → ℝ → ℝ := fun n x => (n + 1) * (1 - Real.exp (-(1 / ((n : ℝ) + 1)) * x)) with hf
  have hfi : ∀ n, Integrable (fun ω => f n (X t ω)) P := fun n =>
    ((integrable_const 1).sub (Pf.S27_F1.integrable_laplace hX t (1 / ((n : ℝ) + 1)) (by positivity))).const_mul _
  have hfm : ∀ n, ∫ ω, f n (X t ω) ∂P ≤ 0 := by
    intro n
    have h1 := Pf.S27_F1.integrable_laplace hX t (1 / ((n : ℝ) + 1)) (by positivity)
    simp only [hf]
    rw [integral_const_mul, integral_sub (integrable_const 1) h1, hX.laplace t _ (by positivity)]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have : 0 ≤ 1 * (t : ℝ) * (1 / ((n : ℝ) + 1)) ^ p := by positivity
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this ⊢
    linarith [Real.one_le_exp this]
  have hf0 : ∀ n x, f 0 x ≤ f n x := by
    intro n x
    simp only [hf]
    have h1 := one_add_mul_le_pow (a := Real.exp (-(1 / ((n : ℝ) + 1)) * x) - 1)
      (by linarith [Real.exp_pos (-(1 / ((n : ℝ) + 1)) * x)]) (n + 1)
    rw [add_sub_cancel, ← Real.exp_nat_mul] at h1
    have h2 : ((n + 1 : ℕ) : ℝ) * (-(1 / ((n : ℝ) + 1)) * x) = -(1 / (((0 : ℕ) : ℝ) + 1)) * x := by
      push_cast; field_simp; simp
    rw [h2] at h1
    push_cast at h1 ⊢
    linarith
  have hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 x) := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s * x)) x 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).neg).mul_const x).exp).const_sub 1
      simpa using this
    have h2 := h1.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), Eventually.of_forall fun n => (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact this.ne' : (1 / ((n : ℝ) + 1)) ∈ ({0}ᶜ : Set ℝ))⟩)
    refine h2.congr fun n => ?_
    simp [hf]
  have hg : ∀ n ω, 0 ≤ f n (X t ω) - f 0 (X t ω) := fun n ω => sub_nonneg.2 (hf0 n _)
  have hle : ∀ ω, 0 ≤ X t ω - f 0 (X t ω) := fun ω =>
    ge_of_tendsto' ((hlim (X t ω)).sub_const _) fun n => hg n ω
  have hF : ∫⁻ ω, ENNReal.ofReal (X t ω - f 0 (X t ω)) ∂P ≤ ENNReal.ofReal (-∫ ω, f 0 (X t ω) ∂P) := by
    have h1 : ∀ ω, ENNReal.ofReal (X t ω - f 0 (X t ω)) = liminf (fun n => ENNReal.ofReal (f n (X t ω) - f 0 (X t ω))) atTop :=
      fun ω => ((ENNReal.tendsto_ofReal ((hlim (X t ω)).sub_const _)).liminf_eq).symm
    simp_rw [h1]
    refine (lintegral_liminf_le' fun n => ((hfi n).sub (hfi 0)).aemeasurable.ennreal_ofReal).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans (liminf_const _).le
    rw [← ofReal_integral_eq_lintegral_ofReal ((hfi n).sub (hfi 0)) (ae_of_all _ fun ω => hg n ω)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := integral_sub (hfi n) (hfi 0)
    simp only [Pi.sub_apply] at h2 ⊢
    linarith [hfm n]
  have hi : Integrable (fun ω => X t ω - f 0 (X t ω)) P :=
    (lintegral_ofReal_ne_top_iff_integrable ((hX.meas t).sub (hfi 0).aemeasurable).aestronglyMeasurable (ae_of_all _ hle)).1
      (hF.trans_lt ENNReal.ofReal_lt_top).ne
  have hXi : Integrable (X t) P := 
    (hi.add (hfi 0)).congr (ae_of_all _ fun ω => by simp)
  refine ⟨hXi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hle), ENNReal.ofReal_le_ofReal_iff (by linarith [hfm 0]),
    integral_sub hXi (hfi 0)] at hF
  linarith

end MoT.S27F4
