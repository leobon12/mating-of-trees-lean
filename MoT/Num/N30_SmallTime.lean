import MoT.Num.N30_Rescale

/-!
# The mean of the clock of a small time

`small_time`: `E m(0,δ] ≤ C δ` for `δ ≤ 1`, the first half of (eq:smallcap), if `E m[0,1]` is finite. The proof dilates the time `δ` to the time one and
removes the constant which appears by one Gaussian change of measure; the exponents add up to `-(2 + c²) + c² = -2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S35J3 MoT.S03F1
open MoT.S03A5 (ex ex_add ex_zero ex_ne_top ex_mono measurable_ex)
open MoT.S03A12 (potL)

variable {γ CA : ℝ} {ρ : ℂ → ℝ} {s : ℝ≥0}

theorem pt1_smul (a : ℝ) (r : HTest) (z : ℂ) : pt1 ρ (a • r) z = a * pt1 ρ r z := by
  unfold pt1 potL
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show Ks ρ w z * (a * r w) = a * (Ks ρ w z * r w)
  ring

theorem pair_smul (K : ℂ → ℂ → ℝ) (a : ℝ) (r : HTest) : pair K (a • r : HTest) (a • r : HTest) = a ^ 2 * pair K r r := by
  unfold pair
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show K z w * (a * r z) * (a * r w) = a ^ 2 * (K z w * r z * r w)
  ring

theorem c_exp (hγ : Zip.Range γ) : cN γ * (bN γ + Q γ) = 2 + cN γ ^ 2 := by
  have := (rng hγ).1
  unfold cN bN Q QuantumZipper.Qc; field_simp; ring

/-- A constant added to the field. -/
theorem dens_const (c : Curve) (a : ℝ) (m : Measure ℝ≥0) (S : Set ℝ≥0) : dens γ c (fun _ => a) m S = ex (cN γ * a) * m S := by
  unfold dens
  rw [withDensity_const]; rfl

theorem dens_le (c : Curve) {φ : ℂ → ℝ} {a : ℝ} (h : ∀ z, cN γ * φ z ≤ a) (m : Measure ℝ≥0) {S : Set ℝ≥0} (hS : MeasurableSet S) :
    dens γ c φ m S ≤ ex a * m S := by
  unfold dens
  rw [withDensity_apply _ hS, ← setLIntegral_const]
  exact lintegral_mono fun t => ex_mono (h _)

theorem pinned_zero (γ : ℝ) (hρ : IsSigma ρ) (hγ : Zip.Range γ) : ∀ᵐ x ∂pairLaw γ ρ, (x.1 - lg γ) (rhoT ρ) = 0 := by
  have p1 := chord_prob hγ
  have p2 := lawH_prob γ ρ
  have hm : Measurable fun g : HField => (g - lg γ) (rhoT ρ) := (Lib.N25_2.measurable_eval (rhoT ρ)).comp (sub_lg_meas γ)
  have h1 : ∀ᵐ g ∂lawH γ ρ, (g - lg γ) (rhoT ρ) = 0 := by
    refine (ae_map_iff (measurable_addlg γ).aemeasurable (hm (measurableSet_singleton 0))).2 ?_
    filter_upwards [(pinned_free hρ).2] with g hg
    show (g + lg γ - lg γ) (rhoT ρ) = 0
    rw [add_sub_cancel_right]; exact hg
  exact (Measure.quasiMeasurePreserving_fst (μ := lawH γ ρ) (ν := chord γ)).ae h1

theorem small_scale (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) : ∃ C : ℝ, ∀ s : ℝ≥0, 1 ≤ s →
    ∫⁻ x, areaClock γ CA x (Ioc 0 (s ^ 2)⁻¹) ∂pairLaw γ ρ ≤ ex C * ENNReal.ofReal ((s : ℝ) ^ 2)⁻¹ * ∫⁻ x, areaClock γ CA x (Ioc 0 1) ∂pairLaw γ ρ := by
  obtain ⟨C, hC⟩ := rs_bounds hρ
  refine ⟨3 / 2 * cN γ ^ 2 * C, fun s hs1 => ?_⟩
  have hs : 0 < s := lt_of_lt_of_le one_pos hs1
  have hs0 : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  obtain ⟨r, hr, hi⟩ := exists_rs (ρ := ρ) hs0
  obtain ⟨hV, hP⟩ := hC s (by exact_mod_cast hs1) r hi
  have hm : mass r = 1 := by
    have := hi fun _ => 1
    simp only [one_mul] at this
    show ∫ y, r y = 1
    rw [this]; exact mass_rhoT hρ
  set c := cN γ with hc
  set ψ : HTest := (-c) • r with hψ
  set A : ℝ := c * (lg γ r + dc γ s) with hA
  have hmp : MeasurePreserving (nrm γ ρ s) (pairLaw γ ρ) (pairLaw γ ρ) := ⟨nrm_meas hγ ρ hs, nrm_law hγ hρ hs⟩
  have hN := ae_nice hγ hρ hCA
  have hF := clk_meas hγ hρ hCA 1
  have h1 : ∀ᵐ x ∂pairLaw γ ρ, areaClock γ CA x (Ioc 0 (s ^ 2)⁻¹) =
      ex A * (ex ((nrm γ ρ s x).1 ψ) * areaClock γ CA (nrm γ ρ s x) (Ioc 0 1)) := by
    filter_upwards [hN, hmp.quasiMeasurePreserving.ae hN, pinned_zero γ hρ hγ] with x hx hy h0
    have h2 := clock_dl hγ hCA hs hx (s ^ 2)⁻¹
    rw [mul_inv_cancel₀ (pow_pos hs 2).ne'] at h2
    rw [← h2, dl_eq hs hr hm h0, (hy.add hγ hCA continuousOn_const).2, dens_const, ← mul_assoc, ← ex_add]
    congr 2
    have h3 : (nrm γ ρ s x).1 ψ = -c * (nrm γ ρ s x).1 r := by rw [hψ, map_smul, smul_eq_mul]
    rw [h3, hA]; ring
  have hG : AEMeasurable (fun y : HField × Curve => ex (y.1 ψ) * areaClock γ CA y (Ioc 0 1)) (pairLaw γ ρ) :=
    ((measurable_ex.comp ((Lib.N25_2.measurable_eval ψ).comp measurable_fst)).aemeasurable).mul hF
  have h4 : ∫⁻ x, ex ((nrm γ ρ s x).1 ψ) * areaClock γ CA (nrm γ ρ s x) (Ioc 0 1) ∂pairLaw γ ρ =
      ∫⁻ y, ex (y.1 ψ) * areaClock γ CA y (Ioc 0 1) ∂pairLaw γ ρ := by
    have hG' : AEMeasurable (fun y : HField × Curve => ex (y.1 ψ) * areaClock γ CA y (Ioc 0 1)) ((pairLaw γ ρ).map (nrm γ ρ s)) := by rw [hmp.map_eq]; exact hG
    have := lintegral_map' hG' hmp.measurable.aemeasurable
    rw [hmp.map_eq] at this
    exact this.symm
  have h5 : ∫⁻ x, areaClock γ CA (addF x (pt1 ρ ψ)) (Ioc 0 1) ∂pairLaw γ ρ ≤ ex (c ^ 2 * C) * ∫⁻ x, areaClock γ CA x (Ioc 0 1) ∂pairLaw γ ρ := by
    rw [← lintegral_const_mul'' _ hF]
    refine lintegral_mono_ae ?_
    filter_upwards [hN] with x hx
    rw [(hx.add hγ hCA (pt1_cont hρ ψ).continuousOn).2]
    refine dens_le _ (fun z => ?_) _ measurableSet_Ioc
    rw [hψ, pt1_smul]
    have := hP z
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg c)]
  have h6 : kap γ ρ ψ = c ^ 2 * pair (Ks ρ) r r / 2 - c * lg γ r := by
    unfold kap
    rw [hψ, pair_smul, map_smul, smul_eq_mul]; ring
  have h7 : ENNReal.ofReal ((s : ℝ) ^ 2)⁻¹ = ex (-(2 * Real.log s)) := by
    show _ = ENNReal.ofReal (Real.exp _)
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hs0, sq]
  have h8 : A + kap γ ρ ψ + c ^ 2 * C ≤ 3 / 2 * c ^ 2 * C + -(2 * Real.log s) := by
    have h9 : A = c * lg γ r - (2 + c ^ 2) * Real.log s := by
      rw [hA, hc, ← c_exp hγ]; unfold dc; ring
    rw [h6, h9]
    nlinarith [mul_le_mul_of_nonneg_left hV (sq_nonneg c)]
  calc ∫⁻ x, areaClock γ CA x (Ioc 0 (s ^ 2)⁻¹) ∂pairLaw γ ρ
      = ex A * ∫⁻ y, ex (y.1 ψ) * areaClock γ CA y (Ioc 0 1) ∂pairLaw γ ρ := by
        rw [lintegral_congr_ae h1, lintegral_const_mul' _ _ (ex_ne_top _), h4]
    _ = ex A * (ex (kap γ ρ ψ) * ∫⁻ x, areaClock γ CA (addF x (pt1 ρ ψ)) (Ioc 0 1) ∂pairLaw γ ρ) := by rw [tilt_pair hγ hρ ψ hF]
    _ ≤ ex A * (ex (kap γ ρ ψ) * (ex (c ^ 2 * C) * ∫⁻ x, areaClock γ CA x (Ioc 0 1) ∂pairLaw γ ρ)) := by gcongr
    _ = ex (A + kap γ ρ ψ + c ^ 2 * C) * ∫⁻ x, areaClock γ CA x (Ioc 0 1) ∂pairLaw γ ρ := by rw [ex_add, ex_add]; ring
    _ ≤ _ := by rw [h7, ← ex_add]; exact mul_le_mul_left (ex_mono h8) _

/-- **The clock of a small time.** -/
theorem small_time (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (hM : ∫⁻ x, areaClock γ CA x (Iic 1) ∂pairLaw γ ρ < ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ 1 → ∫⁻ x, areaClock γ CA x (Ioc 0 δ) ∂pairLaw γ ρ ≤ C * δ := by
  obtain ⟨C, hC⟩ := small_scale hγ hρ hCA
  have h1 : ∫⁻ x, areaClock γ CA x (Ioc 0 1) ∂pairLaw γ ρ < ⊤ := (lintegral_mono fun x => measure_mono fun t ht => ht.2).trans_lt hM
  refine ⟨ex C * ∫⁻ x, areaClock γ CA x (Ioc 0 1) ∂pairLaw γ ρ, ENNReal.mul_lt_top (ex_ne_top _).lt_top h1, fun δ h0 hδ => ?_⟩
  have h2 : NNReal.sqrt δ⁻¹ ^ 2 = δ⁻¹ := NNReal.sq_sqrt _
  have h3 : 1 ≤ NNReal.sqrt δ⁻¹ := by
    rw [← NNReal.sqrt_one]; exact NNReal.sqrt_le_sqrt.2 ((one_le_inv₀ h0).2 hδ)
  have h4 := hC _ h3
  have h5 : ENNReal.ofReal ((NNReal.sqrt δ⁻¹ : ℝ) ^ 2)⁻¹ = δ := by
    rw [← NNReal.coe_pow, h2, ← NNReal.coe_inv, inv_inv, ENNReal.ofReal_coe_nnreal]
  rw [h2, inv_inv, h5] at h4
  refine h4.trans (le_of_eq ?_)
  ring

end MoT.N30
