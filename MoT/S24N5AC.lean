import MoT.S24N5AB
import MoT.S02C10BA
import MoT.Pf.S02_C8a

/-!
# 24.N5a, part C: the exit density against the test functions, second half

`sector_polar`: integrals over the sector in polar coordinates, with integrability. `exit_test`: the integral of `J_ξ` against `testFn`.
`exit_gauss`: for almost every point of the side `J_ξ` is integrable against all Gaussians (from the exit law, 2.C8a).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.Pf.S02_C2i MoT.Pf.S02_C2ii MoT.Pf.S02_C2iii

variable {θ : ℝ}

theorem sector_polar (hθ : θ ∈ Ioo 0 π) {F : ℂ → ℝ} (hF : Measurable F) {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (Ioi 0 ×ˢ Ioo 0 θ)) (r : ℝ)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ ≠ r → ∀ φ ∈ Ioo 0 θ, ρ * F ((ρ : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)) = G (ρ, φ)) :
    IntegrableOn F (Lev.sector θ) ∧ ∫ y in Lev.sector θ, F y = ∫ ρ in Ioi (0 : ℝ), ∫ φ in Ioo 0 θ, G (ρ, φ) := by
  have hSm := (isOpen_sector hθ).measurableSet
  have hT : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo 0 θ) := measurableSet_Ioi.prod measurableSet_Ioo
  have hne : ∀ᵐ q : ℝ × ℝ, q.1 ≠ r := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.2 (measure_singleton r))
  have key : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict polarCoord.target, q.1 • (Lev.sector θ).indicator F (Complex.polarCoord.symm q)
      = (Ioi (0 : ℝ) ×ˢ Ioo 0 θ).indicator G q := by
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet, ae_restrict_of_ae hne] with q hq hr'
    rw [polarCoord_target] at hq
    obtain ⟨hr, hφ⟩ := hq
    have hsymm : Complex.polarCoord.symm q = (q.1 : ℂ) * (Complex.cos q.2 + Complex.sin q.2 * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
    have harg : (Complex.polarCoord.symm q).arg = q.2 := by
      rw [hsymm]
      exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
    have hiff : Complex.polarCoord.symm q ∈ Lev.sector θ ↔ q ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 θ := by
      show 0 < _ ∧ _ < θ ↔ _
      rw [harg]
      exact ⟨fun h' => ⟨hr, h'⟩, fun h' => h'.2⟩
    by_cases hm : q ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 θ
    · rw [indicator_of_mem (hiff.2 hm), indicator_of_mem hm, smul_eq_mul, hsymm]
      exact h q.1 hm.1 hr' q.2 hm.2
    · rw [indicator_of_notMem (mt hiff.1 hm), indicator_of_notMem hm, smul_zero]
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo 0 θ ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono subset_rfl (Ioo_subset_Ioo (by linarith [Real.pi_pos]) hθ.2.le)
  constructor
  · rw [← integrable_indicator_iff hSm]
    refine ⟨(hF.indicator hSm).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← Complex.lintegral_comp_polarCoord_symm]
    have e : ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • ‖(Lev.sector θ).indicator F (Complex.polarCoord.symm q)‖ₑ =
        ∫⁻ q in polarCoord.target, ‖(Ioi (0 : ℝ) ×ˢ Ioo 0 θ).indicator G q‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [key, ae_restrict_mem polarCoord.open_target.measurableSet] with q hq hq'
      rw [polarCoord_target] at hq'
      have h0 : (0 : ℝ) < q.1 := hq'.1
      rw [← hq, enorm_smul, Real.enorm_of_nonneg h0.le, smul_eq_mul]
    rw [e]
    exact (setLIntegral_le_lintegral _ _).trans_lt ((integrable_indicator_iff hT).2 hG).2
  · rw [← integral_indicator hSm, ← Complex.integral_comp_polarCoord_symm, integral_congr_ae key, setIntegral_indicator hT,
      inter_eq_right.2 hsub, Measure.volume_eq_prod]
    exact setIntegral_prod _ (by rwa [IntegrableOn, Measure.volume_eq_prod] at hG)

lemma continuous_pk {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) : Continuous (pk q) := by
  unfold pk
  exact Continuous.div (by fun_prop) (by fun_prop) fun ψ => (pk_den hq hq1 ψ).ne'

lemma testFn_zero {ν d ρ φ : ℝ} (hρ : 0 < ρ) (hφ : φ ∈ Ioo 0 π) :
    testFn ν d 0 ((ρ : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)) = ρ ^ ν * Real.sin (ν * φ) * Real.exp (-d * ρ ^ 2 / 2) := by
  have hya := Complex.arg_mul_cos_add_sin_mul_I hρ (θ := φ) ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le⟩
  have hyn : ‖(ρ : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)‖ = ρ := by
    rw [← Complex.exp_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hρ.le]
  rw [testFn, hya, hyn]
  simp

/-- **The exit density against the test functions.** -/
theorem exit_test (hθ : θ ∈ Ioo 0 π) {ξ : ℂ} (hξ : ξ ≠ 0) (ha : ξ.arg = θ) {j : ℕ} (hj : 1 ≤ j) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun y => exitDens (π / θ) ξ y * testFn (j * (π / θ)) d 0 y) (Lev.sector θ) ∧
    ∫ y in Lev.sector θ, exitDens (π / θ) ξ y * testFn (j * (π / θ)) d 0 y =
      1 / 2 * ((-1) ^ (j + 1) * ∫ s in Ioi (0 : ℝ), Dt (j * (π / θ)) d ‖ξ‖ s) := by
  have hp1 := one_le_expo hθ
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set p := π / θ with hpd
  set r := ‖ξ‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hξ
  have hp0 : 0 < p := by linarith
  set ν := j * p with hν
  have hν1 : 1 ≤ ν := by nlinarith
  have hpφ : ∀ φ ∈ Ioo 0 θ, 0 < Real.sin (p * φ) := fun φ hφ => by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hp0 hφ.1) ?_
    calc p * φ < p * θ := mul_lt_mul_of_pos_left hφ.2 hp0
      _ = π := by rw [hpd]; field_simp [hθ.1.ne']
  set E : ℝ → ℝ := fun ρ => p / (π * r) * (ρ ^ (ν + 1) * Real.exp (-d * ρ ^ 2 / 2)) with hE
  have hE0 : ∀ ρ, 0 < ρ → 0 ≤ E ρ := fun ρ hρ => by have := Real.pi_pos; simp only [hE]; positivity
  set G : ℝ × ℝ → ℝ := fun q => E q.1 * (pk (rat q.1 r ^ p) (p * q.2) * Real.sin (ν * q.2)) with hG
  have hq : ∀ ρ, 0 < ρ → ρ ≠ r → 0 ≤ rat ρ r ^ p ∧ rat ρ r ^ p < 1 := fun ρ hρ hne => by
    obtain ⟨h1, h2⟩ := rat_mem hρ hr0 hne
    exact ⟨Real.rpow_nonneg h1.le _, Real.rpow_lt_one h1.le h2 hp0⟩
  have hGm : Measurable G := by
    simp only [hG, hE, pk, rat]
    fun_prop
  have hne : ∀ᵐ ρ ∂(volume : Measure ℝ).restrict (Ioi 0), ρ ≠ r := ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton r))
  have hEi : IntegrableOn E (Ioi 0) := (int_gauss (by linarith) hd).const_mul _
  have hci : ∀ q : ℝ, 0 ≤ q → q < 1 → ∀ m : ℝ, IntegrableOn (fun φ => pk q (p * φ) * Real.sin (m * φ)) (Ioo 0 θ) := fun q h0 h1 m => by
    have : Continuous fun φ => pk q (p * φ) * Real.sin (m * φ) := ((continuous_pk h0 h1).comp (by fun_prop)).mul (by fun_prop)
    exact this.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hbd : ∀ ρ, 0 < ρ → ρ ≠ r → ∫ φ in Ioo 0 θ, ‖G (ρ, φ)‖ ≤ E ρ * (j * (θ / 2)) := fun ρ hρ hne => by
    obtain ⟨h0, h1⟩ := hq ρ hρ hne
    have hang := angular hθ.1 h0 h1 (j := 1) le_rfl
    simp only [Nat.cast_one, one_mul, pow_one, ← hpd] at hang
    have hle : ∀ φ ∈ Ioo 0 θ, ‖G (ρ, φ)‖ ≤ E ρ * (j * (pk (rat ρ r ^ p) (p * φ) * Real.sin (p * φ))) := fun φ hφ => by
      have hs := hpφ φ hφ
      have hpk : 0 ≤ pk (rat ρ r ^ p) (p * φ) := div_nonneg (mul_nonneg h0 hs.le) (pk_den h0 h1 _).le
      have h2 := Pf.S02_C3.abs_sin_nat_mul_le j (p * φ)
      rw [abs_of_pos hs, ← mul_assoc, ← hν] at h2
      simp only [hG, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hE0 ρ hρ), abs_of_nonneg hpk]
      refine mul_le_mul_of_nonneg_left ?_ (hE0 ρ hρ)
      calc _ ≤ pk (rat ρ r ^ p) (p * φ) * (j * Real.sin (p * φ)) := mul_le_mul_of_nonneg_left h2 hpk
        _ = _ := by ring
    have i1 : IntegrableOn (fun φ => E ρ * (j * (pk (rat ρ r ^ p) (p * φ) * Real.sin (p * φ)))) (Ioo 0 θ) := ((hci _ h0 h1 p).const_mul _).const_mul _
    refine (setIntegral_mono_on (((hci _ h0 h1 ν).const_mul (E ρ)).norm) i1 measurableSet_Ioo hle).trans ?_
    rw [integral_const_mul, integral_const_mul, hang]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hE0 ρ hρ)
    have := hθ.1
    norm_num
    nlinarith
  have hGi : IntegrableOn G (Ioi 0 ×ˢ Ioo 0 θ) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, integrable_prod_iff hGm.aestronglyMeasurable]
    constructor
    · filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with ρ h1 h2
      obtain ⟨h3, h4⟩ := hq ρ h2 h1
      exact (hci _ h3 h4 ν).const_mul (E ρ)
    · refine Integrable.mono' (hEi.mul_const (j * (θ / 2))) hGm.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with ρ h1 h2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hbd ρ h2 h1
  have hFm : Measurable fun y => exitDens p ξ y * testFn ν d 0 y :=
    ((S02C10B.measurable_exitDens₂ p).comp (measurable_const.prodMk measurable_id)).mul (measurable_testFn _ _ _)
  obtain ⟨h1, h2⟩ := sector_polar hθ hFm hGi r fun ρ hρ hne φ hφ => by
    rw [exit_polar hθ hξ ha hρ hne hφ, testFn_zero hρ ⟨hφ.1, hφ.2.trans hθ.2⟩]
    simp only [hG, hE, ← hr, ← hpd]
    rw [Real.rpow_add_one hρ.ne']; ring
  refine ⟨h1, h2.trans ?_⟩
  have e : ∀ᵐ ρ ∂(volume : Measure ℝ).restrict (Ioi 0), ∫ φ in Ioo 0 θ, G (ρ, φ) =
      p / (π * r) * ((-1) ^ (j + 1) * (θ / 2)) * (ρ ^ (ν + 1) * Real.exp (-d * ρ ^ 2 / 2) * (rat ρ r ^ p) ^ j) := by
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with ρ h1 h2
    obtain ⟨h3, h4⟩ := hq ρ h2 h1
    have := angular hθ.1 h3 h4 hj
    simp only [hG]
    rw [integral_const_mul]
    simp only [← hpd, ← hν] at this
    rw [this]; ring
  rw [integral_congr_ae e, integral_const_mul, radial hd (p := p) hν1 hr0]
  have hpt : p * θ = π := by rw [hpd]; field_simp [hθ.1.ne']
  have := Real.pi_pos.ne'
  have := hr0.ne'
  have e3 : p / (π * r) * ((-1) ^ (j + 1) * (θ / 2)) * (r * ∫ s in Ioi (0 : ℝ), Dt ν d r s) =
      (p * θ) / π * (r / r) * (1 / 2 * ((-1) ^ (j + 1) * ∫ s in Ioi (0 : ℝ), Dt ν d r s)) := by
    field_simp
  rw [e3, hpt, div_self Real.pi_pos.ne', div_self hr0.ne', one_mul, one_mul]

lemma measurable_exit_side (p : ℝ) (c y : ℂ) : Measurable fun r : ℝ => ENNReal.ofReal (exitDens p ((r : ℂ) * c) y) :=
  ((S02C10B.measurable_exitDens₂ p).comp ((Complex.measurable_ofReal.mul_const c).prodMk measurable_const)).ennreal_ofReal

/-- For almost every point of the side the exit density is integrable against all Gaussians. -/
theorem exit_gauss (hθ : θ ∈ Ioo 0 π) : ∀ᵐ r : ℝ ∂(volume : Measure ℝ).restrict (Ioi 0), ∀ n : ℕ,
    ∫⁻ y : ℂ in Lev.sector θ, ENNReal.ofReal (exitDens (π / θ) ((r : ℂ) * Complex.exp (θ * Complex.I)) y) *
      ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖y‖ ^ 2)) < ⊤ := by
  refine ae_all_iff.2 fun n => ?_
  have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have m1 : Measurable fun q : ℝ × ℂ => ENNReal.ofReal (exitDens (π / θ) (q.1 * Complex.exp (θ * Complex.I)) q.2) :=
    ((S02C10B.measurable_exitDens₂ _).comp (((Complex.measurable_ofReal.comp measurable_fst).mul_const _).prodMk measurable_snd)).ennreal_ofReal
  have m2 : Measurable fun q : ℝ × ℂ => ENNReal.ofReal (exitDens (π / θ) (q.1 * Complex.exp (θ * Complex.I)) q.2) *
      ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖q.2‖ ^ 2)) := m1.mul (by fun_prop)
  have hle : ∀ y ∈ Lev.sector θ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) y) ≤ 1 := by
    intro y hy
    obtain ⟨Ω, mΩ, P, 𝓕, B, hB, h0⟩ := InteractingSLE.exists_isPlanarBrownian y
    have := hB.isProbabilityMeasure
    have h := congrArg (fun μ : Measure ℂ => μ univ) (Pf.S02_C8a.map_exitPoint_sector hθ hB h0 hy)
    have hle1 : (P.map fun ω => InteractingSLE.exitPoint (Lev.sector θ) (B · ω)) univ ≤ 1 := by
      have : IsZeroOrProbabilityMeasure (P.map fun ω => InteractingSLE.exitPoint (Lev.sector θ) (B · ω)) := inferInstance
      exact prob_le_one
    simp only [Measure.add_apply] at h
    rw [Measure.map_apply (f := fun r : ℝ => (r : ℂ) * Complex.exp (θ * Complex.I)) (by fun_prop) .univ, preimage_univ,
      withDensity_apply _ .univ, Measure.restrict_univ] at h
    exact (le_add_self.trans h.symm.le).trans hle1
  refine ae_lt_top m2.lintegral_prod_right' (ne_top_of_le_ne_top (b := ∫⁻ y : ℂ, ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖y‖ ^ 2))) ?_ ?_)
  · exact (ofReal_integral_eq_lintegral_ofReal (integrable_gauss_complex hn) (Eventually.of_forall fun _ => (Real.exp_pos _).le)) ▸ ENNReal.ofReal_ne_top
  · rw [lintegral_lintegral_swap (f := fun (r : ℝ) (y : ℂ) => ENNReal.ofReal (exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) y) *
      ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖y‖ ^ 2))) m2.aemeasurable]
    refine (setLIntegral_mono' (isOpen_sector hθ).measurableSet (g := fun y => ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖y‖ ^ 2)))
      fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
    have m3 : Measurable fun r : ℝ => ENNReal.ofReal (exitDens (π / θ) ((r : ℂ) * Complex.exp (θ * Complex.I)) y) :=
      measurable_exit_side _ _ _
    rw [lintegral_mul_const _ m3]
    exact mul_le_of_le_one_left zero_le (hle y hy)

end MoT.S24N5A
