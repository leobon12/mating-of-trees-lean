import MoT.Num.N30_Tilt

/-!
# The potential of a dilated pin

Move the density of the pin by `z ↦ s z`. `rs_bounds`: for all `s ≥ 1` its variance under the pinned field is at most `2 log s + C`, and its potential is at least `-C`
on the whole plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S03F1
open MoT.S03A12 (potL)

variable {γ : ℝ} {ρ : ℂ → ℝ}

theorem sig_norm (hρ : IsSigma ρ) {w : ℂ} (hw : ρ w ≠ 0) : ‖w‖ ≤ 11 := by
  have h1 := Metric.mem_ball.1 (hρ.supp (subset_tsupport _ hw))
  have h2 : ‖w‖ ≤ dist w (10 * Complex.I) + ‖(10 : ℂ) * Complex.I‖ := by
    rw [dist_eq_norm]; simpa using norm_add_le (w - 10 * Complex.I) (10 * Complex.I)
  have h3 : ‖(10 : ℂ) * Complex.I‖ = 10 := by simp
  linarith

theorem int_rho (hρ : IsSigma ρ) : Integrable ρ := by
  have := (rhoT ρ).continuous.integrable_of_hasCompactSupport (rhoT ρ).hasCompactSupport (μ := volume)
  rwa [rhoT_coe hρ] at this

/-- Comparison of averages. -/
theorem avg_le (hρ : IsSigma ρ) {f : ℂ → ℝ} (hf : Integrable fun w => f w * ρ w) {C : ℝ} (h : ∀ w, ρ w ≠ 0 → f w ≤ C) : ∫ w, f w * ρ w ≤ C := by
  have h1 : ∫ w, f w * ρ w ≤ ∫ w, C * ρ w := integral_mono hf ((int_rho hρ).const_mul C) fun w => by
    by_cases hw : ρ w = 0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_right (h w hw) (hρ.nonneg w)
  rwa [integral_const_mul, hρ.mass, mul_one] at h1

theorem le_avg (hρ : IsSigma ρ) {f : ℂ → ℝ} (hf : Integrable fun w => f w * ρ w) {C : ℝ} (h : ∀ w, ρ w ≠ 0 → C ≤ f w) : C ≤ ∫ w, f w * ρ w := by
  have h1 := avg_le hρ (f := fun w => -f w) (C := -C) (by simpa using hf.neg) fun w hw => neg_le_neg (h w hw)
  simp only [neg_mul, integral_neg] at h1
  linarith

/-- `∫ log|w - z| ρ(w) dw`. -/
def la (ρ : ℂ → ℝ) (z : ℂ) : ℝ := -potL kerC (rhoT ρ) z

theorem la_int (hρ : IsSigma ρ) (z : ℂ) : Integrable fun w => Real.log ‖w - z‖ * ρ w := by
  have := (S03A12.int_kerC (rhoT ρ) z).neg
  refine this.congr (ae_of_all _ fun w => ?_)
  simp only [Pi.neg_apply, kerC, rhoT_apply hρ]; ring

theorem la_eq (hρ : IsSigma ρ) (z : ℂ) : la ρ z = ∫ w, Real.log ‖w - z‖ * ρ w := by
  unfold la potL
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [kerC, rhoT_apply hρ]; ring

theorem log_sub_le (u z : ℂ) : Real.log ‖u - z‖ ≤ Real.log (1 + ‖u‖) + Real.log (1 + ‖z‖) := by
  have h1 : (0 : ℝ) < 1 + ‖u‖ := by positivity
  have h2 : (0 : ℝ) < 1 + ‖z‖ := by positivity
  rw [← Real.log_mul h1.ne' h2.ne']
  rcases eq_or_ne u z with rfl | hne
  · rw [sub_self, norm_zero, Real.log_zero]
    exact Real.log_nonneg (by nlinarith [norm_nonneg u])
  · refine Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hne)) ((norm_sub_le _ _).trans ?_)
    nlinarith [norm_nonneg u, norm_nonneg z, mul_nonneg (norm_nonneg u) (norm_nonneg z)]

theorem la_le (hρ : IsSigma ρ) (z : ℂ) : la ρ z ≤ Real.log (1 + ‖z‖) + Real.log 12 := by
  rw [la_eq hρ]
  refine avg_le hρ (la_int hρ z) fun w hw => (log_sub_le w z).trans ?_
  have := Real.log_le_log (show (0 : ℝ) < 1 + ‖w‖ by positivity) (show 1 + ‖w‖ ≤ 12 by linarith [sig_norm hρ hw])
  linarith

theorem le_la (hρ : IsSigma ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, Real.log (1 + ‖z‖) - C ≤ la ρ z := by
  have hc : Continuous fun z => la ρ z - Real.log (1 + ‖z‖) :=
    (S03A12.continuous_potC (rhoT ρ)).neg.sub ((continuous_const.add continuous_norm).log fun z => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)).ne')
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 22).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C (Real.log 4), le_max_of_le_right (Real.log_nonneg (by norm_num)), fun z => ?_⟩
  rcases le_or_gt ‖z‖ 22 with h | h
  · have h1 := abs_le.1 (hC z (by simpa using h))
    linarith [h1.1, le_max_left C (Real.log 4)]
  · have h1 : Real.log (1 + ‖z‖) - Real.log 4 ≤ la ρ z := by
      rw [la_eq hρ]
      refine le_avg hρ (la_int hρ z) fun w hw => ?_
      rw [← Real.log_div (by positivity) (by norm_num)]
      refine Real.log_le_log (by positivity) ?_
      have h2 := sig_norm hρ hw
      have h3 := norm_sub_norm_le z w
      rw [norm_sub_rev] at h3
      linarith
    linarith [le_max_right C (Real.log 4)]

theorem pq_la (ρ : ℂ → ℝ) (z : ℂ) : -pq ρ z = la ρ z + la ρ (star z) := by unfold pq la; ring

/-! ## The dilated density -/

theorem exists_rs {s : ℝ} (hs : 0 < s) : ∃ r : HTest, (∀ h : HField, comp hWin (mulChart (s : ℂ)) h (rhoT ρ) = h r) ∧
    ∀ a : ℂ → ℝ, ∫ y, a y * r y = ∫ z, a (s * z) * rhoT ρ z := by
  have hc := conf_mul_half hs
  obtain ⟨P, -, h2, h3, -⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) hc.diff hc.inj hc.maps (b := fun _ => 0) continuousOn_const
  exact ⟨P (rhoT ρ), fun h => (h2 h (rhoT ρ)).trans (by simp), fun a => h3 a (rhoT ρ)⟩

/-- **The two bounds.** -/
theorem rs_bounds (hρ : IsSigma ρ) : ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → ∀ r : HTest, (∀ a : ℂ → ℝ, ∫ y, a y * r y = ∫ z, a (s * z) * rhoT ρ z) →
    pair (Ks ρ) r r ≤ 2 * Real.log s + C ∧ ∀ z, -C ≤ pt1 ρ r z := by
  obtain ⟨D, hD0, hD⟩ := le_la hρ
  set c0 := ∫ u, pq ρ u * ρ u with hc0
  refine ⟨4 * D + 4 * Real.log 12 + 4 * Real.log 12 + 2 * |c0|, fun s hs r hr => ?_⟩
  have hs0 : 0 < s := by linarith
  have hls : 0 ≤ Real.log s := Real.log_nonneg hs
  have hl12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hsn : ∀ u : ℂ, ‖(s : ℂ) * u‖ = s * ‖u‖ := fun u => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have hsst : ∀ z : ℂ, star ((s : ℂ) * z) = s * star z := fun z => by simp
  -- the average of `-pq` over the dilated density
  have hqc : Continuous fun v : ℂ => pq ρ (s * v) := (pq_cont ρ).comp (continuous_const.mul continuous_id)
  have hqi : Integrable fun v => pq ρ (s * v) * ρ v := by
    have := (hqc.mul (rhoT ρ).continuous).integrable_of_hasCompactSupport (μ := volume) ((rhoT ρ).hasCompactSupport.mul_left)
    refine this.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.mul_apply, rhoT_apply hρ]
  set M := ∫ v, pq ρ (s * v) * ρ v with hM
  -- the logarithm against the dilated density
  have hlog : ∀ z : ℂ, Integrable (fun v => Real.log ‖(s : ℂ) * v - z‖ * ρ v) ∧ (∫ v, Real.log ‖(s : ℂ) * v - z‖ * ρ v) = Real.log s + la ρ (z / s) := fun z => by
    have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
    have h1 : (fun v => Real.log ‖(s : ℂ) * v - z‖ * ρ v) =ᵐ[volume] fun v => Real.log s * ρ v + Real.log ‖v - z / s‖ * ρ v := by
      have h2 : ∀ᵐ v : ℂ, v ≠ z / s := by rw [ae_iff]; simp
      filter_upwards [h2] with v hv
      have h3 : (s : ℂ) * v - z = s * (v - z / s) := by field_simp
      rw [h3, hsn, Real.log_mul hs0.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hv)), add_mul]
    refine ⟨(((int_rho hρ).const_mul _).add (la_int hρ _)).congr h1.symm, ?_⟩
    rw [integral_congr_ae h1, integral_add ((int_rho hρ).const_mul _) (la_int hρ _), integral_const_mul, hρ.mass, mul_one, la_eq hρ]
  have hpt : ∀ z, pt1 ρ r z = -(Real.log s + la ρ (z / s)) - (Real.log s + la ρ (star z / s)) - M - pq ρ z + c0 := fun z => by
    unfold pt1 potL
    rw [hr fun w => Ks ρ w z]
    have h1 : ∀ v, Ks ρ (s * v) z * rhoT ρ v = -(Real.log ‖(s : ℂ) * v - z‖ * ρ v) - Real.log ‖(s : ℂ) * v - star z‖ * ρ v - pq ρ (s * v) * ρ v
        + (-pq ρ z + c0) * ρ v := fun v => by
      rw [Ks_eq hρ, rhoT_apply hρ]
      unfold Anc.edgeKer gs kerH
      ring
    simp only [h1]
    have i1 := (hlog z).1.neg
    have i2 := (hlog (star z)).1
    have i1' : Integrable fun v => -(Real.log ‖(s : ℂ) * v - z‖ * ρ v) := i1
    have i3 : Integrable fun v => -(Real.log ‖(s : ℂ) * v - z‖ * ρ v) - Real.log ‖(s : ℂ) * v - star z‖ * ρ v := i1'.sub i2
    have i4 : Integrable fun v => -(Real.log ‖(s : ℂ) * v - z‖ * ρ v) - Real.log ‖(s : ℂ) * v - star z‖ * ρ v - pq ρ (s * v) * ρ v := i3.sub hqi
    rw [integral_add i4 ((int_rho hρ).const_mul _), integral_sub i3 hqi, integral_sub i1' i2]
    rw [integral_neg, (hlog z).2, (hlog (star z)).2, integral_const_mul, hρ.mass, ← hM]
    ring
  have hc0' := abs_le.1 (le_refl |c0|)
  constructor
  · have h1 : pair (Ks ρ) r r = ∫ u, pt1 ρ r (s * u) * rhoT ρ u := by
      rw [← hr fun u => pt1 ρ r u]
      unfold pair pt1 potL
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only
      rw [Ks_eq hρ, Ks_eq hρ]
      unfold Anc.edgeKer gs
      rw [(Model.half).ker.symm z w]; ring
    have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
    have h2 : ∀ u, pt1 ρ r (s * u) * rhoT ρ u = pq ρ u * ρ u - pq ρ (s * u) * ρ u + (-2 * Real.log s - M + c0) * ρ u := fun u => by
      rw [hpt, rhoT_apply hρ, hsst, mul_div_cancel_left₀ _ hne, mul_div_cancel_left₀ _ hne]
      have := pq_la ρ u
      linear_combination (ρ u) * this
    have i0 : Integrable fun u => pq ρ u * ρ u := by
      have := ((pq_cont ρ).mul (rhoT ρ).continuous).integrable_of_hasCompactSupport (μ := volume) ((rhoT ρ).hasCompactSupport.mul_left)
      refine this.congr (ae_of_all _ fun v => ?_)
      simp only [Pi.mul_apply, rhoT_apply hρ]
    have h3 : -M ≤ 2 * Real.log s + 4 * Real.log 12 := by
      have h4 := avg_le hρ (f := fun v => -pq ρ (s * v)) (C := 2 * Real.log s + 4 * Real.log 12) (by simpa using hqi.neg) fun v hv => by
        have a1 := la_le hρ (s * v)
        have a2 := la_le hρ (star ((s : ℂ) * v))
        rw [norm_star] at a2
        have a3 : Real.log (1 + ‖(s : ℂ) * v‖) ≤ Real.log s + Real.log 12 := by
          rw [← Real.log_mul hs0.ne' (by norm_num)]
          refine Real.log_le_log (by positivity) ?_
          rw [hsn]; nlinarith [sig_norm hρ hv, norm_nonneg v]
        show -pq ρ (s * v) ≤ _
        rw [pq_la]; linarith
      simp only [neg_mul, integral_neg] at h4
      exact h4
    rw [h1]
    simp only [h2]
    have i5 : Integrable fun u => pq ρ u * ρ u - pq ρ (s * u) * ρ u := i0.sub hqi
    rw [integral_add i5 ((int_rho hρ).const_mul _), integral_sub i0 hqi, integral_const_mul, hρ.mass, ← hM, ← hc0]
    linarith [hc0'.2]
  · intro z
    have h1 : -(Real.log s + la ρ (z / s)) - (Real.log s + la ρ (star z / s)) - M ≥ -2 * Real.log (1 + ‖z‖) - 2 * D := by
      rw [← (hlog z).2, ← (hlog (star z)).2, hM]
      have i1 := (hlog z).1
      have i2 := (hlog (star z)).1
      have h2 := avg_le hρ (f := fun v => Real.log ‖(s : ℂ) * v - z‖ + Real.log ‖(s : ℂ) * v - star z‖ + pq ρ (s * v)) (C := 2 * Real.log (1 + ‖z‖) + 2 * D)
        (by
          refine ((i1.add i2).add hqi).congr (ae_of_all _ fun v => ?_)
          simp only [Pi.add_apply]; ring) fun v _ => by
          have a1 := log_sub_le ((s : ℂ) * v) z
          have a2 := log_sub_le ((s : ℂ) * v) (star z)
          have a3 := hD ((s : ℂ) * v)
          have a4 := hD (star ((s : ℂ) * v))
          rw [norm_star] at a2 a4
          have a5 := pq_la ρ ((s : ℂ) * v)
          linarith
      have h3 : ∫ v, (Real.log ‖(s : ℂ) * v - z‖ + Real.log ‖(s : ℂ) * v - star z‖ + pq ρ (s * v)) * ρ v =
          (∫ v, Real.log ‖(s : ℂ) * v - z‖ * ρ v) + (∫ v, Real.log ‖(s : ℂ) * v - star z‖ * ρ v) + ∫ v, pq ρ (s * v) * ρ v := by
        have i12 : Integrable fun v => Real.log ‖(s : ℂ) * v - z‖ * ρ v + Real.log ‖(s : ℂ) * v - star z‖ * ρ v := i1.add i2
        rw [← integral_add i1 i2, ← integral_add i12 hqi]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [Pi.add_apply]; ring
      rw [h3] at h2
      linarith
    rw [hpt]
    have b1 := hD z
    have b2 := hD (star z)
    rw [norm_star] at b2
    have b3 := pq_la ρ z
    linarith [hc0'.1, abs_nonneg c0]

end MoT.N30
