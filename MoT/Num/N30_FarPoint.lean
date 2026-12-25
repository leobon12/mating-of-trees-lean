import MoT.Num.N30_Driver
import IGBlueprint.Lib.ExtBeffaraOnePoint

/-!
# A chord whose driver was small until `T` and a far point

`near_step`: let the driver be at most `A` until `T ≤ 1`, and `|z| ≥ 4(24A+8)`. If the chord comes nearer to `z` than `r ≤ Im z/2` after `T`, then the
continuation at `T` comes nearer than `2r` to the image of `z`, whose height and modulus are at least half of those of `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal

namespace MoT.N30

open MoT.S29N0

variable {a : Stage} {c : Curve}

theorem drv_bd {T : ℝ≥0} {A : ℝ} (hA : ∀ s ≤ T, |a.W s| ≤ A) : ∀ r ∈ Icc (0 : ℝ) T, |drv a r| ≤ A := fun r hr =>
  hA r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)

/-- The trace stays in a ball as long as the driver is small. -/
theorem eta_ball (h : Zip.Drives a c) {T : ℝ≥0} {A : ℝ} (hA : ∀ s ≤ T, |a.W s| ≤ A) : ‖a.η T‖ ≤ 24 * A + 8 * Real.sqrt T := by
  rw [← gBar_zero h T]
  have h0 : (0 : ℝ) ≤ (0 : ℂ).im := by simp
  have : (𝓝[IGBlueprint.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH h0)
  have h1 : Tendsto (fun w => ‖a.unzip T w - w‖) (𝓝[IGBlueprint.H] 0) (𝓝 ‖gBar a T 0 - 0‖) :=
    ((gBar_tendsto h T h0).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  rw [sub_zero] at h1
  exact le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun w hw =>
    norm_fwdMapInv_sub_le (drv_cont h) (drv_zero h) T.coe_nonneg (drv_bd hA) hw)

theorem far_rest (h : Zip.Drives a c) {T : ℝ≥0} {A : ℝ} (hA : ∀ s ≤ T, |a.W s| ≤ A) {z : ℂ} (hz : 0 < z.im)
    (hR : 24 * A + 8 * Real.sqrt T < ‖z‖) : z ∈ rest a T := by
  refine ⟨hz, fun hh => ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 zero_le)
  rcases (T.coe_nonneg).eq_or_lt with h0 | h0
  · have h1 : z ∈ QuantumZipper.fwdHull (drv a) 0 := by rw [h0]; exact hh
    have h2 : z ∈ QuantumZipper.H \ QuantumZipper.fwdHull (drv a) 0 :=
      (fwdMapInv_zero_time (drv_cont h) (drv_zero h) hz) ▸ QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (drv_cont h) (drv_zero h) le_rfl hz
    exact h2.2 h1
  · have h1 := QuantumZipper.CaraR.fwdHull_subset_closedBall (drv_cont h) h0 (drv_bd hA) hh
    rw [mem_closedBall_zero_iff] at h1
    linarith [Real.sqrt_nonneg (T : ℝ)]

/-- **One step.** -/
theorem near_step (h : Zip.Drives a c) {T : ℝ≥0} (hT : T ≤ 1) {A : ℝ} (hA : ∀ s ≤ T, |a.W s| ≤ A) {z : ℂ} (hz : 0 < z.im)
    (hR : 4 * (24 * A + 8) ≤ ‖z‖) :
    (z.im / 2 ≤ (a.centered T z).im ∧ (a.centered T z).im ≤ z.im ∧ ‖z‖ / 2 ≤ ‖a.centered T z‖) ∧
    ∀ r, r ≤ z.im / 2 → ∀ u : ℝ≥0, dist z (a.η (T + u)) < r → dist (a.centered T z) ((tail a T).η u) < 2 * r := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 zero_le)
  have hT1 : (T : ℝ) ≤ 1 := by exact_mod_cast hT
  have hs : Real.sqrt T ≤ 1 := Real.sqrt_le_one.2 hT1
  have hR32 : 32 ≤ ‖z‖ := by linarith
  have hc := drv_cont h
  have mem : ∀ q : ℂ, 0 < q.im → ‖z‖ / 2 ≤ ‖q‖ → q ∈ rest a T := fun q hq hq2 => far_rest h hA hq (by linarith)
  have low : ∀ q : ℂ, 0 < q.im → ‖z‖ / 2 ≤ ‖q‖ → ∀ s ∈ Icc (0 : ℝ) T, ‖q‖ / 2 ≤ ‖QuantumZipper.fwdMap (drv a) s q‖ := fun q hq hq2 s hs' =>
    norm_fwdMap_ge_half hc (drv_zero h) T.coe_nonneg (drv_bd hA) (mem q hq hq2) (by linarith) hs'
  have hzz : ‖z‖ / 2 ≤ ‖z‖ := by linarith
  have hzm := mem z hz hzz
  have sol : ∀ q ∈ rest a T, QuantumZipper.IsForwardSol (drv a) q T (fun s => QuantumZipper.fwdMap (drv a) s q) := fun q hq =>
    Ito.isForwardSol_fwdMap_of_mem hc T.coe_nonneg hq
  have im1 : (a.centered T z).im ≤ z.im := QuantumZipper.RS.im_fwdMap_le_im hc T.coe_nonneg hzm
  have hexp : Real.exp (2 / (‖z‖ / 4) ^ 2 * T) ≤ 2 := by
    have h1 : 2 / (‖z‖ / 4) ^ 2 * T ≤ 1 / 2 := by
      have h2 : (64 : ℝ) ≤ (‖z‖ / 4) ^ 2 := by nlinarith
      have h3 : 2 / (‖z‖ / 4) ^ 2 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
      calc _ ≤ 1 / 2 * 1 := mul_le_mul h3 hT1 T.coe_nonneg (by norm_num)
        _ = _ := by norm_num
    refine (Real.exp_le_exp.2 h1).trans ?_
    have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have lip : ∀ q : ℂ, 0 < q.im → ‖z‖ / 2 ≤ ‖q‖ → ‖a.centered T z - a.centered T q‖ ≤ ‖z - q‖ * 2 := fun q hq hq2 => by
    have := QuantumZipper.RS.norm_sol_sub_le (c := ‖z‖ / 4) (by linarith) T.coe_nonneg (sol z hzm) (sol q (mem q hq hq2))
      (fun t ht => by linarith [low z hz hzz t (Ico_subset_Icc_self ht)]) (fun t ht => by linarith [low q hq hq2 t (Ico_subset_Icc_self ht)])
      T ⟨T.coe_nonneg, le_rfl⟩
    exact this.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
  refine ⟨⟨?_, im1, low z hz hzz T ⟨T.coe_nonneg, le_rfl⟩⟩, fun r hr u hu => ?_⟩
  · -- the clock
    have e : (a.centered T z).im = z.im * Real.exp (-2 * QuantumZipper.FwdClock.fwdClock (drv a) T z) :=
      QuantumZipper.FwdClock.im_fwdMap_eq_clock hc hz ⟨_, sol z hzm⟩ ⟨T.coe_nonneg, le_rfl⟩
    have h1 : ‖QuantumZipper.FwdClock.fwdClock (drv a) T z‖ ≤ 1 / 4 * |(T : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs' => ?_
      rw [uIoc_of_le T.coe_nonneg] at hs'
      have h2 := low z hz hzz s ⟨hs'.1.le, hs'.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      nlinarith
    rw [sub_zero, abs_of_nonneg T.coe_nonneg] at h1
    have h3 := (le_abs_self _).trans h1
    have h4 := Real.add_one_le_exp (-2 * QuantumZipper.FwdClock.fwdClock (drv a) T z)
    rw [e]
    nlinarith
  · have hξ := tail_eta_im h T u
    have : (𝓝[IGBlueprint.H] ((tail a T).η u)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH hξ)
    have h1 := gBar_tendsto h T hξ
    rw [gBar_tail h] at h1
    have hzR : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
    have h2 : ∀ᶠ w in 𝓝[IGBlueprint.H] ((tail a T).η u), dist z (a.unzip T w) < r :=
      (tendsto_const_nhds.dist h1).eventually_lt_const hu
    have h3 : ∀ᶠ w in 𝓝[IGBlueprint.H] ((tail a T).η u), ‖a.centered T z - w‖ ≤ dist z (a.unzip T w) * 2 := by
      filter_upwards [h2, eventually_mem_nhdsWithin] with w hw hwH
      have hq := (conf h T).2.mapsTo hwH
      have h4 := lip (a.unzip T w) hq.1 (by
        have := norm_sub_norm_le z (a.unzip T w)
        rw [← dist_eq_norm] at this; linarith)
      rwa [ctr_unzip h T hwH, ← dist_eq_norm z] at h4
    have h5 := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
      ((tendsto_const_nhds.dist h1).mul_const 2) h3
    rw [dist_eq_norm]
    replace h5 : ‖a.centered T z - (tail a T).η u‖ ≤ dist z (a.η (T + u)) * 2 := h5
    linarith

end MoT.N30
