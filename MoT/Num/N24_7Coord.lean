import MoT.Num.N24_7Def

/-!
# 24.7: the test coordinate near a point of the bank

`ψ z = X + T ω z`, where `ω` maps the closed half-plane near `x` to `{κ |w|² ≤ 2 im w}`; `κ = 0` for the half-plane and `κ = 1` for a round disk.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint

namespace MoT.Num.N24_7

/-- Positive inside, zero on the bank. -/
def F (κ : ℝ) (w : ℂ) : ℝ := 2 * w.im - κ * (w.re ^ 2 + w.im ^ 2)

/-- The local form of a test coordinate at `x`; `φ` is the inverse of `ω` near `0`. -/
structure Coord (ψ : ℂ → ℂ) (x : ℝ) (X T : ℂ) (κ : ℝ) (ω φ : ℂ → ℂ) (r₀ : ℝ) : Prop where
  T0 : T ≠ 0
  κ0 : 0 ≤ κ
  κ1 : κ ≤ 1
  r0 : 0 < r₀
  eq : ∀ z : ℂ, 0 ≤ z.im → ψ z = X + T * ω z
  cω : ContinuousOn ω {z | 0 ≤ z.im}
  ωx : ω x = 0
  bd : ∀ r : ℝ, F κ (ω r) = 0
  inj : ∀ r r' : ℝ, ω r = ω r' → r = r'
  cφ : ContinuousOn φ (Metric.ball 0 r₀)
  φ0 : φ 0 = x
  ωφ : ∀ w ∈ Metric.ball (0 : ℂ) r₀, ω (φ w) = w
  pos : ∀ w ∈ Metric.ball (0 : ℂ) r₀, 0 < F κ w → 0 < (φ w).im
  zero : ∀ w ∈ Metric.ball (0 : ℂ) r₀, F κ w = 0 → (φ w).im = 0
  fwd : ∀ w ∈ Metric.ball (0 : ℂ) r₀, F κ w = 0 → 0 < w.re → x < (φ w).re
  bwd : ∀ w ∈ Metric.ball (0 : ℂ) r₀, F κ w = 0 → w.re < 0 → (φ w).re < x

theorem coord_id (x : ℝ) : Coord id x x 1 0 (fun z => z - x) (fun w => w + x) 1 where
  T0 := one_ne_zero
  κ0 := le_rfl
  κ1 := zero_le_one
  r0 := one_pos
  eq z _ := by simp
  cω := by fun_prop
  ωx := sub_self _
  bd r := by simp [F]
  inj r r' h := by simpa using h
  cφ := by fun_prop
  φ0 := zero_add _
  ωφ w _ := by simp
  pos w _ h := by simpa [F] using h
  zero w _ h := by simpa [F] using h
  fwd w _ _ h := by simpa using h
  bwd w _ _ h := by simpa using h

section Disk
variable (x : ℝ)

theorem ne_im {z : ℂ} (h : 0 ≤ z.im) : z + Complex.I ≠ 0 := fun k => by
  have := congrArg Complex.im k; simp at this; linarith

theorem xi : (x : ℂ) + Complex.I ≠ 0 := ne_im (by simp)

theorem xi' : (x : ℂ) - Complex.I ≠ 0 := fun k => by
  have := congrArg Complex.im k; simp at this

theorem mul_xi : ((x : ℂ) + Complex.I) * ((x : ℂ) - Complex.I) = x ^ 2 + 1 := by
  ring_nf; rw [Complex.I_sq]; ring

theorem den {w : ℂ} (h : ‖w‖ < 1 / (|x| + 2)) : 2 - w * ((x : ℂ) - Complex.I) ≠ 0 := fun k => by
  have h1 : ‖w * ((x : ℂ) - Complex.I)‖ = 2 := by rw [← sub_eq_zero.1 k]; simp
  have h2 : ‖(x : ℂ) - Complex.I‖ ≤ |x| + 1 := (norm_sub_le _ _).trans (by simp)
  have h3 : 0 < |x| + 2 := by positivity
  rw [lt_div_iff₀ h3] at h
  rw [norm_mul] at h1
  nlinarith [norm_nonneg w, abs_nonneg x]

/-- The inverse coordinate for the disk. -/
def phi (w : ℂ) : ℂ := x + (x ^ 2 + 1) * w / (2 - w * ((x : ℂ) - Complex.I))

theorem phi_im {w : ℂ} : (phi x w).im = (x ^ 2 + 1) * F 1 w / Complex.normSq (2 - w * ((x : ℂ) - Complex.I)) := by
  have e : ((x : ℂ) ^ 2 + 1) = ((x ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [phi, e, Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_im, F]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem phi_re {w : ℂ} : (phi x w).re = x + (x ^ 2 + 1) * (2 * w.re - x * (w.re ^ 2 + w.im ^ 2)) / Complex.normSq (2 - w * ((x : ℂ) - Complex.I)) := by
  have e : ((x : ℂ) ^ 2 + 1) = ((x ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [phi, e, Complex.add_re, Complex.ofReal_re, Complex.div_re]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- On the bank near `0` the quadratic term is small. -/
theorem small {w : ℂ} (h : ‖w‖ < 1 / (|x| + 2)) (h0 : F 1 w = 0) (hr : w.re ≠ 0) : |x * (w.re ^ 2 + w.im ^ 2)| < 2 * |w.re| := by
  have h3 : 0 < |x| + 2 := by positivity
  rw [lt_div_iff₀ h3] at h
  have a1 := Complex.abs_re_le_norm w
  have a2 := Complex.abs_im_le_norm w
  have hp := abs_pos.2 hr
  have h4 : |w.im| ≤ 1 := by nlinarith [abs_nonneg x, norm_nonneg w]
  have h5 : w.re ^ 2 + w.im ^ 2 = 2 * w.im := by unfold F at h0; linarith
  have h6 : w.im ≤ |w.re| ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg w.re, sq_nonneg w.im, (abs_le.1 h4).2]
  have h7 : |x| * |w.re| < 1 := by nlinarith [abs_nonneg x, norm_nonneg w]
  rw [abs_mul, h5, abs_of_nonneg (show 0 ≤ 2 * w.im by rw [← h5]; positivity)]
  have : |x| * (2 * w.im) ≤ |x| * (2 * |w.re| ^ 2) := by gcongr
  nlinarith [mul_lt_mul_of_pos_right h7 hp, sq_abs w.re]

theorem coord_disk {c : ℂ} (hc : ‖c‖ = 1) :
    Coord (fun z => c * ((z - Complex.I) / (z + Complex.I))) x (c * ((x - Complex.I) / (x + Complex.I))) (Complex.I * (c * ((x - Complex.I) / (x + Complex.I)))) 1
      (fun z => 2 * (z - x) / ((z + Complex.I) * (x - Complex.I))) (phi x) (1 / (|x| + 2)) := by
  have c0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; exact zero_ne_one hc
  have nb : ∀ w ∈ Metric.ball (0 : ℂ) (1 / (|x| + 2)), ‖w‖ < 1 / (|x| + 2) := fun w hw => by simpa using hw
  have ns : ∀ w ∈ Metric.ball (0 : ℂ) (1 / (|x| + 2)), 0 < (x ^ 2 + 1) / Complex.normSq (2 - w * ((x : ℂ) - Complex.I)) := fun w hw =>
    div_pos (by positivity) (Complex.normSq_pos.2 (den x (nb w hw)))
  refine ⟨mul_ne_zero Complex.I_ne_zero (mul_ne_zero c0 (div_ne_zero (xi' x) (xi x))), zero_le_one, le_rfl, by positivity, fun z hz => ?_, ?_, by simp,
    fun r => ?_, fun r r' h => ?_, ?_, by simp [phi], fun w hw => ?_, fun w hw h => ?_, fun w hw h => ?_, fun w hw h h' => ?_, fun w hw h h' => ?_⟩
  · have h1 := ne_im hz
    have h2 := xi x
    have h3 := xi' x
    field_simp
    ring_nf
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => mul_ne_zero (ne_im hz) (xi' x)
  · have hr : ((r : ℂ) + Complex.I) * (x - Complex.I) = ⟨r * x + 1, x - r⟩ := by
      apply Complex.ext <;> simp; ring
    have hn : (0 : ℝ) < (r * x + 1) ^ 2 + (x - r) ^ 2 := by
      rcases eq_or_ne x r with rfl | h
      · nlinarith [mul_self_nonneg x]
      · have := sub_ne_zero.2 h; positivity
    show F 1 (2 * ((r : ℂ) - x) / (((r : ℂ) + Complex.I) * (x - Complex.I))) = 0
    have e : 2 * ((r : ℂ) - x) = ((2 * (r - x) : ℝ) : ℂ) := by push_cast; ring
    rw [hr, e, F, Complex.div_re, Complex.div_im, Complex.normSq_mk]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    have hn' : (r * x + 1) * (r * x + 1) + (x - r) * (x - r) ≠ 0 := by nlinarith
    field_simp
    ring
  · have h1 : (r : ℂ) + Complex.I ≠ 0 := xi r
    have h2 : (r' : ℂ) + Complex.I ≠ 0 := xi r'
    have h3 := xi' x
    rw [div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h2 h3)] at h
    have h4 : 2 * ((x : ℂ) - Complex.I) * (x + Complex.I) * ((r : ℂ) - r') = 0 := by linear_combination h
    have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero h3) (xi x))
    exact Complex.ofReal_injective (sub_eq_zero.1 h5)
  · exact continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => den x (nb w hw))
  · have hd := den x (nb w hw)
    have h1 : phi x w + Complex.I = 2 * (x + Complex.I) / (2 - w * ((x : ℂ) - Complex.I)) := by
      rw [phi]; field_simp; linear_combination (-w) * mul_xi x
    have h2 : phi x w - x = (x ^ 2 + 1) * w / (2 - w * ((x : ℂ) - Complex.I)) := by rw [phi]; ring
    have h3 := xi x
    have h4 := xi' x
    rw [h1, h2, ← mul_xi x]
    have hd' : 2 - ((x : ℂ) - Complex.I) * w ≠ 0 := by rwa [mul_comm]
    field_simp
  · rw [phi_im, mul_div_right_comm]; exact mul_pos (ns w hw) h
  · rw [phi_im, h]; simp
  · rw [phi_re, mul_div_right_comm]
    have := small x (nb w hw) h h'.ne'
    rw [abs_of_pos h'] at this
    linarith [mul_pos (ns w hw) (by linarith [(abs_lt.1 this).2] : 0 < 2 * w.re - x * (w.re ^ 2 + w.im ^ 2))]
  · rw [phi_re, mul_div_right_comm]
    have := small x (nb w hw) h h'.ne
    rw [abs_of_neg h'] at this
    linarith [mul_neg_of_pos_of_neg (ns w hw) (by linarith [(abs_lt.1 this).1] : 2 * w.re - x * (w.re ^ 2 + w.im ^ 2) < 0)]

end Disk

theorem exists_coord {ψ : ℂ → ℂ} (h : TestCoord ψ) (x : ℝ) : ∃ X T κ ω φ r₀, Coord ψ x X T κ ω φ r₀ := by
  rcases h with rfl | ⟨c, hc, rfl⟩
  · exact ⟨_, _, _, _, _, _, coord_id x⟩
  · exact ⟨_, _, _, _, _, _, coord_disk x hc⟩

end MoT.Num.N24_7
