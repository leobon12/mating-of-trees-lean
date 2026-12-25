import MoT.Num.N23_FarB1

/-! # The constants, and the sign of the drift

`farF_contDiffOn` and `gen_farF_nonpos` are what the passage to the process needs; `one_le_farH` and `farH_le` are what the
stopping argument needs. Smoothness of `log |z - w|`, `log |z - w̄|` on `fzO2`: `FrozenMart.contDiffAt_greenH2`,
`FrozenMart.ne_zero_sub_conj`. -/

set_option autoImplicit false
noncomputable section

open scoped ComplexConjugate

namespace MoT.N23

open Filter Topology QuantumZipper QuantumZipper.FrozenMart FarGen

/-- The range of `η` gives `1 ≤ p`. -/
theorem one_le_farP {κ η : ℝ} (h : FarRange κ η) : 1 ≤ farP κ η := by
  obtain ⟨hκ, hκ4, hη, hηl, hη2⟩ := h
  have h1 : farP κ η = (8 - κ - 4 * η) / κ := by unfold farP; field_simp
  rw [h1, le_div_iff₀ hκ]
  linarith

namespace FarGen

theorem farC1_pos {κ η : ℝ} (h : FarRange κ η) : 0 < farC1 κ := div_pos (by norm_num) (by linarith [h.2.1])

theorem farC2_pos {κ η : ℝ} (h : FarRange κ η) : 0 < farC2 κ η :=
  div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) h.2.2.1

/-- The left side of `phi_drift_le`. -/
def phiDrift (κ η S : ℝ) : ℝ :=
  4 * (1 - κ / 8 - η) + farC1 κ * (κ / 2 * (8 / κ - 1 - 1) * (-(1 / S) + 2 * S) - 4 * η * S) +
    farC2 κ η * (κ / 2 * (8 / κ - 1 - farP κ η) *
      (-farP κ η * S ^ (farP κ η - 2) + (farP κ η + 1) * S ^ farP κ η) - 4 * η * S ^ farP κ η)

end FarGen

/-- **The one-point inequality** on `(0,1]`: the sum over `r = 0, 1, p` of the coefficients of `φ` times the bracket of
`gen_sine_rpow` is at most `-1/S`. -/
theorem phi_drift_le {κ η S : ℝ} (h : FarRange κ η) (h0 : 0 < S) (h1 : S ≤ 1) :
    4 * (1 - κ / 8 - η) + farC1 κ * (κ / 2 * (8 / κ - 1 - 1) * (-(1 / S) + 2 * S) - 4 * η * S) +
        farC2 κ η * (κ / 2 * (8 / κ - 1 - farP κ η) *
          (-farP κ η * S ^ (farP κ η - 2) + (farP κ η + 1) * S ^ farP κ η) - 4 * η * S ^ farP κ η) ≤ -(1 / S) := by
  obtain ⟨hκ, hκ4, hη, hηl, hη2⟩ := id h
  have hp := one_le_farP h
  have hC1 := farC1_pos h
  have hC2 := farC2_pos h
  have hk1 : κ / 2 * (8 / κ - 1 - 1) = 4 - κ := by field_simp; ring
  have hk2 : κ / 2 * (8 / κ - 1 - farP κ η) = 2 * η := by unfold farP; field_simp; ring
  have h4 : 4 - κ ≠ 0 := by linarith
  have e1 : farC1 κ * (4 - κ) = 6 := by unfold farC1; field_simp
  have e2 : farC2 κ η * η = 6 * 2 ^ farP κ η := by unfold farC2; field_simp
  have hQ : S ^ farP κ η ≤ S ^ (farP κ η - 2) := Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)
  have hD : (2 : ℝ) ^ farP κ η * S ^ farP κ η = (2 * S) ^ farP κ η := (Real.mul_rpow (by norm_num) h0.le).symm
  rw [hk1, hk2]
  have t1 : farC1 κ * ((4 - κ) * (-(1 / S) + 2 * S) - 4 * η * S) ≤ 6 * (-(1 / S) + 2 * S) := by
    have : 0 ≤ farC1 κ * (4 * η * S) := by positivity
    calc _ = farC1 κ * (4 - κ) * (-(1 / S) + 2 * S) - farC1 κ * (4 * η * S) := by ring
      _ ≤ _ := by rw [e1]; linarith
  have t2 : farC2 κ η * (2 * η * (-farP κ η * S ^ (farP κ η - 2) + (farP κ η + 1) * S ^ farP κ η) -
      4 * η * S ^ farP κ η) ≤ -12 * (2 * S) ^ farP κ η := by
    have h5 : 0 ≤ farC2 κ η * (2 * η * farP κ η * (S ^ (farP κ η - 2) - S ^ farP κ η)) :=
      mul_nonneg hC2.le (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.2 hQ))
    calc _ = -2 * (farC2 κ η * η) * S ^ farP κ η -
          farC2 κ η * (2 * η * farP κ η * (S ^ (farP κ η - 2) - S ^ farP κ η)) := by ring
      _ ≤ -2 * (farC2 κ η * η) * S ^ farP κ η := by linarith
      _ = -12 * (2 * S) ^ farP κ η := by rw [e2, ← hD]; ring
  have hD0 : 0 ≤ (2 * S) ^ farP κ η := Real.rpow_nonneg (by linarith) _
  rcases le_total S (1 / 2) with hS | hS
  · have h6 : 2 ≤ 1 / S := by rw [le_div_iff₀ h0]; linarith
    linarith
  · have h6 : 1 ≤ 1 / S := by rw [le_div_iff₀ h0]; linarith
    have h7 : 1 ≤ (2 * S) ^ farP κ η := Real.one_le_rpow (by linarith) (by linarith)
    linarith

namespace FarGen

theorem sine_le_one {z : ℂ} (hz : 0 < z.im) : sine z ≤ 1 :=
  (div_le_one (norm_pos_iff.2 (ne_zero_of_im hz))).2 ((le_abs_self _).trans (Complex.abs_im_le_norm z))

/-- The one-point function `exp(-(λ-η)ℓ) φ(S)`: smoothness, generator and noise derivative. -/
theorem genAt_phi {κ : ℝ} (hκ : 0 < κ) (η : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    GenAt farDrift1 (fzNoise κ) (fun y => Real.exp (-(1 - κ / 8 - η) * y.2) * farPhi κ η (sine y.1)) x
      (Real.exp (-(1 - κ / 8 - η) * x.2) * (sine x.1 ^ 2 / ‖x.1‖ ^ 2) * phiDrift κ η (sine x.1))
      (Real.exp (-(1 - κ / 8 - η) * x.2) * (Real.sqrt κ * invC x.1) *
        (farC1 κ * sine x.1 + farP κ η * farC2 κ η * sine x.1 ^ farP κ η)) := by
  have h : ∀ r : ℝ, GenAt farDrift1 (fzNoise κ) (fun y => Real.exp (-(1 - κ / 8 - η) * y.2) * sine y.1 ^ r) x _ _ :=
    fun r => ⟨(genAt_exp_sine hκ (-(1 - κ / 8 - η)) r hx).smooth, gen_sine_rpow hκ η r hx,
      (genAt_exp_sine hκ (-(1 - κ / 8 - η)) r hx).noise_eq⟩
  refine (((h 0).add ((h 1).const_mul (farC1 κ))).add ((h (farP κ η)).const_mul (farC2 κ η))).congr
    (Eventually.of_forall fun y => ?_) ?_ ?_
  · simp only [farPhi, Real.rpow_zero, Real.rpow_one]
    ring
  · have h1 : sine x.1 ^ ((1 : ℝ) - 2) = 1 / sine x.1 := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, one_div]
    have h2 : κ / 2 * (8 / κ - 1 - 0) = 4 * (1 - κ / 8) := by field_simp; ring
    rw [h1, h2]
    simp only [phiDrift, Real.rpow_zero, Real.rpow_one]
    ring
  · simp only [Real.rpow_zero, Real.rpow_one]
    ring

end FarGen

/-- **The one-point supermartingale** `exp(-(λ-η)ℓ) φ(S)`, with the exact gain `S/|z|²`. -/
theorem gen_phi_le {κ η : ℝ} (h : FarRange κ η) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    dynkinGen farDrift1 (fzNoise κ) (fun y => Real.exp (-(1 - κ / 8 - η) * y.2) * farPhi κ η (sine y.1)) x ≤
      -(Real.exp (-(1 - κ / 8 - η) * x.2) * (sine x.1 / ‖x.1‖ ^ 2)) := by
  have hS := sine_pos hx
  have hu : 0 < ‖x.1‖ := norm_pos_iff.2 (ne_zero_of_im hx)
  have h1 : phiDrift κ η (sine x.1) ≤ -(1 / sine x.1) := phi_drift_le h hS (sine_le_one hx)
  rw [(genAt_phi h.1 η hx).gen_eq]
  calc _ ≤ Real.exp (-(1 - κ / 8 - η) * x.2) * (sine x.1 ^ 2 / ‖x.1‖ ^ 2) * -(1 / sine x.1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by field_simp

/-- `F` is smooth where both points are in the upper half-plane and different. -/
theorem farF_contDiffOn (κ η : ℝ) : ContDiffOn ℝ 3 (farF κ η) fzO2 := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hz1 : ContDiff ℝ 3 (fun y : E2 => y.1.1) := contDiff_fst.comp contDiff_fst
  have hw1 : ContDiff ℝ 3 (fun y : E2 => y.2.1) := contDiff_fst.comp contDiff_snd
  have hl1 : ContDiff ℝ 3 (fun y : E2 => y.1.2) := contDiff_snd.comp contDiff_fst
  have hl2 : ContDiff ℝ 3 (fun y : E2 => y.2.2) := contDiff_snd.comp contDiff_snd
  have hz := ne_zero_of_im hx.1
  have hw := ne_zero_of_im hx.2.1
  have iz : ContDiffAt ℝ 3 (fun y : E2 => y.1.1.im) x := (Complex.imCLM.contDiff.comp hz1).contDiffAt
  have iw : ContDiffAt ℝ 3 (fun y : E2 => y.2.1.im) x := (Complex.imCLM.contDiff.comp hw1).contDiffAt
  have sz : ContDiffAt ℝ 3 (fun y : E2 => sine y.1.1) x := iz.div (hz1.contDiffAt.norm ℝ hz) (norm_ne_zero_iff.2 hz)
  have sw : ContDiffAt ℝ 3 (fun y : E2 => sine y.2.1) x := iw.div (hw1.contDiffAt.norm ℝ hw) (norm_ne_zero_iff.2 hw)
  have h1 : subL x ≠ 0 := sub_ne_zero.2 hx.2.2
  have h2 : subConjL x ≠ 0 := ne_zero_sub_conj hx.1 hx.2.1
  have hR : ContDiffAt ℝ 3 (fun y : E2 => pairR y.1.1 y.2.1) x :=
    (iz.mul iw).div ((subL.contDiff.contDiffAt.norm ℝ h1).mul (subConjL.contDiff.contDiffAt.norm ℝ h2))
      (mul_ne_zero (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2))
  have pz : ContDiffAt ℝ 3 (fun y : E2 => farPhi κ η (sine y.1.1)) x :=
    (contDiffAt_const.add (contDiffAt_const.mul sz)).add
      (contDiffAt_const.mul (sz.rpow_const_of_ne (sine_pos hx.1).ne'))
  have pw : ContDiffAt ℝ 3 (fun y : E2 => farPhi κ η (sine y.2.1)) x :=
    (contDiffAt_const.add (contDiffAt_const.mul sw)).add
      (contDiffAt_const.mul (sw.rpow_const_of_ne (sine_pos hx.2.1).ne'))
  have hP : ContDiffAt ℝ 3 (fun y : E2 => farPair κ y.1.1 y.2.1) x :=
    ((sz.mul sw).rpow_const_of_ne (mul_pos (sine_pos hx.1) (sine_pos hx.2.1)).ne').mul
      (hR.rpow_const_of_ne (pairR_pos hx.1 hx.2.1 hx.2.2).ne')
  exact (contDiffAt_const.mul (hl1.add hl2).contDiffAt).exp.mul ((pz.mul pw).add (contDiffAt_const.mul hP))

namespace FarGen

theorem one_le_farN {κ η : ℝ} (h : FarRange κ η) : 1 ≤ farN κ η := by
  obtain ⟨hκ, hκ4, hη, hηl, hη2⟩ := id h
  have hp := one_le_farP h
  have hC1 := farC1_pos h
  have hC2 : 1 ≤ farC2 κ η := by
    have h2 : (1 : ℝ) ≤ 2 ^ farP κ η := Real.one_le_rpow (by norm_num) (by linarith)
    rw [farC2, le_div_iff₀ hη]
    linarith
  have hkp : 2 ≤ κ * farP κ η := by
    have h1 : κ * farP κ η = 8 - κ - 4 * η := by unfold farP; field_simp
    rw [h1]; linarith
  have h3 : farP κ η ≤ farC1 κ + farP κ η * farC2 κ η := by nlinarith
  have h4 : farP κ η ^ 2 ≤ (farC1 κ + farP κ η * farC2 κ η) ^ 2 := by gcongr
  calc (1 : ℝ) ≤ κ * farP κ η ^ 2 := by nlinarith
    _ ≤ farN κ η := by unfold farN; gcongr

theorem farM_pos {κ η : ℝ} (h : FarRange κ η) : 0 < farM κ η := by
  have hN : 0 < farN κ η := by linarith [one_le_farN h]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos (by positivity) _))
    (mul_pos (by norm_num) h.2.2.1)

theorem one_le_farPhi {κ η S : ℝ} (h : FarRange κ η) (hS : 0 ≤ S) : 1 ≤ farPhi κ η S := by
  have h1 := mul_nonneg (farC1_pos h).le hS
  have h2 := mul_nonneg (farC2_pos h).le (Real.rpow_nonneg hS (farP κ η))
  unfold farPhi; linarith

/-- The two-point term is at least `N^{-a} (4N³)^{-λ}` where the drift of `φ φ` can be positive. -/
theorem farPair_lower {κ η : ℝ} (h : FarRange κ η) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hzw : z ≠ w)
    (h1 : 1 ≤ farN κ η ^ 2 * (sine z * sine w)) (h2 : ‖z‖ ≤ farN κ η * ‖w‖) (h3 : ‖w‖ ≤ farN κ η * ‖z‖) :
    farN κ η ≤ 8 * η * farM κ η * farPair κ z w := by
  obtain ⟨hκ, hκ4, hη, hηl, hη2⟩ := id h
  have hN1 := one_le_farN h
  set N := farN κ η with hN
  have hN0 : 0 < N := by linarith
  have hu : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_im hz)
  have hv : 0 < ‖w‖ := norm_pos_iff.2 (ne_zero_of_im hw)
  have ha : 0 ≤ (8 / κ - 1) / 2 := by
    have : 1 ≤ 8 / κ := by rw [le_div_iff₀ hκ]; linarith
    linarith
  have hl : 0 ≤ 1 - κ / 8 := by linarith
  have hS : 1 / N ^ 2 ≤ sine z * sine w := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hD : 0 < ‖z - w‖ * ‖z - conj w‖ :=
    mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hzw)) (norm_pos_iff.2 (ne_zero_sub_conj hz hw))
  have hD2 : ‖z - w‖ * ‖z - conj w‖ ≤ (‖z‖ + ‖w‖) ^ 2 := by
    have e1 := norm_sub_le z w
    have e2 : ‖z - conj w‖ ≤ ‖z‖ + ‖w‖ := by
      have := norm_sub_le z (conj w); rwa [Complex.norm_conj] at this
    rw [sq]; gcongr
  have huv : (‖z‖ + ‖w‖) ^ 2 ≤ 4 * N * (‖z‖ * ‖w‖) := by
    have e1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)
    have e2 : N * (‖z‖ + ‖w‖) ^ 2 ≤ N * (4 * N * (‖z‖ * ‖w‖)) := by
      have e3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hN1) (by linarith : 0 ≤ 3 * N + 1)) (mul_pos hu hv).le
      nlinarith
    exact le_of_mul_le_mul_left e2 hN0
  have hR : 1 / (4 * N ^ 3) ≤ pairR z w := by
    have e1 : z.im * w.im = sine z * sine w * (‖z‖ * ‖w‖) := by unfold sine; field_simp
    rw [pairR, div_le_div_iff₀ (by positivity) hD, e1, one_mul]
    have e2 : ‖z‖ * ‖w‖ ≤ N ^ 2 * (sine z * sine w) * (‖z‖ * ‖w‖) := le_mul_of_one_le_left (by positivity) h1
    calc ‖z - w‖ * ‖z - conj w‖ ≤ 4 * N * (‖z‖ * ‖w‖) := hD2.trans huv
      _ ≤ 4 * N * (N ^ 2 * (sine z * sine w) * (‖z‖ * ‖w‖)) := by gcongr
      _ = sine z * sine w * (‖z‖ * ‖w‖) * (4 * N ^ 3) := by ring
  have hP : (1 / N ^ 2) ^ ((8 / κ - 1) / 2) * (1 / (4 * N ^ 3)) ^ (1 - κ / 8) ≤ farPair κ z w := by
    unfold farPair
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hS ha) (Real.rpow_le_rpow (by positivity) hR hl)
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (mul_pos (sine_pos hz) (sine_pos hw)).le _)
  have e1 : N ^ (8 / κ) * (1 / N ^ 2) ^ ((8 / κ - 1) / 2) = N := by
    have : 1 / N ^ 2 = N ^ (-2 : ℝ) := by rw [Real.rpow_neg hN0.le, Real.rpow_two, one_div]
    rw [this, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    rw [show 8 / κ + -2 * ((8 / κ - 1) / 2) = 1 by ring, Real.rpow_one]
  have e2 : (4 * N ^ 3) ^ (1 - κ / 8) * (1 / (4 * N ^ 3)) ^ (1 - κ / 8) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), mul_one_div_cancel (by positivity), Real.one_rpow]
  have e3 : 8 * η * farM κ η = N ^ (8 / κ) * (4 * N ^ 3) ^ (1 - κ / 8) := by
    unfold farM; rw [← hN]; field_simp
  have h0 : 0 ≤ N ^ (8 / κ) * (4 * N ^ 3) ^ (1 - κ / 8) :=
    mul_nonneg (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg (by positivity) _)
  calc N = N ^ (8 / κ) * (1 / N ^ 2) ^ ((8 / κ - 1) / 2) *
        ((4 * N ^ 3) ^ (1 - κ / 8) * (1 / (4 * N ^ 3)) ^ (1 - κ / 8)) := by rw [e1, e2, mul_one]
    _ = N ^ (8 / κ) * (4 * N ^ 3) ^ (1 - κ / 8) *
        ((1 / N ^ 2) ^ ((8 / κ - 1) / 2) * (1 / (4 * N ^ 3)) ^ (1 - κ / 8)) := by ring
    _ ≤ 8 * η * farM κ η * farPair κ z w := by rw [e3]; exact mul_le_mul_of_nonneg_left hP h0

/-- The inequality in real numbers: `i = 1/|Z|`, `j = 1/|W|`, `A`, `B` the two sines, `q = 8 η M (S_z S_w)^{a/2} R^λ`. -/
theorem drift_core {N A B i j q : ℝ} (hN : 1 ≤ N) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B) (hB1 : B ≤ 1) (hi : 0 < i)
    (hj : 0 < j) (hq : 0 ≤ q) (h : 1 ≤ N ^ 2 * (A * B) → i ≤ N * j → j ≤ N * i → N ≤ q) :
    -(A * i ^ 2) - B * j ^ 2 + N * (A * i * (B * j)) - q / 2 * ((A * i) ^ 2 + (B * j) ^ 2) ≤ 0 := by
  have hN0 : 0 < N := by linarith
  have hAB : 0 < A * i * (B * j) := by positivity
  have hsq : 0 ≤ q / 2 * (A * i - B * j) ^ 2 := by positivity
  have hsum : 0 ≤ q / 2 * ((A * i) ^ 2 + (B * j) ^ 2) := by positivity
  by_cases hc : N * (A * i * (B * j)) ≤ A * i ^ 2 + B * j ^ 2
  · linarith
  · push Not at hc
    have h1 : i < N * B * j := by
      have : A * i * i < A * i * (N * B * j) := by nlinarith [mul_pos hB (pow_pos hj 2)]
      exact lt_of_mul_lt_mul_left this (by positivity)
    have h2 : j < N * A * i := by
      have : B * j * j < B * j * (N * A * i) := by nlinarith [mul_pos hA (pow_pos hi 2)]
      exact lt_of_mul_lt_mul_left this (by positivity)
    have h3 : 1 ≤ N ^ 2 * (A * B) := by
      have h4 : i * j < N * B * j * (N * A * i) := mul_lt_mul'' h1 h2 hi.le hj.le
      have h5 : i * j * 1 < i * j * (N ^ 2 * (A * B)) := by linarith
      exact (lt_of_mul_lt_mul_left h5 (by positivity)).le
    have h4 : i ≤ N * j := h1.le.trans (by
      have : N * j * B ≤ N * j * 1 := mul_le_mul_of_nonneg_left hB1 (by positivity)
      linarith)
    have h5 : j ≤ N * i := h2.le.trans (by
      have : N * i * A ≤ N * i * 1 := mul_le_mul_of_nonneg_left hA1 (by positivity)
      linarith)
    have h6 := mul_le_mul_of_nonneg_right (h h3 h4 h5) hAB.le
    have h7 : 0 < A * i ^ 2 := by positivity
    have h8 : 0 < B * j ^ 2 := by positivity
    nlinarith

theorem abs_invC_le {z : ℂ} (hz : 0 < z.im) : |invC z| ≤ 1 / ‖z‖ := by
  have hu : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_im hz)
  rw [invC, abs_div, abs_of_pos (pow_pos hu 2), div_le_div_iff₀ (pow_pos hu 2) hu, sq, one_mul]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) hu.le

theorem noise_factor_le {κ η S : ℝ} (h : FarRange κ η) (h0 : 0 < S) (h1 : S ≤ 1) :
    0 ≤ farC1 κ * S + farP κ η * farC2 κ η * S ^ farP κ η ∧
      farC1 κ * S + farP κ η * farC2 κ η * S ^ farP κ η ≤ (farC1 κ + farP κ η * farC2 κ η) * S := by
  have hp := one_le_farP h
  have hC1 := farC1_pos h
  have hpC : 0 ≤ farP κ η * farC2 κ η := mul_nonneg (by linarith) (farC2_pos h).le
  have hS : S ^ farP κ η ≤ S := by
    simpa using Real.rpow_le_rpow_of_exponent_ge h0 h1 hp
  refine ⟨add_nonneg (mul_nonneg hC1.le h0.le) (mul_nonneg hpC (Real.rpow_nonneg h0.le _)), ?_⟩
  have := mul_le_mul_of_nonneg_left hS hpC
  linarith

end FarGen

/-- **The drift of `F` is nowhere positive.** -/
theorem gen_farF_nonpos {κ η : ℝ} (h : FarRange κ η) : ∀ x ∈ fzO2, dynkinGen farDrift (fzNoise2 κ) (farF κ η) x ≤ 0 := by
  intro x hx
  obtain ⟨hκ, hκ4, hη, hηl, hη2⟩ := id h
  have hk : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  have g1 := genAt_phi hκ η hx.1
  have g2 := genAt_phi hκ η hx.2.1
  have hF := ((genAt_fst g1).mul (genAt_snd g2)).add ((genAt_farPair hκ η hx).const_mul (farM κ η))
  have hF' := hF.congr (G := farF κ η) (Eventually.of_forall fun y => by
    simp only [farF, farH]
    rw [mul_add (-(1 - κ / 8 - η)), Real.exp_add]
    ring) rfl rfl
  rw [hF'.gen_eq]
  have l1 := gen_phi_le h hx.1
  have l2 := gen_phi_le h hx.2.1
  rw [g1.gen_eq] at l1
  rw [g2.gen_eq] at l2
  rw [mul_add (-(1 - κ / 8 - η)) x.1.2, Real.exp_add]
  set E₁ := Real.exp (-(1 - κ / 8 - η) * x.1.2) with hE₁
  set E₂ := Real.exp (-(1 - κ / 8 - η) * x.2.2) with hE₂
  have hE1 : 0 < E₁ := Real.exp_pos _
  have hE2 : 0 < E₂ := Real.exp_pos _
  have hA := sine_pos hx.1
  have hB := sine_pos hx.2.1
  have hA1 := sine_le_one hx.1
  have hB1 := sine_le_one hx.2.1
  have hu : 0 < ‖x.1.1‖ := norm_pos_iff.2 (ne_zero_of_im hx.1)
  have hv : 0 < ‖x.2.1‖ := norm_pos_iff.2 (ne_zero_of_im hx.2.1)
  have hN1 := one_le_farN h
  have hM := farM_pos h
  have hP : 0 < farPair κ x.1.1 x.2.1 :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos hA hB) _) (Real.rpow_pos_of_pos (pairR_pos hx.1 hx.2.1 hx.2.2) _)
  have f1 := one_le_farPhi h hA.le
  have f2 := one_le_farPhi h hB.le
  have c1 := abs_invC_le hx.1
  have c2 := abs_invC_le hx.2.1
  obtain ⟨n1, n1'⟩ := noise_factor_le h hA hA1
  obtain ⟨n2, n2'⟩ := noise_factor_le h hB hB1
  have s1 : invS x.1.1 = sine x.1.1 * (1 / ‖x.1.1‖) := by unfold invS sine; field_simp
  have s2 : invS x.2.1 = sine x.2.1 * (1 / ‖x.2.1‖) := by unfold invS sine; field_simp
  have core := drift_core (q := 8 * η * farM κ η * farPair κ x.1.1 x.2.1) hN1 hA hA1 hB hB1
    (one_div_pos.2 hu) (one_div_pos.2 hv) (by positivity) (fun h1 h2 h3 => by
      have h2' : ‖x.2.1‖ ≤ farN κ η * ‖x.1.1‖ := by
        rw [mul_one_div, div_le_div_iff₀ hu hv, one_mul] at h2; exact h2
      have h3' : ‖x.1.1‖ ≤ farN κ η * ‖x.2.1‖ := by
        rw [mul_one_div, div_le_div_iff₀ hv hu, one_mul] at h3; exact h3
      exact farPair_lower h hx.1 hx.2.1 hx.2.2 h1 h3' h2')
  set A := sine x.1.1
  set B := sine x.2.1
  set i := 1 / ‖x.1.1‖ with hi
  set j := 1 / ‖x.2.1‖ with hj
  have hi0 : 0 < i := one_div_pos.2 hu
  have hj0 : 0 < j := one_div_pos.2 hv
  set P := farPair κ x.1.1 x.2.1
  set M := farM κ η
  have a1 : A / ‖x.1.1‖ ^ 2 = A * i ^ 2 := by rw [hi]; ring
  have a2 : B / ‖x.2.1‖ ^ 2 = B * j ^ 2 := by rw [hj]; ring
  rw [a1] at l1
  rw [a2] at l2
  -- the two one-point terms
  have b1 : E₁ * farPhi κ η A * (E₂ * (B ^ 2 / ‖x.2.1‖ ^ 2) * phiDrift κ η B) ≤ -(E₁ * E₂ * (B * j ^ 2)) := by
    have hh : 0 ≤ E₁ * (E₂ * (B * j ^ 2)) := by positivity
    calc _ ≤ E₁ * farPhi κ η A * -(E₂ * (B * j ^ 2)) := mul_le_mul_of_nonneg_left l2 (by positivity)
      _ = -(farPhi κ η A * (E₁ * (E₂ * (B * j ^ 2)))) := by ring
      _ ≤ -(1 * (E₁ * (E₂ * (B * j ^ 2)))) := neg_le_neg (mul_le_mul_of_nonneg_right f1 hh)
      _ = _ := by ring
  have b2 : E₂ * farPhi κ η B * (E₁ * (A ^ 2 / ‖x.1.1‖ ^ 2) * phiDrift κ η A) ≤ -(E₁ * E₂ * (A * i ^ 2)) := by
    have hh : 0 ≤ E₁ * (E₂ * (A * i ^ 2)) := by positivity
    calc _ ≤ E₂ * farPhi κ η B * -(E₁ * (A * i ^ 2)) := mul_le_mul_of_nonneg_left l1 (by positivity)
      _ = -(farPhi κ η B * (E₁ * (E₂ * (A * i ^ 2)))) := by ring
      _ ≤ -(1 * (E₁ * (E₂ * (A * i ^ 2)))) := neg_le_neg (mul_le_mul_of_nonneg_right f2 hh)
      _ = _ := by ring
  -- the term of the common noise
  have b3 : E₁ * (Real.sqrt κ * invC x.1.1) * (farC1 κ * A + farP κ η * farC2 κ η * A ^ farP κ η) *
      (E₂ * (Real.sqrt κ * invC x.2.1) * (farC1 κ * B + farP κ η * farC2 κ η * B ^ farP κ η)) ≤
      E₁ * E₂ * (farN κ η * (A * i * (B * j))) := by
    set q1 := farC1 κ * A + farP κ η * farC2 κ η * A ^ farP κ η
    set q2 := farC1 κ * B + farP κ η * farC2 κ η * B ^ farP κ η
    have d1 : invC x.1.1 * invC x.2.1 ≤ i * j :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul c1 c2 (abs_nonneg _) hi0.le)
    have d2 : q1 * q2 ≤ (farC1 κ + farP κ η * farC2 κ η) * A * ((farC1 κ + farP κ η * farC2 κ η) * B) :=
      mul_le_mul n1' n2' n2 (n1.trans n1')
    calc _ = E₁ * E₂ * (Real.sqrt κ * Real.sqrt κ) * (invC x.1.1 * invC x.2.1 * (q1 * q2)) := by ring
      _ ≤ E₁ * E₂ * (Real.sqrt κ * Real.sqrt κ) * (i * j *
          ((farC1 κ + farP κ η * farC2 κ η) * A * ((farC1 κ + farP κ η * farC2 κ η) * B))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul d1 d2 (mul_nonneg n1 n2) (by positivity)
      _ = _ := by rw [hk]; unfold farN; ring
  -- the two-point term
  have b4 : M * ((-4 * η * (invS x.1.1 ^ 2 + invS x.2.1 ^ 2) -
      (κ * (8 / κ - 1) ^ 2 / 8 + 2 * (1 - κ / 8)) * (invC x.1.1 - invC x.2.1) ^ 2) * (E₁ * E₂ * P)) ≤
      -(E₁ * E₂ * (8 * η * M * P / 2 * ((A * i) ^ 2 + (B * j) ^ 2))) := by
    have hl : 0 ≤ 1 - κ / 8 := by linarith
    have d1 : 0 ≤ M * ((κ * (8 / κ - 1) ^ 2 / 8 + 2 * (1 - κ / 8)) * (invC x.1.1 - invC x.2.1) ^ 2 * (E₁ * E₂ * P)) := by
      positivity
    rw [s1, s2]
    linarith
  have hE12 : 0 ≤ E₁ * E₂ := by positivity
  have fin := mul_nonpos_of_nonneg_of_nonpos hE12 core
  linarith

/-- `1 ≤ h`. -/
theorem one_le_farH {κ η : ℝ} (h : FarRange κ η) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : 1 ≤ farH κ η z w := by
  have h1 := one_le_farPhi h (sine_pos hz).le
  have h2 := one_le_farPhi h (sine_pos hw).le
  have h3 : 0 ≤ farPair κ z w := by
    unfold farPair pairR
    have := (sine_pos hz).le
    have := (sine_pos hw).le
    positivity
  have h4 := mul_nonneg (farM_pos h).le h3
  have h5 := one_le_mul_of_one_le_of_one_le h1 h2
  unfold farH
  linarith

/-- `h ≤ (1 + C₁ + C₂)² + M (4ρ)^{-λ}`. -/
theorem farH_le {κ η : ℝ} (h : FarRange κ η) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hzw : z ≠ w) :
    farH κ η z w ≤ (1 + farC1 κ + farC2 κ η) ^ 2 + farM κ η * (4 * pairRho z w) ^ (-(1 - κ / 8)) := by
  obtain ⟨hκ, hκ4, hη, hηl, hη2⟩ := id h
  have hp := one_le_farP h
  have hC1 := farC1_pos h
  have hC2 := farC2_pos h
  have phi : ∀ {u : ℂ}, 0 < u.im → farPhi κ η (sine u) ≤ 1 + farC1 κ + farC2 κ η := fun {u} hu => by
    have h1 := mul_le_mul_of_nonneg_left (sine_le_one hu) hC1.le
    have h2 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (sine_pos hu).le (sine_le_one hu) (by linarith : 0 ≤ farP κ η)) hC2.le
    unfold farPhi
    linarith
  have ha : 0 ≤ (8 / κ - 1) / 2 := by
    have : 1 ≤ 8 / κ := by rw [le_div_iff₀ hκ]; linarith
    linarith
  have hl : 0 ≤ 1 - κ / 8 := by linarith
  have n1 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have n2 : 0 < ‖z - conj w‖ := norm_pos_iff.2 (ne_zero_sub_conj hz hw)
  have hY : 4 * (z.im * w.im) ≤ ‖z - conj w‖ ^ 2 := by
    have e1 : (z - conj w).im = z.im + w.im := by simp
    have e2 : (z - conj w).im ^ 2 ≤ ‖z - conj w‖ ^ 2 := sq_le_sq' (by
      have := Complex.abs_im_le_norm (z - conj w)
      linarith [neg_abs_le (z - conj w).im]) (Complex.im_le_norm _)
    rw [e1] at e2
    nlinarith [sq_nonneg (z.im - w.im)]
  have hrho : 0 < 4 * pairRho z w := mul_pos (by norm_num) (div_pos n1 n2)
  have hR : pairR z w ≤ (4 * pairRho z w)⁻¹ := by
    have e1 : (4 * pairRho z w)⁻¹ = ‖z - conj w‖ / (4 * ‖z - w‖) := by unfold pairRho; field_simp
    rw [e1, pairR, div_le_div_iff₀ (mul_pos n1 n2) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hY n1.le]
  have hP : farPair κ z w ≤ (4 * pairRho z w) ^ (-(1 - κ / 8)) := by
    have hSS : sine z * sine w ≤ 1 := mul_le_one₀ (sine_le_one hz) (sine_pos hw).le (sine_le_one hw)
    have e1 := Real.rpow_le_one (mul_pos (sine_pos hz) (sine_pos hw)).le hSS ha
    have e2 := Real.rpow_le_rpow (pairR_pos hz hw hzw).le hR hl
    rw [Real.rpow_neg hrho.le, ← Real.inv_rpow hrho.le]
    calc farPair κ z w ≤ 1 * pairR z w ^ (1 - κ / 8) :=
          mul_le_mul_of_nonneg_right e1 (Real.rpow_nonneg (pairR_pos hz hw hzw).le _)
      _ ≤ _ := by rw [one_mul]; exact e2
  have h1 := phi hz
  have h2 := phi hw
  have h3 : 0 ≤ farPhi κ η (sine w) := by linarith [one_le_farPhi h (sine_pos hw).le]
  unfold farH
  calc _ ≤ (1 + farC1 κ + farC2 κ η) * (1 + farC1 κ + farC2 κ η) +
        farM κ η * (4 * pairRho z w) ^ (-(1 - κ / 8)) :=
        add_le_add (mul_le_mul h1 h2 h3 (by positivity)) (mul_le_mul_of_nonneg_left hP (farM_pos h).le)
    _ = _ := by ring

end MoT.N23
