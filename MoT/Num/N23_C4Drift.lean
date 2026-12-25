import MoT.Num.N23_FarB1
import MoT.Num.N23_FarB2
import MoT.Num.N23_FarB3
import MoT.Num.N23_C4Time
import QuantumZipper.Proofs.Thm18.LWFarDefs
import IGBlueprint.Lib.KoebeAreaBound

/-! # One point after a stopping time, and two points that are far apart

`κ ∈ (0,4)`, `λ = 1 - κ/8`, `m = min (4 - κ) (κ/2)`. For a point `z` of the upper half-plane `Z` is its image under the centred
Loewner flow, `ℓ` the logarithm of half its conformal radius, `S = Im Z / |Z|`, and `Λ = c - ℓ` with `c` the value of `ℓ` at an
earlier time. For two points `z`, `w` with `R = Im Z Im W / (|Z - W| |Z - W̄|)` small, `c4K` below has drift at most zero. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal ComplexConjugate

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart

/-- The rate `m = min (4 - κ) (κ/2)`. -/
def c4m (κ : ℝ) : ℝ := min (4 - κ) (κ / 2)

/-- The bound `C₁ + p C₂` of the derivative of `φ` on `(0, 1]`. -/
def c4Cp (κ η : ℝ) : ℝ := farC1 κ + farP κ η * farC2 κ η

/-- `Q₀ = κ (C₁ + p C₂)`. -/
def c4Q (κ η : ℝ) : ℝ := κ * c4Cp κ η

/-- `N₁ = max Q₀ (2 Q₀ / m)`. -/
def c4N1 (κ η : ℝ) : ℝ := max (c4Q κ η) (2 * c4Q κ η / c4m κ)

/-- `E = 2 Q₀ N₁ C₃' r₀` with `C₃' = 8 N₁ Q₀² / m`. -/
def c4E (κ η r : ℝ) : ℝ := 2 * c4Q κ η * c4N1 κ η * (8 * c4N1 κ η * c4Q κ η ^ 2 / c4m κ) * r

/-- `S + (m/8) Λ` with `Λ = c - ℓ`. -/
def c4One (κ c : ℝ) (x : ℂ × ℝ) : ℝ := sine x.1 + c4m κ / 8 * (c - x.2)

/-- `exp(-(λ-η) ℓ_w) [ φ(S_w) (S_z + (m/8) Λ_z) + E φ(S_z) φ(S_w) ]`. The page's function is this one times a constant of the
past. -/
def c4K (κ η r c : ℝ) (x : E2) : ℝ :=
  Real.exp (-(1 - κ / 8 - η) * x.2.2) *
    (farPhi κ η (sine x.2.1) * c4One κ c x.1 + c4E κ η r * farPhi κ η (sine x.1.1) * farPhi κ η (sine x.2.1))

/-! ## The constants -/

theorem c4m_pos {κ : ℝ} (h0 : 0 < κ) (h4 : κ < 4) : 0 < c4m κ :=
  lt_min (by linarith) (by linarith)

theorem c4_one_le_farP {κ η : ℝ} (h : FarRange κ η) : 1 ≤ farP κ η := by
  obtain ⟨h0, h4, _, _, hη⟩ := h
  unfold farP
  rw [div_sub_one h0.ne', div_sub_div_same, le_div_iff₀ h0]
  linarith

theorem c4_twelve_le_farC2 {κ η : ℝ} (h : FarRange κ η) : 12 ≤ farC2 κ η := by
  have hp := c4_one_le_farP h
  obtain ⟨h0, _, hη, hηl, _⟩ := h
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ farP κ η := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  unfold farC2
  rw [le_div_iff₀ hη]
  linarith

private theorem c4_twentyfour_le_c4Q {κ η : ℝ} (h : FarRange κ η) : 24 ≤ c4Q κ η := by
  have hp := c4_one_le_farP h
  have hC2 := c4_twelve_le_farC2 h
  obtain ⟨h0, h4, _, _, hη⟩ := h
  have h1 : 0 ≤ farC1 κ := div_nonneg (by norm_num) (by linarith)
  have h2 : 2 ≤ κ * farP κ η := by
    have e : κ * farP κ η = 8 - κ - 4 * η := by
      unfold farP
      field_simp
    rw [e]
    linarith
  have h3 : 2 * 12 ≤ κ * farP κ η * farC2 κ η := mul_le_mul h2 hC2 (by norm_num) (by linarith)
  unfold c4Q c4Cp
  nlinarith [mul_nonneg h0.le h1]

/-! ## One point -/

private theorem c4_sine_line (z v : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun s : ℝ => sine (z + s * v))
      (v.im / ‖z‖ - z.im * (z.re * v.re + z.im * v.im) / ‖z‖ ^ 3) 0 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : HasDerivAt (fun s : ℝ => z.re + s * v.re) v.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add z.re
  have him : HasDerivAt (fun s : ℝ => z.im + s * v.im) v.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add z.im
  have h0 : (z.re + 0 * v.re) ^ 2 + (z.im + 0 * v.im) ^ 2 = ‖z‖ ^ 2 := by rw [hsq]; ring
  have hr := ((hre.pow 2).add (him.pow 2)).sqrt (by
    simp only [Pi.add_apply, Pi.pow_apply]; rw [h0]; positivity)
  have hq := him.div hr (by
    simp only [Pi.add_apply, Pi.pow_apply]; rw [h0, Real.sqrt_sq hn.le]; exact hn.ne')
  have e : (fun s : ℝ => sine (z + s * v)) =
      fun s => (z.im + s * v.im) / Real.sqrt ((z.re + s * v.re) ^ 2 + (z.im + s * v.im) ^ 2) := by
    funext s
    unfold sine
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  rw [e]
  refine hq.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [h0, Real.sqrt_sq hn.le]
  simp only [zero_mul, add_zero]
  field_simp
  ring

/-- **One point, the drift.** -/
theorem gen_c4One_le {κ : ℝ} (h0 : 0 < κ) (h4 : κ < 4) (c : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    dynkinGen farDrift1 (fzNoise κ) (c4One κ c) x ≤ -(c4m κ / 2) * (sine x.1 / ‖x.1‖ ^ 2) := by
  have hm := c4m_pos h0 h4
  have hz : x.1 ≠ 0 := fun e => by simp [e] at hx
  have hn : 0 < ‖x.1‖ := norm_pos_iff.2 hz
  have hsq : ‖x.1‖ ^ 2 = x.1.re ^ 2 + x.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcd : ContDiffAt ℝ 2 (c4One κ c) x := by
    have h1 : ContDiffAt ℝ 2 (fun y : ℂ × ℝ => sine y.1) x := by
      unfold sine
      exact (Complex.imCLM.contDiff.contDiffAt.comp x contDiffAt_fst).div
        (contDiffAt_fst.norm ℝ hz) hn.ne'
    exact h1.add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd))
  have hline : ∀ v : ℂ × ℝ, (fun s : ℝ => c4One κ c (x + s • v)) =
      fun s : ℝ => sine (x.1 + (s : ℂ) * v.1) + c4m κ / 8 * (c - (x.2 + s * v.2)) := by
    intro v
    funext s
    simp [c4One]
  -- the noise
  have hno : ∀ s : ℝ, HasDerivAt (fun s : ℝ => c4One κ c (x + s • fzNoise κ))
      (x.1.im * Real.sqrt κ * (x.1.re - s * Real.sqrt κ) /
        Real.sqrt ((x.1.re - s * Real.sqrt κ) ^ 2 + x.1.im ^ 2) ^ 3) s := by
    intro s
    have e : (fun s : ℝ => c4One κ c (x + s • fzNoise κ)) = fun s =>
        x.1.im / Real.sqrt ((x.1.re - s * Real.sqrt κ) ^ 2 + x.1.im ^ 2) + c4m κ / 8 * (c - x.2) := by
      rw [hline]
      funext s
      unfold sine fzNoise
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [sub_eq_add_neg]
    rw [e]
    have hpos : 0 < (x.1.re - s * Real.sqrt κ) ^ 2 + x.1.im ^ 2 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => x.1.re - s * Real.sqrt κ) (-Real.sqrt κ) s := by
      simpa using ((hasDerivAt_id s).mul_const (Real.sqrt κ)).const_sub x.1.re
    have h2 := ((h1.pow 2).add_const (x.1.im ^ 2)).sqrt hpos.ne'
    have h3 := ((hasDerivAt_const s x.1.im).div h2 (Real.sqrt_pos.2 hpos).ne').add_const
      (c4m κ / 8 * (c - x.2))
    refine h3.congr_deriv ?_
    simp only [Pi.pow_apply]
    have := (Real.sqrt_pos.2 hpos).ne'
    field_simp
    ring
  have hR : Real.sqrt (x.1.re ^ 2 + x.1.im ^ 2) = ‖x.1‖ := by rw [← hsq, Real.sqrt_sq hn.le]
  have hD2 : deriv (fun s : ℝ => deriv (fun t : ℝ => c4One κ c (x + t • fzNoise κ)) s) 0 =
      κ * x.1.im * (2 * x.1.re ^ 2 - x.1.im ^ 2) / ‖x.1‖ ^ 5 := by
    rw [show (fun s : ℝ => deriv (fun t : ℝ => c4One κ c (x + t • fzNoise κ)) s) = _ from
      funext fun s => (hno s).deriv]
    have h1 : HasDerivAt (fun s : ℝ => x.1.re - s * Real.sqrt κ) (-Real.sqrt κ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.sqrt κ)).const_sub x.1.re
    have h0' : (x.1.re - 0 * Real.sqrt κ) ^ 2 + x.1.im ^ 2 = x.1.re ^ 2 + x.1.im ^ 2 := by ring
    have hpos : 0 < x.1.re ^ 2 + x.1.im ^ 2 := by positivity
    have h2 := ((h1.pow 2).add_const (x.1.im ^ 2)).sqrt (by
      simp only [Pi.pow_apply]; rw [h0']; exact hpos.ne')
    have h3 := (h1.const_mul (x.1.im * Real.sqrt κ)).div (h2.pow 3) (by
      simp only [Pi.pow_apply]; rw [h0', hR]; exact (pow_pos hn 3).ne')
    refine h3.deriv.trans ?_
    simp only [Pi.pow_apply]
    rw [h0', hR]
    have hk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt h0.le
    have hn' := hn.ne'
    simp only [zero_mul, sub_zero]
    field_simp
    rw [hk]
    linear_combination (-2 * κ * ‖x.1‖ ^ 2) * hsq
  -- the drift
  have hD1 : deriv (fun s : ℝ => c4One κ c (x + s • farDrift1 x)) 0 =
      -4 * x.1.im * x.1.re ^ 2 / ‖x.1‖ ^ 5 + c4m κ / 2 * x.1.im ^ 2 / ‖x.1‖ ^ 4 := by
    rw [hline]
    have h1 := c4_sine_line x.1 (farDrift1 x).1 hz
    have h2 : HasDerivAt (fun s : ℝ => c4m κ / 8 * (c - (x.2 + s * (farDrift1 x).2)))
        (c4m κ / 8 * -(farDrift1 x).2) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (farDrift1 x).2).const_add x.2).const_sub c
      simpa using this.const_mul (c4m κ / 8)
    refine (h1.add h2).deriv.trans ?_
    have hv1 : (farDrift1 x).1.re = 2 * x.1.re / ‖x.1‖ ^ 2 := by
      simp [farDrift1, Complex.div_re, Complex.sq_norm]
    have hv2 : (farDrift1 x).1.im = -(2 * x.1.im) / ‖x.1‖ ^ 2 := by
      simp [farDrift1, Complex.div_im, Complex.sq_norm, neg_div]
    have hv3 : (farDrift1 x).2 = -4 * x.1.im ^ 2 / ‖x.1‖ ^ 4 := rfl
    have hn' := hn.ne'
    rw [hv1, hv2, hv3]
    field_simp
    linear_combination (-32 : ℝ) * hsq
  unfold dynkinGen
  rw [fderiv_apply_eq_deriv_line (hcd.differentiableAt (by norm_num)),
    iteratedFDeriv_two_eq_deriv_deriv_line hcd, hD1, hD2]
  have hS : sine x.1 / ‖x.1‖ ^ 2 = x.1.im / ‖x.1‖ ^ 3 := by
    unfold sine
    field_simp
  rw [hS]
  have hY : x.1.im ≤ ‖x.1‖ := Complex.im_le_norm _
  have hm1 : c4m κ ≤ 4 - κ := min_le_left _ _
  have hm2 : c4m κ ≤ κ / 2 := min_le_right _ _
  have key : -((4 - κ) * x.1.re ^ 2) - κ / 2 * x.1.im ^ 2 + c4m κ / 2 * (x.1.im * ‖x.1‖) ≤
      -(c4m κ / 2) * ‖x.1‖ ^ 2 := by
    have h1 : x.1.im * ‖x.1‖ ≤ ‖x.1‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hY hn.le
    have h2 := mul_le_mul_of_nonneg_left h1 (half_pos hm).le
    have h3 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg x.1.re)
    have h4' := mul_le_mul_of_nonneg_right hm2 (sq_nonneg x.1.im)
    rw [hsq] at h2 ⊢
    linarith
  have e1 : -4 * x.1.im * x.1.re ^ 2 / ‖x.1‖ ^ 5 + c4m κ / 2 * x.1.im ^ 2 / ‖x.1‖ ^ 4 +
      1 / 2 * (κ * x.1.im * (2 * x.1.re ^ 2 - x.1.im ^ 2) / ‖x.1‖ ^ 5) =
      x.1.im / ‖x.1‖ ^ 5 * (-((4 - κ) * x.1.re ^ 2) - κ / 2 * x.1.im ^ 2 +
        c4m κ / 2 * (x.1.im * ‖x.1‖)) := by
    field_simp
    ring
  have e2 : -(c4m κ / 2) * (x.1.im / ‖x.1‖ ^ 3) =
      x.1.im / ‖x.1‖ ^ 5 * (-(c4m κ / 2) * ‖x.1‖ ^ 2) := by field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key (div_nonneg hx.le (pow_nonneg hn.le 5))

/-- **Two points, the inequality of real numbers.** `Sz`, `Sw` are the sines, `a = |Z|`, `b = |W|`, and `hR` is what
`R ≤ r` gives. -/
theorem c4_real {κ η r Sz Sw a b : ℝ} (h : FarRange κ η) (hr : r ≤ 1 / (32 * farN κ η ^ 3)) (hz : 0 < Sz) (hz1 : Sz ≤ 1)
    (hw : 0 < Sw) (hw1 : Sw ≤ 1) (ha : 0 < a) (hb : 0 < b) (hR : Sz * Sw * (a * b) ≤ r * (a + b) ^ 2) :
    -(c4m κ / 2) * (Sz / a ^ 2) - Sz * (Sw / b ^ 2) + c4Q κ η * (Sz * Sw / (a * b)) +
      c4E κ η r * (-(Sz / a ^ 2 + Sw / b ^ 2) + farN κ η * (Sz * Sw / (a * b))) ≤ 0 := by
  have hp := c4_one_le_farP h
  have hC2 := c4_twelve_le_farC2 h
  have hQ := c4_twentyfour_le_c4Q h
  obtain ⟨h0, h4, _, _, _⟩ := id h
  have hm := c4m_pos h0 h4
  have hQ0 : 0 < c4Q κ η := by linarith
  have hN1 : c4Q κ η ≤ c4N1 κ η := le_max_left _ _
  have hN2 : 2 * c4Q κ η / c4m κ ≤ c4N1 κ η := le_max_right _ _
  have hN0 : 0 < c4N1 κ η := lt_of_lt_of_le hQ0 hN1
  have hN : 0 < farN κ η := by
    have h1 : 0 ≤ farC1 κ := div_nonneg (by norm_num) (by linarith)
    have h2 : 0 < farP κ η * farC2 κ η := mul_pos (by linarith) (by linarith)
    exact mul_pos h0 (pow_pos (by linarith) 2)
  have hr0 : 0 < r := by
    have h1 : 0 < Sz * Sw * (a * b) := mul_pos (mul_pos hz hw) (mul_pos ha hb)
    exact pos_of_mul_pos_left (lt_of_lt_of_le h1 hR) (sq_nonneg _)
  have hrN : r * (32 * farN κ η ^ 3) ≤ 1 := (le_div_iff₀ (by positivity)).1 hr
  set N := farN κ η with hNdef
  set Q := c4Q κ η with hQdef
  set N1 := c4N1 κ η with hN1def
  set m := c4m κ with hmdef
  set A := Sz / a ^ 2 with hA
  set B := Sw / b ^ 2 with hB
  set G := Sz * Sw / (a * b) with hG
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  have hE : c4E κ η r = 2 * Q * N1 * (8 * N1 * Q ^ 2 / m) * r := rfl
  have hE0 : 0 ≤ c4E κ η r := by rw [hE]; positivity
  -- the terms of the second point alone absorb the cross term of `φ φ`
  have hi : N * G ≤ A + B / 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : A < N * G := by linarith
    have h2 : B / 2 < N * G := by linarith
    have h1' : b < N * Sw * a := by
      have e : N * G - A = Sz / (a ^ 2 * b) * (N * Sw * a - b) := by rw [hG, hA]; field_simp
      have := pos_of_mul_pos_right (e ▸ sub_pos.2 h1) (by positivity)
      linarith
    have h2' : a < 2 * N * Sz * b := by
      have e : N * G - B / 2 = Sw / (2 * a * b ^ 2) * (2 * N * Sz * b - a) := by
        rw [hG, hB]; field_simp
      have := pos_of_mul_pos_right (e ▸ sub_pos.2 h2) (by positivity)
      linarith
    have ht0 : 0 ≤ r * N ^ 3 := mul_nonneg hr0.le (pow_nonneg hN.le 3)
    have hfin : 1 < 16 * (r * N ^ 3) → False := fun hh => by
      have e : r * (32 * N ^ 3) = 32 * (r * N ^ 3) := by ring
      linarith
    apply hfin
    rcases le_total a b with hab | hab
    · have h5 : (a + b) ^ 2 ≤ 4 * b ^ 2 :=
        (pow_le_pow_left₀ (by positivity) (by linarith : a + b ≤ 2 * b) 2).trans_eq (by ring)
      have h3 : Sz * Sw * a ≤ 4 * r * b := by
        refine le_of_mul_le_mul_right ?_ hb
        calc Sz * Sw * a * b = Sz * Sw * (a * b) := by ring
          _ ≤ r * (a + b) ^ 2 := hR
          _ ≤ r * (4 * b ^ 2) := mul_le_mul_of_nonneg_left h5 hr0.le
          _ = 4 * r * b * b := by ring
      have h4' : Sz ≤ 4 * r * N := by
        refine le_of_mul_le_mul_right ?_ (mul_pos hw ha)
        calc Sz * (Sw * a) = Sz * Sw * a := by ring
          _ ≤ 4 * r * b := h3
          _ ≤ 4 * r * (N * Sw * a) := mul_le_mul_of_nonneg_left h1'.le (by positivity)
          _ = 4 * r * N * (Sw * a) := by ring
      have h6 : 1 < 2 * N ^ 2 * Sz * Sw := by
        refine lt_of_mul_lt_mul_left ?_ ha.le
        calc a * 1 = a := mul_one a
          _ < 2 * N * Sz * b := h2'
          _ ≤ 2 * N * Sz * (N * Sw * a) := mul_le_mul_of_nonneg_left h1'.le (by positivity)
          _ = a * (2 * N ^ 2 * Sz * Sw) := by ring
      have h7 := mul_le_mul_of_nonneg_left hw1 (by positivity : (0 : ℝ) ≤ 2 * N ^ 2 * Sz)
      have h8 := mul_le_mul_of_nonneg_left h4' (by positivity : (0 : ℝ) ≤ 2 * N ^ 2)
      have e : 2 * N ^ 2 * (4 * r * N) = 8 * (r * N ^ 3) := by ring
      linarith
    · have h5 : (a + b) ^ 2 ≤ 4 * a ^ 2 :=
        (pow_le_pow_left₀ (by positivity) (by linarith : a + b ≤ 2 * a) 2).trans_eq (by ring)
      have h3 : Sz * Sw * b ≤ 4 * r * a := by
        refine le_of_mul_le_mul_right ?_ ha
        calc Sz * Sw * b * a = Sz * Sw * (a * b) := by ring
          _ ≤ r * (a + b) ^ 2 := hR
          _ ≤ r * (4 * a ^ 2) := mul_le_mul_of_nonneg_left h5 hr0.le
          _ = 4 * r * a * a := by ring
      have h4' : Sw ≤ 8 * r * N := by
        refine le_of_mul_le_mul_right ?_ (mul_pos hz hb)
        calc Sw * (Sz * b) = Sz * Sw * b := by ring
          _ ≤ 4 * r * a := h3
          _ ≤ 4 * r * (2 * N * Sz * b) := mul_le_mul_of_nonneg_left h2'.le (by positivity)
          _ = 8 * r * N * (Sz * b) := by ring
      have h6 : 1 < 2 * N ^ 2 * Sw * Sz := by
        refine lt_of_mul_lt_mul_left ?_ hb.le
        calc b * 1 = b := mul_one b
          _ < N * Sw * a := h1'
          _ ≤ N * Sw * (2 * N * Sz * b) := mul_le_mul_of_nonneg_left h2'.le (by positivity)
          _ = b * (2 * N ^ 2 * Sw * Sz) := by ring
      have h7 := mul_le_mul_of_nonneg_left hz1 (by positivity : (0 : ℝ) ≤ 2 * N ^ 2 * Sw)
      have h8 := mul_le_mul_of_nonneg_left h4' (by positivity : (0 : ℝ) ≤ 2 * N ^ 2)
      have e : 2 * N ^ 2 * (8 * r * N) = 16 * (r * N ^ 3) := by ring
      linarith
  -- the cross term of `φ (S + mΛ/8)`
  have hii : -(m / 2) * A - Sz * B + Q * G ≤ c4E κ η r * B / 2 := by
    rcases le_or_gt (-(m / 2) * A - Sz * B + Q * G) 0 with hneg | hpos
    · exact hneg.trans (div_nonneg (mul_nonneg hE0 hB0.le) zero_le_two)
    have h1 : m / 2 * A < Q * G := by
      have := mul_pos hz hB0
      linarith
    have h2 : Sz * B < Q * G := by
      have := mul_pos (half_pos hm) hA0
      linarith
    have h1' : m * b < 2 * Q * Sw * a := by
      have e : Q * G - m / 2 * A = Sz / (2 * a ^ 2 * b) * (2 * Q * Sw * a - m * b) := by
        rw [hG, hA]; field_simp
      have := pos_of_mul_pos_right (e ▸ sub_pos.2 h1) (by positivity)
      linarith
    have h2' : a < Q * b := by
      have e : Q * G - Sz * B = Sz * Sw / (a * b ^ 2) * (Q * b - a) := by
        rw [hG, hB]; field_simp
      have := pos_of_mul_pos_right (e ▸ sub_pos.2 h2) (by positivity)
      linarith
    have hab : a ≤ N1 * b := h2'.le.trans (mul_le_mul_of_nonneg_right hN1 hb.le)
    have hba : b ≤ N1 * a := by
      have h3 : b ≤ 2 * Q / m * a := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        have := mul_le_mul_of_nonneg_left hw1 (by positivity : (0 : ℝ) ≤ 2 * Q * a)
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_right hN2 ha.le)
    have hSS : Sz * Sw ≤ 4 * N1 * r := by
      have h3 : (a + b) ^ 2 ≤ 4 * N1 * (a * b) := by
        have hN11 : 1 ≤ N1 := le_trans (by linarith) hN1
        have h6 := mul_le_mul_of_nonneg_left hab ha.le
        have h7 := mul_le_mul_of_nonneg_left hba hb.le
        have h8 := mul_le_mul_of_nonneg_right hN11 (mul_pos ha hb).le
        linarith
      refine le_of_mul_le_mul_right ?_ (mul_pos ha hb)
      exact (hR.trans (mul_le_mul_of_nonneg_left h3 hr0.le)).trans_eq (by ring)
    have hSz : Sz ≤ 8 * N1 * Q ^ 2 / m * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      refine le_of_mul_le_mul_right ?_ hb
      calc Sz * m * b = Sz * (m * b) := by ring
        _ ≤ Sz * (2 * Q * Sw * a) := mul_le_mul_of_nonneg_left h1'.le hz.le
        _ = 2 * Q * a * (Sz * Sw) := by ring
        _ ≤ 2 * Q * a * (4 * N1 * r) := mul_le_mul_of_nonneg_left hSS (by positivity)
        _ = 8 * Q * N1 * r * a := by ring
        _ ≤ 8 * Q * N1 * r * (Q * b) := mul_le_mul_of_nonneg_left h2'.le (by positivity)
        _ = 8 * N1 * Q ^ 2 * r * b := by ring
    have h3 : Q * G ≤ c4E κ η r * B / 2 := by
      have e : Q * G = Q * Sz * B * (b / a) := by rw [hG, hB]; field_simp
      have h4' : b / a ≤ N1 := (div_le_iff₀ ha).2 hba
      have h5 : Q * Sz * B * (b / a) ≤ Q * (8 * N1 * Q ^ 2 / m * r) * B * N1 := by
        refine mul_le_mul ?_ h4' (div_nonneg hb.le ha.le) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSz hQ0.le) hB0.le
      rw [e, hE]
      refine h5.trans_eq ?_
      ring
    have := mul_pos (half_pos hm) hA0
    have := mul_pos hz hB0
    linarith
  have h5 := mul_le_mul_of_nonneg_left
    (show -(A + B) + N * G ≤ -(B / 2) by linarith) hE0
  linarith

/-! ## The drift for two far points -/

theorem c4_sine_contDiffAt {x : ℂ × ℝ} (hx : 0 < x.1.im) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun y : ℂ × ℝ => sine y.1) x := by
  have h0 : x.1 ≠ 0 := fun e => by simp [e] at hx
  have h1 : ContDiffAt ℝ n (fun y : ℂ × ℝ => y.1) x := contDiffAt_fst
  exact (Complex.imCLM.contDiff.contDiffAt.comp x h1).div (h1.norm ℝ h0) (norm_ne_zero_iff.2 h0)

theorem c4_phi_contDiffAt (κ η : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun y : ℂ × ℝ => farPhi κ η (sine y.1)) x := by
  have hs : 0 < sine x.1 := div_pos hx (norm_pos_iff.2 fun e => by simp [e] at hx)
  have h1 := c4_sine_contDiffAt hx (n := n)
  unfold farPhi
  exact ((contDiffAt_const.add (contDiffAt_const.mul h1)).add
    (contDiffAt_const.mul (h1.rpow_const_of_ne hs.ne')))

/-- A factor `exp(-μ ℓ)` adds `4 μ (Im z)²/|z|⁴` to the drift, as the noise does not move `ℓ`. -/
private theorem c4_gen_exp (κ μ : ℝ) {F : ℂ × ℝ → ℝ} {x : ℂ × ℝ} (hF : ContDiffAt ℝ 2 F x) :
    dynkinGen farDrift1 (fzNoise κ) (fun y => Real.exp (-μ * y.2) * F y) x =
      Real.exp (-μ * x.2) * (dynkinGen farDrift1 (fzNoise κ) F x + 4 * μ * (x.1.im / ‖x.1‖ ^ 2) ^ 2 * F x) := by
  set f : ℂ × ℝ → ℝ := fun y => Real.exp (-μ * y.2) with hf
  have hfd : ContDiffAt ℝ 2 f x := (contDiffAt_const.mul contDiffAt_snd).exp
  have hprod : ContDiffAt ℝ 2 (fun y => f y * F y) x := hfd.mul hF
  have hsnd : HasFDerivAt (fun y : ℂ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) x := hasFDerivAt_snd
  have hfD : HasFDerivAt f (Real.exp (-μ * x.2) • (-μ) • ContinuousLinearMap.snd ℝ ℂ ℝ) x :=
    (hsnd.const_mul (-μ)).exp
  have h1 : fderiv ℝ (fun y => f y * F y) x (farDrift1 x) =
      Real.exp (-μ * x.2) * (fderiv ℝ F x (farDrift1 x) + 4 * μ * (x.1.im / ‖x.1‖ ^ 2) ^ 2 * F x) := by
    have hm : HasFDerivAt (fun y => f y * F y) (f x • fderiv ℝ F x +
        F x • Real.exp (-μ * x.2) • (-μ) • ContinuousLinearMap.snd ℝ ℂ ℝ) x :=
      hfD.mul (hF.differentiableAt two_ne_zero).hasFDerivAt
    rw [hm.fderiv]
    simp only [hf, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, farDrift1]
    ring
  have h2 : iteratedFDeriv ℝ 2 (fun y => f y * F y) x ![fzNoise κ, fzNoise κ] =
      Real.exp (-μ * x.2) * iteratedFDeriv ℝ 2 F x ![fzNoise κ, fzNoise κ] := by
    rw [iteratedFDeriv_two_eq_deriv_deriv_line hprod, iteratedFDeriv_two_eq_deriv_deriv_line hF]
    have e : (fun s : ℝ => f (x + s • fzNoise κ) * F (x + s • fzNoise κ)) =
        fun s : ℝ => Real.exp (-μ * x.2) * F (x + s • fzNoise κ) := by
      funext s
      simp [hf, fzNoise]
    rw [e]
    have e' : deriv (fun s : ℝ => Real.exp (-μ * x.2) * F (x + s • fzNoise κ)) =
        fun s => Real.exp (-μ * x.2) * deriv (fun s : ℝ => F (x + s • fzNoise κ)) s := by
      funext s
      exact deriv_const_mul_field _
    rw [e', deriv_const_mul_field]
  unfold dynkinGen
  rw [h1, h2]
  ring

private theorem c4_gen_add (b : ℂ × ℝ → ℂ × ℝ) (e : ℂ × ℝ) {G K : ℂ × ℝ → ℝ} {x : ℂ × ℝ} (hG : ContDiffAt ℝ 2 G x)
    (hK : ContDiffAt ℝ 2 K x) (c : ℝ) :
    dynkinGen b e (fun y => G y + c * K y) x = dynkinGen b e G x + c * dynkinGen b e K x := by
  have hcK : ContDiffAt ℝ 2 (fun y => c * K y) x := contDiffAt_const.mul hK
  have h1 : fderiv ℝ (fun y => G y + c * K y) x = fderiv ℝ G x + c • fderiv ℝ K x := by
    have := (hG.differentiableAt two_ne_zero).hasFDerivAt.add
      ((hK.differentiableAt two_ne_zero).hasFDerivAt.const_mul c)
    exact this.fderiv
  have h2 : iteratedFDeriv ℝ 2 (fun y => G y + c * K y) x =
      iteratedFDeriv ℝ 2 G x + c • iteratedFDeriv ℝ 2 K x := by
    have h3 := iteratedFDeriv_add_apply (i := 2) (x := x) hG hcK
    have h4 := iteratedFDeriv_const_smul_apply (i := 2) (x := x) (a := c) hK
    simp only [Pi.add_def, Pi.smul_def, smul_eq_mul] at h3 h4
    rw [h3, h4]
  unfold dynkinGen
  rw [h1, h2]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The derivative of `φ(S)` in the direction of the noise: a factor `φ'(S) ∈ [0, Cp]` times the one of `S`. -/
private theorem c4_noise_phi {κ η : ℝ} (h : FarRange κ η) {x : ℂ × ℝ} (hx : 0 < x.1.im) (hS1 : sine x.1 ≤ 1) :
    ∃ p, 0 ≤ p ∧ p ≤ c4Cp κ η ∧ fderiv ℝ (fun y : ℂ × ℝ => farPhi κ η (sine y.1)) x (fzNoise κ) =
      p * fderiv ℝ (fun y : ℂ × ℝ => sine y.1) x (fzNoise κ) := by
  have hs : 0 < sine x.1 := div_pos hx (norm_pos_iff.2 fun e => by simp [e] at hx)
  have hP := c4_one_le_farP h
  have hC1 : 0 < farC1 κ := div_pos (by norm_num) (by linarith [h.2.1])
  have hC2 := c4_twelve_le_farC2 h
  have hd : HasDerivAt (farPhi κ η) (farC1 κ + farC2 κ η * (farP κ η * sine x.1 ^ (farP κ η - 1))) (sine x.1) := by
    have h1 := ((hasDerivAt_id (sine x.1)).const_mul (farC1 κ)).const_add 1
    have h2 := ((Real.hasDerivAt_rpow_const (p := farP κ η) (Or.inl hs.ne'))).const_mul (farC2 κ η)
    have := h1.add h2
    rw [mul_one] at this
    exact this
  have hr0 : 0 ≤ sine x.1 ^ (farP κ η - 1) := Real.rpow_nonneg hs.le _
  have hr1 : sine x.1 ^ (farP κ η - 1) ≤ 1 := Real.rpow_le_one hs.le hS1 (by linarith)
  refine ⟨farC1 κ + farC2 κ η * (farP κ η * sine x.1 ^ (farP κ η - 1)), ?_, ?_, ?_⟩
  · have : 0 ≤ farP κ η * sine x.1 ^ (farP κ η - 1) := mul_nonneg (by linarith) hr0
    linarith [mul_nonneg (by linarith : 0 ≤ farC2 κ η) this]
  · have h1 : farP κ η * sine x.1 ^ (farP κ η - 1) ≤ farP κ η := by
      simpa using mul_le_mul_of_nonneg_left hr1 (by linarith : 0 ≤ farP κ η)
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ farC2 κ η)
    unfold c4Cp
    nlinarith
  · have hS : DifferentiableAt ℝ (fun y : ℂ × ℝ => sine y.1) x :=
      (c4_sine_contDiffAt hx (n := 2)).differentiableAt two_ne_zero
    have := hd.comp_hasFDerivAt x hS.hasFDerivAt
    simp only [Function.comp_def] at this
    rw [this.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- **Two points, the drift is at most zero** where `R ≤ r` and `Λ_z ≥ 0`. -/
theorem gen_c4K_nonpos {κ η r : ℝ} (h : FarRange κ η) (hr : r ≤ 1 / (32 * farN κ η ^ 3)) (c : ℝ) {x : E2} (hx : x ∈ fzO2)
    (hR : pairR x.1.1 x.2.1 ≤ r) (hc : x.1.2 ≤ c) : dynkinGen farDrift (fzNoise2 κ) (c4K κ η r c) x ≤ 0 := by
  obtain ⟨h0, h4, hη, hηl, _⟩ := id h
  obtain ⟨⟨hz, hw⟩, hne⟩ : (0 < x.1.1.im ∧ 0 < x.2.1.im) ∧ x.1.1 ≠ x.2.1 := by
    have hx' := hx
    unfold fzO2 at hx'
    exact ⟨⟨hx'.1, hx'.2.1⟩, hx'.2.2⟩
  have hz0 : 0 < ‖x.1.1‖ := norm_pos_iff.2 fun e => by simp [e] at hz
  have hw0 : 0 < ‖x.2.1‖ := norm_pos_iff.2 fun e => by simp [e] at hw
  set a := ‖x.1.1‖ with ha
  set b := ‖x.2.1‖ with hb
  set S := sine x.1.1 with hSdef
  set S' := sine x.2.1 with hS'def
  have hS0 : 0 < S := div_pos hz hz0
  have hS'0 : 0 < S' := div_pos hw hw0
  have hS1 : S ≤ 1 := by
    rw [hSdef]; unfold sine
    rw [div_le_one hz0]; exact Complex.im_le_norm _
  have hS'1 : S' ≤ 1 := by
    rw [hS'def]; unfold sine
    rw [div_le_one hw0]; exact Complex.im_le_norm _
  -- the constants
  have hm0 : 0 < c4m κ := c4m_pos h0 h4
  have hC1 : 0 < farC1 κ := div_pos (by norm_num) (by linarith)
  have hC2 := c4_twelve_le_farC2 h
  have hP := c4_one_le_farP h
  have hCp : 0 ≤ c4Cp κ η := by
    unfold c4Cp
    nlinarith
  have hQ : 0 ≤ c4Q κ η := mul_nonneg h0.le hCp
  have hr0 : 0 ≤ r := le_trans (by
    unfold pairR
    exact div_nonneg (mul_nonneg hz.le hw.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hR
  have hE : 0 ≤ c4E κ η r := by
    have h1 : 0 ≤ c4N1 κ η := le_trans hQ (le_max_left _ _)
    unfold c4E
    have : 0 ≤ 8 * c4N1 κ η * c4Q κ η ^ 2 / c4m κ := div_nonneg (by positivity) hm0.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h1) this) hr0
  -- the two factors
  set μ := 1 - κ / 8 - η with hμ
  set E := c4E κ η r with hEdef
  set φ : ℂ × ℝ → ℝ := fun y => farPhi κ η (sine y.1) with hφ
  set G : ℂ × ℝ → ℝ := fun y => c4One κ c y + E * φ y with hG
  set H : ℂ × ℝ → ℝ := fun y => Real.exp (-μ * y.2) * φ y with hH
  have hK : c4K κ η r c = fun y : E2 => G y.1 * H y.2 := by
    funext y
    simp only [c4K, hG, hH, hφ, ← hμ, ← hEdef]
    ring
  have hφd : ∀ y : ℂ × ℝ, 0 < y.1.im → ContDiffAt ℝ 2 φ y := fun y hy => c4_phi_contDiffAt κ η hy
  have h1d : ContDiffAt ℝ 2 (c4One κ c) x.1 := by
    unfold c4One
    exact (c4_sine_contDiffAt hz).add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd))
  have hGd : ContDiffAt ℝ 2 G x.1 := h1d.add (contDiffAt_const.mul (hφd _ hz))
  have hHd : ContDiffAt ℝ 2 H x.2 := ((contDiffAt_const.mul contDiffAt_snd).exp).mul (hφd _ hw)
  rw [hK, gen_mul κ hGd hHd]
  set e := Real.exp (-μ * x.2.2) with he
  have he0 : 0 < e := Real.exp_pos _
  have hφ1 : ∀ T : ℝ, 0 < T → 1 ≤ farPhi κ η T := fun T hT => by
    unfold farPhi
    have := mul_nonneg hC1.le hT.le
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ farC2 κ η) (Real.rpow_nonneg hT.le (farP κ η))
    linarith
  -- the drift of the second factor
  have hLH : dynkinGen farDrift1 (fzNoise κ) H x.2 ≤ -(e * (S' / b ^ 2)) := gen_phi_le h hw
  -- the drift of the first factor
  have hLφ : dynkinGen farDrift1 (fzNoise κ) φ x.1 ≤ -(S / a ^ 2) := by
    have h1 := gen_phi_le h (x := x.1) hz
    rw [show (1 - κ / 8 - η) = μ from hμ.symm, c4_gen_exp κ μ (hφd _ hz)] at h1
    have h2 := le_of_mul_le_mul_left (h1.trans_eq (mul_neg _ _).symm) (Real.exp_pos _)
    have h3 : 0 ≤ 4 * μ * (x.1.1.im / ‖x.1.1‖ ^ 2) ^ 2 * φ x.1 := by
      have : 0 ≤ μ := by rw [hμ]; linarith
      have : 0 ≤ φ x.1 := le_trans zero_le_one (hφ1 _ hS0)
      positivity
    linarith
  have hLG : dynkinGen farDrift1 (fzNoise κ) G x.1 ≤ -(c4m κ / 2) * (S / a ^ 2) - E * (S / a ^ 2) := by
    rw [hG, c4_gen_add _ _ h1d (hφd _ hz)]
    have h1 := gen_c4One_le h0 h4 c (x := x.1) hz
    have h2 := mul_le_mul_of_nonneg_left hLφ hE
    linarith
  -- the noise
  obtain ⟨p, hp0, hpC, hp⟩ := c4_noise_phi h (x := x.1) hz hS1
  obtain ⟨q, hq0, hqC, hq⟩ := c4_noise_phi h (x := x.2) hw hS'1
  have hn : ∀ y : ℂ × ℝ, 0 < y.1.im →
      |fderiv ℝ (fun y : ℂ × ℝ => sine y.1) y (fzNoise κ)| ≤ Real.sqrt κ * (sine y.1 / ‖y.1‖) := by
    intro y hy
    have hy0 : 0 < ‖y.1‖ := norm_pos_iff.2 fun e => by simp [e] at hy
    have h2 : sine y.1 / ‖y.1‖ = ‖y.1‖ * y.1.im / ‖y.1‖ ^ 3 := by
      unfold sine
      field_simp
    rw [noise_sine κ hy, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_mul, abs_of_pos hy,
      abs_of_pos (pow_pos hy0 3), h2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) hy.le)
      (pow_nonneg hy0.le 3)
  set n := fderiv ℝ (fun y : ℂ × ℝ => sine y.1) x.1 (fzNoise κ) with hndef
  set n' := fderiv ℝ (fun y : ℂ × ℝ => sine y.1) x.2 (fzNoise κ) with hn'def
  have hDG : fderiv ℝ G x.1 (fzNoise κ) = (1 + E * p) * n := by
    have hsd : HasFDerivAt (fun y : ℂ × ℝ => sine y.1) (fderiv ℝ (fun y : ℂ × ℝ => sine y.1) x.1) x.1 :=
      ((c4_sine_contDiffAt hz (n := 2)).differentiableAt two_ne_zero).hasFDerivAt
    have h1 : HasFDerivAt (c4One κ c) (fderiv ℝ (fun y : ℂ × ℝ => sine y.1) x.1 +
        (c4m κ / 8) • -(ContinuousLinearMap.snd ℝ ℂ ℝ)) x.1 := by
      unfold c4One
      exact hsd.add ((hasFDerivAt_snd.const_sub c).const_mul (c4m κ / 8))
    have h2 : HasFDerivAt φ (fderiv ℝ φ x.1) x.1 := ((hφd _ hz).differentiableAt two_ne_zero).hasFDerivAt
    have h3 : HasFDerivAt G (fderiv ℝ (fun y : ℂ × ℝ => sine y.1) x.1 +
        (c4m κ / 8) • -(ContinuousLinearMap.snd ℝ ℂ ℝ) + E • fderiv ℝ φ x.1) x.1 := h1.add (h2.const_mul E)
    rw [h3.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, neg_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hφ, hp, show (fzNoise κ).2 = 0 from rfl]
    ring
  have hDH : fderiv ℝ H x.2 (fzNoise κ) = e * (q * n') := by
    have hsnd : HasFDerivAt (fun y : ℂ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) x.2 := hasFDerivAt_snd
    have h1 := (hsnd.const_mul (-μ)).exp
    have h2 : HasFDerivAt φ (fderiv ℝ φ x.2) x.2 := ((hφd _ hw).differentiableAt two_ne_zero).hasFDerivAt
    have h3 : HasFDerivAt H (Real.exp (-μ * x.2.2) • fderiv ℝ φ x.2 +
        φ x.2 • Real.exp (-μ * x.2.2) • (-μ) • ContinuousLinearMap.snd ℝ ℂ ℝ) x.2 := h1.mul h2
    rw [h3.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hφ, hq, show (fzNoise κ).2 = 0 from rfl]
    ring
  have hcross : fderiv ℝ G x.1 (fzNoise κ) * fderiv ℝ H x.2 (fzNoise κ) ≤
      e * ((1 + E * c4Cp κ η) * c4Cp κ η * κ * (S * S' / (a * b))) := by
    rw [hDG, hDH]
    have h1 : |n| ≤ Real.sqrt κ * (S / a) := hn x.1 hz
    have h2 : |n'| ≤ Real.sqrt κ * (S' / b) := hn x.2 hw
    have h3 : n * n' ≤ κ * (S * S' / (a * b)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm, Real.mul_self_sqrt h0.le, div_mul_div_comm]
    have h4 : (1 + E * p) * q ≤ (1 + E * c4Cp κ η) * c4Cp κ η :=
      mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hpC hE]) hqC hq0 (by positivity)
    have h5 : 0 ≤ (1 + E * p) * q := mul_nonneg (by linarith [mul_nonneg hE hp0]) hq0
    calc (1 + E * p) * n * (e * (q * n')) = e * ((1 + E * p) * q * (n * n')) := by ring
      _ ≤ e * ((1 + E * p) * q * (κ * (S * S' / (a * b)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h5) he0.le
      _ ≤ e * ((1 + E * c4Cp κ η) * c4Cp κ η * (κ * (S * S' / (a * b)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) he0.le
      _ = _ := by ring
  -- put together
  have hGv : G x.1 = S + c4m κ / 8 * (c - x.1.2) + E * farPhi κ η S := rfl
  have hHv : H x.2 = e * farPhi κ η S' := rfl
  have hLam : 0 ≤ c4m κ / 8 * (c - x.1.2) := mul_nonneg (by linarith) (by linarith)
  have hG0 : 0 ≤ G x.1 := by
    rw [hGv]
    have := mul_nonneg hE (le_trans zero_le_one (hφ1 _ hS0))
    linarith
  have hA : 0 ≤ S / a ^ 2 := by positivity
  have hB : 0 ≤ S' / b ^ 2 := by positivity
  have hm2 : 0 ≤ c4m κ / 2 := by linarith
  have t1 : dynkinGen farDrift1 (fzNoise κ) G x.1 * H x.2 ≤
      e * (-(c4m κ / 2) * (S / a ^ 2) - E * (S / a ^ 2)) := by
    have h1 : -(c4m κ / 2) * (S / a ^ 2) - E * (S / a ^ 2) ≤ 0 := by
      linarith [mul_nonneg hm2 hA, mul_nonneg hE hA]
    have h2 : e * 1 ≤ H x.2 := by
      rw [hHv]
      exact mul_le_mul_of_nonneg_left (hφ1 _ hS'0) he0.le
    have h3 : 0 ≤ H x.2 := le_trans (by positivity) h2
    refine (mul_le_mul_of_nonneg_right hLG h3).trans ?_
    have := mul_le_mul_of_nonpos_left h2 h1
    linarith
  have t2 : G x.1 * dynkinGen farDrift1 (fzNoise κ) H x.2 ≤
      e * (-S * (S' / b ^ 2) - E * (S' / b ^ 2)) := by
    refine (mul_le_mul_of_nonneg_left hLH hG0).trans ?_
    have h1 : S + E ≤ G x.1 := by
      rw [hGv]
      have := mul_le_mul_of_nonneg_left (hφ1 _ hS0) hE
      linarith
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg he0.le hB)
    nlinarith
  have hRab : S * S' * (a * b) ≤ r * (a + b) ^ 2 := by
    have h1 : S * S' * (a * b) = x.1.1.im * x.2.1.im := by
      rw [hSdef, hS'def]
      unfold sine
      rw [← ha, ← hb]
      field_simp
    have h2 : 0 < ‖x.1.1 - x.2.1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h3 : 0 < ‖x.1.1 - conj x.2.1‖ := norm_pos_iff.2 fun e => by
      have := congrArg Complex.im e
      simp at this
      linarith
    have h4 : x.1.1.im * x.2.1.im ≤ r * (‖x.1.1 - x.2.1‖ * ‖x.1.1 - conj x.2.1‖) := by
      unfold pairR at hR
      rwa [div_le_iff₀ (mul_pos h2 h3)] at hR
    have h5 : ‖x.1.1 - x.2.1‖ ≤ a + b := norm_sub_le _ _
    have h6 : ‖x.1.1 - conj x.2.1‖ ≤ a + b := (norm_sub_le _ _).trans_eq (by rw [Complex.norm_conj])
    rw [h1, sq]
    exact h4.trans (mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 h3.le (by positivity)) hr0)
  have key := c4_real h hr hS0 hS1 hS'0 hS'1 hz0 hw0 hRab
  rw [← hEdef] at key
  have hN : farN κ η = κ * c4Cp κ η ^ 2 := rfl
  have hQv : c4Q κ η = κ * c4Cp κ η := rfl
  rw [hN, hQv] at key
  have := mul_nonpos_of_nonneg_of_nonpos he0.le key
  linear_combination t1 + t2 + hcross + this

/-! ## The fall of the distance -/

private theorem c4_im_cayley {a v : ℂ} (ha : 0 < a.im) (hv : 0 < v.im) :
    ‖(v - a) / (v - conj a)‖ < 1 := by
  have h1 : v - conj a ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp at this
    linarith
  rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith [mul_pos ha hv]

private theorem c4_im_cayleyInv {b ζ : ℂ} (hb : 0 < b.im) (hζ : ‖ζ‖ < 1) :
    0 < ((b - ζ * conj b) / (1 - ζ)).im := by
  have h1 : 1 - ζ ≠ 0 := fun e => by
    rw [← sub_eq_zero.1 e] at hζ
    simp at hζ
  have h2 : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
    have := pow_lt_one₀ (norm_nonneg ζ) hζ two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have e : ((b - ζ * conj b) / (1 - ζ)).im = b.im * (1 - (ζ.re ^ 2 + ζ.im ^ 2)) / Complex.normSq (1 - ζ) := by
    rw [Complex.div_im, div_sub_div_same]
    congr 1
    simp
    ring
  rw [e]
  exact div_pos (mul_pos hb (by linarith)) (Complex.normSq_pos.2 h1)

private theorem c4_cayleyInv_cayley {b ζ : ℂ} (hb : 0 < b.im) (hζ : ‖ζ‖ < 1) :
    ((b - ζ * conj b) / (1 - ζ) - b) / ((b - ζ * conj b) / (1 - ζ) - conj b) = ζ := by
  have h1 : 1 - ζ ≠ 0 := fun e => by
    rw [← sub_eq_zero.1 e] at hζ
    simp at hζ
  have h2 : b - conj b ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp at this
    linarith
  have e1 : (b - ζ * conj b) / (1 - ζ) - b = ζ * (b - conj b) / (1 - ζ) := by
    field_simp
    ring
  have e2 : (b - ζ * conj b) / (1 - ζ) - conj b = (b - conj b) / (1 - ζ) := by
    field_simp
    ring
  rw [e1, e2, div_div_div_cancel_right₀ h1, mul_div_assoc, div_self h2, mul_one]

private theorem c4_norm_sub_conj {a : ℂ} (ha : 0 < a.im) : ‖a - conj a‖ = 2 * a.im := by
  rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **A univalent self-map of the disc which fixes `0` and omits `β`.** -/
theorem norm_deriv_le_of_omitted {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1))
    (hm : MapsTo φ (ball 0 1) (ball 0 1)) (h0 : φ 0 = 0) {β : ℂ} (hβ : ‖β‖ < 1) (hβφ : β ∉ φ '' ball 0 1) :
    ‖deriv φ 0‖ ≤ 4 * ‖β‖ / (1 + ‖β‖) ^ 2 := by
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hβ0 : β ≠ 0 := fun e => hβφ ⟨0, h0D, h0.trans e.symm⟩
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ0
  set u : ℂ := conj β / (‖β‖ : ℂ) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hb.ne']
  have huβ : u * β = (‖β‖ : ℂ) := by
    have hb' : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    rw [hu, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hb', mul_one]
  set k : ℂ → ℂ := fun w => w / (1 + u * w) ^ 2 with hk
  have hne : ∀ w ∈ ball (0 : ℂ) 1, 1 + u * w ≠ 0 := by
    intro w hw e
    have h1 : ‖u * w‖ = 1 := by
      rw [show u * w = -1 by linear_combination e, norm_neg, norm_one]
    rw [norm_mul, hu1, one_mul] at h1
    exact (mem_ball_zero_iff.1 hw).ne h1
  have hki : InjOn k (ball 0 1) := by
    intro v hv w hw e
    have e' : v * (1 + u * w) ^ 2 = w * (1 + u * v) ^ 2 := by
      rwa [hk, div_eq_div_iff (pow_ne_zero 2 (hne v hv)) (pow_ne_zero 2 (hne w hw))] at e
    have h1 : (v - w) * (1 - u ^ 2 * v * w) = 0 := by linear_combination e'
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact sub_eq_zero.1 h2
    · have h3 : ‖u ^ 2 * v * w‖ = 1 := by
        rw [← sub_eq_zero.1 h2, norm_one]
      rw [norm_mul, norm_mul, norm_pow, hu1, one_pow, one_mul] at h3
      have := mul_lt_mul'' (mem_ball_zero_iff.1 hv) (mem_ball_zero_iff.1 hw) (norm_nonneg v) (norm_nonneg w)
      rw [h3, one_mul] at this
      exact absurd this (lt_irrefl _)
  have hkd : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ k w := fun w hw =>
    differentiableAt_id.div (((differentiableAt_id.const_mul u).const_add 1).pow 2) (pow_ne_zero 2 (hne w hw))
  have hfd : DifferentiableOn ℂ (k ∘ φ) (ball 0 1) := fun z hz =>
    ((hkd _ (hm hz)).comp z (hd.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
  have hfi : InjOn (k ∘ φ) (ball 0 1) := hki.comp hi hm
  have hk0 : HasDerivAt k 1 0 := by
    have h1 := (((hasDerivAt_id (0 : ℂ)).const_mul u).const_add 1).pow 2
    have h2 := (hasDerivAt_id (0 : ℂ)).div h1 (by simp)
    refine h2.congr_deriv ?_
    simp
  have hfd0 : deriv (k ∘ φ) 0 = deriv φ 0 := by
    have h1 := (hd.differentiableAt (isOpen_ball.mem_nhds h0D)).hasDerivAt
    have h2 : HasDerivAt k 1 (φ 0) := h0.symm ▸ hk0
    rw [(h2.comp 0 h1).deriv, one_mul]
  have hβD : β ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hβ
  have hnot : k β ∉ (k ∘ φ) '' ball 0 1 := by
    rintro ⟨z, hz, e⟩
    exact hβφ ⟨z, hz, hki (hm hz) hβD e⟩
  have hf0 : (k ∘ φ) 0 = 0 := by simp [hk, h0]
  have hsub := IGBlueprint.Lib.KoebeAreaBound.ball_subset_image_quarter hfd hfi
  rw [hf0, hfd0] at hsub
  have h1 : ‖deriv φ 0‖ / 4 ≤ ‖k β‖ :=
    le_of_not_gt fun h => hnot (hsub (mem_ball_zero_iff.2 h))
  have h2 : ‖k β‖ = ‖β‖ / (1 + ‖β‖) ^ 2 := by
    have e : (1 : ℂ) + (‖β‖ : ℂ) = ((1 + ‖β‖ : ℝ) : ℂ) := by push_cast; ring
    rw [hk]
    simp only [norm_div, norm_pow, huβ]
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2] at h1
  rw [mul_div_assoc]
  linarith

/-- Schwarz: the pseudo-hyperbolic distance of the images at time `T` is at most `dist β z / d`. -/
private theorem c4_schwarz {U : ℝ → ℝ} (hU : Continuous U) {T : ℝ} (hT : 0 ≤ T) {a : ℂ} (ha : 0 < a.im)
    {ψ : ℂ → ℂ} {z β : ℂ} {d : ℝ} (hψ : DifferentiableOn ℂ ψ (ball z d))
    (hmaps : MapsTo ψ (ball z d) (H \ fwdHull U T)) (hz : fwdMap U T (ψ z) = a) (hβ : β ∈ ball z d) :
    ‖(fwdMap U T (ψ β) - a) / (fwdMap U T (ψ β) - conj a)‖ ≤ dist β z / d := by
  set g : ℂ → ℂ := fun v => (fwdMap U T (ψ v) - a) / (fwdMap U T (ψ v) - conj a) with hg
  have hne : ∀ v ∈ ball z d, fwdMap U T (ψ v) - conj a ≠ 0 := fun v hv e => by
    have h1 : 0 < (fwdMap U T (ψ v)).im := FwdHolo.mapsTo_fwdMap hU hT (hmaps hv)
    have := congrArg Complex.im e
    simp at this
    linarith
  have hgd : DifferentiableOn ℂ g (ball z d) := by
    intro v hv
    have h1 := (FwdHolo.hasDerivAt_fwdMap hU hT (hmaps hv)).differentiableAt
    have h2 := hψ.differentiableAt (isOpen_ball.mem_nhds hv)
    have h3 : DifferentiableAt ℂ (fun u => fwdMap U T (ψ u)) v := h1.comp v h2
    exact ((h3.sub_const a).div (h3.sub_const (conj a)) (hne v hv)).differentiableWithinAt
  have hgz : g z = 0 := by simp only [hg, hz, sub_self, zero_div]
  have hgm : MapsTo g (ball z d) (closedBall (g z) 1) := fun v hv => by
    rw [hgz, mem_closedBall_zero_iff]
    exact (c4_im_cayley ha (FwdHolo.mapsTo_fwdMap hU hT (hmaps hv))).le
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hgm hβ
  rw [hgz, dist_zero_right, one_div_mul_eq_div] at h1
  exact h1

/-- The common part of the two lemmas below: a point of `H \ K_T` which is swallowed by the time `t` and lies at
pseudo-hyperbolic distance at most `1 - x` from `z`, seen at time `T`, makes `fwdLogCR` of `z` fall by `x²/4`. -/
private theorem c4_fall {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0) {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t)
    {z : ℂ} (hz : 0 < z.im) (hzt : z ∉ fwdHull U t) {x : ℝ} (hx : 0 ≤ x)
    (hex : 0 < x → ∃ w ∈ H \ fwdHull U T, w ∈ fwdHull U t ∧
      ‖(fwdMap U T w - fwdMap U T z) / (fwdMap U T w - conj (fwdMap U T z))‖ ≤ 1 - x) :
    FwdClock.fwdLogCR U t z ≤ FwdClock.fwdLogCR U T z - x ^ 2 / 4 := by
  have ht : 0 ≤ t := hT.trans hTt
  have hzT : z ∈ H \ fwdHull U T := ⟨hz, fun h => hzt ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hTt)⟩⟩
  have hzH : z ∈ H \ fwdHull U t := ⟨hz, hzt⟩
  have hsub : H \ fwdHull U t ⊆ H \ fwdHull U T := fun v hv =>
    ⟨hv.1, fun h => hv.2 ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hTt)⟩⟩
  set a := fwdMap U T z with ha
  set b := fwdMap U t z with hb
  have haim : 0 < a.im := FwdHolo.mapsTo_fwdMap hU hT hzT
  have hbim : 0 < b.im := FwdHolo.mapsTo_fwdMap hU ht hzH
  set g : ℂ → ℂ := fun v => (fwdMap U T v - a) / (fwdMap U T v - conj a) with hg
  set h : ℂ → ℂ := fun ζ => fwdMapInv U t ((b - ζ * conj b) / (1 - ζ)) with hh
  set φ : ℂ → ℂ := fun ζ => g (h ζ) with hφ
  have hne : ∀ v : ℂ, 0 < v.im → v - conj a ≠ 0 := fun v hv e => by
    have := congrArg Complex.im e
    simp at this
    linarith
  have hC : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < ((b - ζ * conj b) / (1 - ζ)).im := fun ζ hζ =>
    c4_im_cayleyInv hbim (mem_ball_zero_iff.1 hζ)
  have h1ne : ∀ ζ ∈ ball (0 : ℂ) 1, 1 - ζ ≠ 0 := fun ζ hζ e => by
    have := mem_ball_zero_iff.1 hζ
    rw [← sub_eq_zero.1 e] at this
    simp at this
  have hhm : ∀ ζ ∈ ball (0 : ℂ) 1, h ζ ∈ H \ fwdHull U t := fun ζ hζ =>
    RS.fwdMapInv_mem_compl_fwdHull hU hU0 ht (hC ζ hζ)
  have hgm : ∀ v ∈ H \ fwdHull U T, g v ∈ ball (0 : ℂ) 1 := fun v hv =>
    mem_ball_zero_iff.2 (c4_im_cayley haim (FwdHolo.mapsTo_fwdMap hU hT hv))
  have hgi : InjOn g (H \ fwdHull U T) := by
    intro v hv w' hw' e
    have hv1 := hne _ (FwdHolo.mapsTo_fwdMap hU hT hv)
    have hw1 := hne _ (FwdHolo.mapsTo_fwdMap hU hT hw')
    have h2 : a - conj a ≠ 0 := hne a haim
    have e' := (div_eq_div_iff hv1 hw1).1 e
    have h3 : (a - conj a) * (fwdMap U T v - fwdMap U T w') = 0 := by linear_combination e'
    exact FwdHolo.injOn_fwdMap hU hT hv hw' (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h2))
  have hhi : InjOn h (ball 0 1) := by
    intro ζ hζ ξ hξ e
    have e' := congrArg (fwdMap U t) e
    rw [hh] at e'
    simp only [RS.fwdMap_fwdMapInv hU hU0 ht (show _ ∈ H from hC ζ hζ),
      RS.fwdMap_fwdMapInv hU hU0 ht (show _ ∈ H from hC ξ hξ)] at e'
    have := congrArg (fun v => (v - b) / (v - conj b)) e'
    simpa only [c4_cayleyInv_cayley hbim (mem_ball_zero_iff.1 hζ),
      c4_cayleyInv_cayley hbim (mem_ball_zero_iff.1 hξ)] using this
  have hφm : MapsTo φ (ball 0 1) (ball 0 1) := fun ζ hζ => hgm _ (hsub (hhm ζ hζ))
  have hφi : InjOn φ (ball 0 1) := hgi.comp hhi fun ζ hζ => hsub (hhm ζ hζ)
  have hH : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
  have hinvd : ∀ v : ℂ, 0 < v.im → DifferentiableAt ℂ (fwdMapInv U t) v := fun v hv =>
    (RS.differentiableOn_fwdMapInv hU hU0 ht).differentiableAt (hH.mem_nhds hv)
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro ζ hζ
    have h1 : DifferentiableAt ℂ (fun ξ => (b - ξ * conj b) / (1 - ξ)) ζ :=
      ((differentiableAt_id.mul_const _).const_sub b).div (differentiableAt_id.const_sub 1) (h1ne ζ hζ)
    have h2 : DifferentiableAt ℂ h ζ := DifferentiableAt.comp (g := fwdMapInv U t)
      (f := fun ξ => (b - ξ * conj b) / (1 - ξ)) ζ (hinvd _ (hC ζ hζ)) h1
    have hv := hsub (hhm ζ hζ)
    have h3 := (FwdHolo.hasDerivAt_fwdMap hU hT hv).differentiableAt
    have h4 : DifferentiableAt ℂ g (h ζ) :=
      (h3.sub_const a).div (h3.sub_const (conj a)) (hne _ (FwdHolo.mapsTo_fwdMap hU hT hv))
    exact (h4.comp ζ h2).differentiableWithinAt
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hC0 : (b - 0 * conj b) / (1 - 0) = b := by simp
  have hh0 : h 0 = z := by
    simp only [hh, hC0]
    exact RS.fwdMapInv_fwdMap hU hU0 ht hzH
  have hga : g z = 0 := by simp only [hg, ← ha, sub_self, zero_div]
  have hφ0 : φ 0 = 0 := by simp only [hφ, hh0, hga]
  -- the derivative at `0`
  have d1 : HasDerivAt (fun ξ : ℂ => (b - ξ * conj b) / (1 - ξ)) (b - conj b) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).mul_const (conj b)).const_sub b).div
      ((hasDerivAt_id (0 : ℂ)).const_sub 1) (by simp)
    refine this.congr_deriv ?_
    simp
    ring
  have d2 : HasDerivAt (fwdMapInv U t) (deriv (fwdMapInv U t) b) b := (hinvd b hbim).hasDerivAt
  have hzb : fwdMapInv U t b = z := RS.fwdMapInv_fwdMap hU hU0 ht hzH
  have hinv : Complex.exp (logDerivFwd U t z) * deriv (fwdMapInv U t) b = 1 := by
    have h1 : HasDerivAt (fwdMap U t) (Complex.exp (logDerivFwd U t z)) (fwdMapInv U t b) :=
      hzb.symm ▸ FwdHolo.hasDerivAt_fwdMap hU ht hzH
    have h2 := h1.comp b d2
    have h3 : HasDerivAt (fwdMap U t ∘ fwdMapInv U t) 1 b :=
      (hasDerivAt_id b).congr_of_eventuallyEq <| by
        filter_upwards [hH.mem_nhds hbim] with v hv
        exact RS.fwdMap_fwdMapInv hU hU0 ht hv
    exact h2.unique h3
  have d3 : HasDerivAt (fwdMap U T) (Complex.exp (logDerivFwd U T z)) z := FwdHolo.hasDerivAt_fwdMap hU hT hzT
  have d4 : HasDerivAt g (Complex.exp (logDerivFwd U T z) / (a - conj a)) z := by
    have h2 : a - conj a ≠ 0 := hne a haim
    have := (d3.sub_const a).div (d3.sub_const (conj a)) h2
    refine this.congr_deriv ?_
    rw [← ha, sub_self, zero_mul, sub_zero]
    field_simp
  have dh : HasDerivAt h (deriv (fwdMapInv U t) b * (b - conj b)) 0 := by
    have d2' : HasDerivAt (fwdMapInv U t) (deriv (fwdMapInv U t) b) ((b - 0 * conj b) / (1 - 0)) :=
      hC0.symm ▸ d2
    exact d2'.comp 0 d1
  have dφ : HasDerivAt φ (Complex.exp (logDerivFwd U T z) / (a - conj a) *
      (deriv (fwdMapInv U t) b * (b - conj b))) 0 := by
    have d4' : HasDerivAt g (Complex.exp (logDerivFwd U T z) / (a - conj a)) (h 0) := hh0.symm ▸ d4
    exact d4'.comp 0 dh
  have hnorm : ‖deriv φ 0‖ = Real.exp (FwdClock.fwdLogCR U t z - FwdClock.fwdLogCR U T z) := by
    have h2 : ‖deriv (fwdMapInv U t) b‖ = (Real.exp (logDerivFwd U t z).re)⁻¹ := by
      have := congrArg norm hinv
      rw [norm_mul, Complex.norm_exp, norm_one] at this
      exact eq_inv_of_mul_eq_one_right this
    rw [dφ.deriv, norm_mul, norm_mul, norm_div, Complex.norm_exp, h2, c4_norm_sub_conj haim,
      c4_norm_sub_conj hbim]
    unfold FwdClock.fwdLogCR
    rw [← ha, ← hb, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log haim, Real.exp_log hbim]
    field_simp
  have hfin : ‖deriv φ 0‖ ≤ 1 - x ^ 2 / 4 → FwdClock.fwdLogCR U t z ≤ FwdClock.fwdLogCR U T z - x ^ 2 / 4 := by
    intro h1
    rw [hnorm] at h1
    have h2 : 1 - x ^ 2 / 4 ≤ Real.exp (-(x ^ 2 / 4)) := by
      linarith [Real.add_one_le_exp (-(x ^ 2 / 4))]
    have := Real.exp_le_exp.1 (h1.trans h2)
    linarith
  apply hfin
  rcases hx.eq_or_lt with hx0 | hx0
  · rw [← hx0]
    have hmaps : MapsTo φ (ball 0 1) (closedBall (φ 0) 1) := fun ζ hζ => by
      rw [hφ0]
      exact ball_subset_closedBall (hφm hζ)
    have := Complex.norm_deriv_le_div_of_mapsTo_ball hφd hmaps one_pos
    simpa using this
  -- `x > 0`: the point `w` is in the disc and is omitted
  obtain ⟨w, hwT, hw, hβx⟩ := hex hx0
  have hβx : ‖g w‖ ≤ 1 - x := hβx
  have hβ1 : ‖g w‖ < 1 := mem_ball_zero_iff.1 (hgm w hwT)
  have homit : g w ∉ φ '' ball 0 1 := by
    rintro ⟨ζ, hζ, e⟩
    have h1 : h ζ = w := hgi (hsub (hhm ζ hζ)) hwT e
    exact (hhm ζ hζ).2 (h1 ▸ hw)
  refine (norm_deriv_le_of_omitted hφd hφi hφm hφ0 hβ1 homit).trans ?_
  have hb0 := norm_nonneg (g w)
  rw [div_le_iff₀ (by positivity)]
  have h1 : x * (1 + ‖g w‖) ≤ 2 * (1 - ‖g w‖) := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + ‖g w‖ ≤ 2) hx
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith

/-- **The distance falls by the factor `1 - x`** (the remark after Lemma 2). A point `w` with `‖w - z‖ ≤ (1 - x) d` is
swallowed by the time `t`, the disc `B(z,d)` is free at the time `T ≤ t`, and `z` is not swallowed by the time `t`: then the
conformal radius of `z` has fallen by the factor `exp (-x²/4)`. -/
theorem fwdLogCR_le_sub_sq {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0) {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t)
    {z w : ℂ} (hz : 0 < z.im) (hzt : z ∉ fwdHull U t) {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x)
    (hball : ball z d ⊆ H \ fwdHull U T) (hw : w ∈ fwdHull U t) (hwz : ‖w - z‖ ≤ (1 - x) * d) :
    FwdClock.fwdLogCR U t z ≤ FwdClock.fwdLogCR U T z - x ^ 2 / 4 := by
  refine c4_fall hU hU0 hT hTt hz hzt hx fun hx0 => ?_
  have hwb : w ∈ ball z d := by
    rw [mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hwz (by nlinarith [mul_pos hx0 hd])
  refine ⟨w, hball hwb, hw, ?_⟩
  have hzT : z ∈ H \ fwdHull U T := hball (mem_ball_self hd)
  have haim : 0 < (fwdMap U T z).im := FwdHolo.mapsTo_fwdMap hU hT hzT
  have h1 := c4_schwarz hU hT haim (ψ := id) differentiableOn_id hball rfl hwb
  simp only [id, dist_eq_norm] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ hd]
  exact hwz

/-- **The same through a holomorphic map of a disc.** `ψ` maps `B(z,d)` into what is free at time `T`, and the image of a
point `β` with `‖β - z‖ ≤ (1 - x) d` is swallowed by the time `t`. -/
theorem fwdLogCR_le_sub_sq_image {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0) {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t)
    {ψ : ℂ → ℂ} {z β : ℂ} {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hψ : DifferentiableOn ℂ ψ (ball z d))
    (hmaps : MapsTo ψ (ball z d) (H \ fwdHull U T)) (hzt : ψ z ∉ fwdHull U t) (hβ : ψ β ∈ fwdHull U t)
    (hβz : ‖β - z‖ ≤ (1 - x) * d) :
    FwdClock.fwdLogCR U t (ψ z) ≤ FwdClock.fwdLogCR U T (ψ z) - x ^ 2 / 4 := by
  have hzT := hmaps (mem_ball_self hd)
  refine c4_fall hU hU0 hT hTt hzT.1 hzt hx fun hx0 => ?_
  have hβb : β ∈ ball z d := by
    rw [mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hβz (by nlinarith [mul_pos hx0 hd])
  refine ⟨ψ β, hmaps hβb, hβ, ?_⟩
  have haim : 0 < (fwdMap U T (ψ z)).im := FwdHolo.mapsTo_fwdMap hU hT hzT
  have h1 := c4_schwarz hU hT haim hψ hmaps rfl hβb
  rw [dist_eq_norm] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ hd]
  exact hβz

/-- **The conformal radius does not increase.** -/
theorem fwdLogCR_anti {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0) {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) {z : ℂ}
    (hz : 0 < z.im) (hzt : z ∉ fwdHull U t) : FwdClock.fwdLogCR U t z ≤ FwdClock.fwdLogCR U T z := by
  have := c4_fall hU hU0 hT hTt hz hzt (x := 0) le_rfl (fun h => absurd h (lt_irrefl 0))
  simpa using this

/-! ## From the drift to two stopping times -/

/-- Compact sets of states which exhaust the states with two different points of the upper half-plane. -/
private def c4Box (n : ℕ) : Set E2 :=
  {x | 1 / ((n : ℝ) + 1) ≤ x.1.1.im ∧ 1 / ((n : ℝ) + 1) ≤ x.2.1.im ∧ 1 / ((n : ℝ) + 1) ≤ ‖x.1.1 - x.2.1‖ ∧ ‖x‖ ≤ n}

private def c4Out (n : ℕ) : Set E2 :=
  {x | x.1.1.im ≤ 1 / ((n : ℝ) + 1) ∨ x.2.1.im ≤ 1 / ((n : ℝ) + 1) ∨ ‖x.1.1 - x.2.1‖ ≤ 1 / ((n : ℝ) + 1) ∨ (n : ℝ) ≤ ‖x‖}

private theorem c4_im1 : Continuous fun x : E2 => x.1.1.im := Complex.continuous_im.comp (continuous_fst.comp continuous_fst)

private theorem c4_im2 : Continuous fun x : E2 => x.2.1.im := Complex.continuous_im.comp (continuous_fst.comp continuous_snd)

private theorem c4_dif : Continuous fun x : E2 => ‖x.1.1 - x.2.1‖ :=
  ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm

private theorem c4Box_closed (n : ℕ) : IsClosed (c4Box n) :=
  (isClosed_le continuous_const c4_im1).inter <| (isClosed_le continuous_const c4_im2).inter <|
    (isClosed_le continuous_const c4_dif).inter (isClosed_le continuous_norm continuous_const)

private theorem c4Box_compact (n : ℕ) : IsCompact (c4Box n) :=
  Metric.isCompact_of_isClosed_isBounded (c4Box_closed n)
    ((isBounded_closedBall (x := (0 : E2)) (r := n)).subset fun _ hx => mem_closedBall_zero_iff.2 hx.2.2.2)

private theorem c4Out_closed (n : ℕ) : IsClosed (c4Out n) :=
  (isClosed_le c4_im1 continuous_const).union <| (isClosed_le c4_im2 continuous_const).union <|
    (isClosed_le c4_dif continuous_const).union (isClosed_le continuous_const continuous_norm)

private theorem c4Box_sub (n : ℕ) : c4Box n ⊆ fzO2 := by
  intro x hx
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  unfold fzO2
  refine ⟨h.trans_le hx.1, h.trans_le hx.2.1, fun e => ?_⟩
  have := h.trans_le hx.2.2.1
  rw [e, sub_self, norm_zero] at this
  exact lt_irrefl _ this

private theorem c4_notOut {n : ℕ} {x : E2} (h : x ∉ c4Out n) : x ∈ c4Box n := by
  simp only [c4Out, mem_ofPred_eq, not_or, not_le] at h
  exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

private theorem c4Out_anti {n m : ℕ} (h : n ≤ m) : c4Out m ⊆ c4Out n := by
  intro x hx
  have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.succ_le_succ h
  have h2 : (n : ℝ) ≤ m := by exact_mod_cast h
  rcases hx with hx | hx | hx | hx
  · exact Or.inl (hx.trans h1)
  · exact Or.inr (Or.inl (hx.trans h1))
  · exact Or.inr (Or.inr (Or.inl (hx.trans h1)))
  · exact Or.inr (Or.inr (Or.inr (h2.trans hx)))

/-- A point is not swallowed as long as the state stays out of `c4Out`: before swallowing its imaginary part gets small. -/
private theorem c4_alive {U : ℝ → ℝ} (hU : Continuous U) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) {n : ℕ} {s : ℝ}
    (h : ∀ r, 0 ≤ r → r ≤ s → Alive U z w r → farState U z w r ∉ c4Out n) (hs : 0 ≤ s) : Alive U z w s := by
  by_contra hna
  have hmin : min (swallowTime U z) (swallowTime U w) ≤ ENNReal.ofReal s := by
    rcases not_and_or.1 hna with h1 | h1
    · exact (min_le_left _ _).trans (not_not.1 h1).2
    · exact (min_le_right _ _).trans (not_not.1 h1).2
  have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have key : ∀ u : ℂ, 0 < u.im → swallowTime U u ≤ swallowTime U z → swallowTime U u ≤ swallowTime U w →
      swallowTime U u ≤ ENNReal.ofReal s → ∃ t : ℝ, 0 ≤ t ∧ t ≤ s ∧ Alive U z w t ∧ (fwdMap U t u).im < 1 / ((n : ℝ) + 1) := by
    intro u hu h1 h2 h3
    have hfin : swallowTime U u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
    have hσ : swallowTime U u = ENNReal.ofReal (swallowTime U u).toReal := (ENNReal.ofReal_toReal hfin).symm
    obtain ⟨t, ht0, htσ, htc⟩ := FwdClock.exists_im_fwdMap_lt_of_swallowTime hU hu hσ hc
    have hlt : ENNReal.ofReal t < swallowTime U u := by
      rw [hσ]
      exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans_lt htσ)).2 htσ
    have hts : t ≤ s := by
      rw [hσ, ENNReal.ofReal_le_ofReal_iff hs] at h3
      exact htσ.le.trans h3
    exact ⟨t, ht0, hts, ⟨fun hm => (hlt.trans_le h1).not_ge hm.2, fun hm => (hlt.trans_le h2).not_ge hm.2⟩, htc⟩
  rcases le_total (swallowTime U z) (swallowTime U w) with h1 | h1
  · rw [min_eq_left h1] at hmin
    obtain ⟨t, ht0, hts, hal, hc'⟩ := key z hz le_rfl h1 hmin
    exact h t ht0 hts hal (Or.inl hc'.le)
  · rw [min_eq_right h1] at hmin
    obtain ⟨t, ht0, hts, hal, hc'⟩ := key w hw h1 le_rfl hmin
    exact h t ht0 hts hal (Or.inr (Or.inl hc'.le))

private theorem c4_untop {x : WithTop ℝ≥0} (h : x ≠ ⊤) : ((x.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with
  | top => exact absurd rfl h
  | coe a => rfl

/-- Both points are almost surely never swallowed. -/
theorem c4_ae_alive {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 4) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) : ∀ᵐ ω ∂P, ∀ t : ℝ, Alive (drive κ B ω) z w t := by
  have hae : ∀ u : ℂ, 0 < u.im → ∀ᵐ ω ∂P, ∀ t : ℝ, u ∉ fwdHull (drive κ B ω) t := by
    intro u hu
    have : ∀ n : ℕ, ∀ᵐ ω ∂P, u ∉ fwdHull (drive κ B ω) n := fun n => by
      have := NonSwallow.prob_mem_fwdHull_eq_zero hS.brownian.toIsPreBrownianReal hS.meas hS.cont hκ hκ4 hu n
      rw [ae_iff]; simpa using this
    filter_upwards [ae_all_iff.2 this] with ω hω t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact hω n (fwdHull_mono.1 hn ht)
  filter_upwards [hae z hz, hae w hw] with ω h1 h2 t using ⟨h1 t, h2 t⟩

/-- **From the drift to two stopping times.** `F` is smooth on the states with two different points of the upper half-plane, and
on the closed set `G` it is non-negative with drift at most `0`. From `σ` to `ρ` the state stays in `G`. Then the integral of `F`
of the state over `ρ < ∞` is not larger than the integral at `σ`. -/
theorem c4_stop {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 4) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) (hzw : z ≠ w) {F : E2 → ℝ} (hF : ContDiffOn ℝ 3 F fzO2) {G : Set E2}
    (hG : IsClosed G) (hLF : ∀ x ∈ fzO2, x ∈ G → dynkinGen farDrift (fzNoise2 κ) F x ≤ 0)
    (hF0 : ∀ x ∈ fzO2, x ∈ G → 0 ≤ F x) {σ ρ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hρ : IsStoppingTime 𝓕 ρ)
    (hσρ : ∀ ω, σ ω ≤ ρ ω) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hAG : ∀ ω ∈ A, ∀ t : ℝ≥0, σ ω ≤ t → (t : WithTop ℝ≥0) ≤ ρ ω → Alive (drive κ B ω) z w t →
      farState (drive κ B ω) z w t ∈ G) :
    ∫⁻ ω in A ∩ {ω | ρ ω ≠ ⊤}, ENNReal.ofReal (F (farState (drive κ B ω) z w ((ρ ω).untopD 0).toReal)) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (F (farState (drive κ B ω) z w ((σ ω).untopD 0).toReal)) ∂P := by
  have hU : ∀ ω, Continuous (drive κ B ω) := fun ω => continuous_drive_path hS.cont ω
  choose e heS heI heA using fun n : ℕ => exists_first_time hS κ hz hw (c4Out_closed n)
  have hemono : ∀ ω, Monotone fun n => e n ω := by
    intro ω n m hnm
    show e n ω ≤ e m ω
    cases h : e m ω with
    | top => exact le_top
    | coe t =>
      obtain ⟨s, hs0, hst, hal, hsC⟩ := (heI m ω t).1 h.le
      exact (heI n ω t).2 ⟨s, hs0, hst, hal, c4Out_anti hnm hsC⟩
  -- up to the exit time the points are alive and the state is in the box
  have hbox : ∀ (n : ℕ) ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ e n ω → 0 < e n ω →
      Alive (drive κ B ω) z w t ∧ farState (drive κ B ω) z w t ∈ c4Box n := by
    intro n ω
    have h1 : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < e n ω →
        Alive (drive κ B ω) z w t ∧ farState (drive κ B ω) z w t ∈ c4Box n := by
      intro t ht
      have h2 : ∀ r : ℝ, 0 ≤ r → r ≤ t → Alive (drive κ B ω) z w r → farState (drive κ B ω) z w r ∉ c4Out n :=
        fun r hr0 hrt hal hm => ht.not_ge ((heI n ω t).2 ⟨r, hr0, hrt, hal, hm⟩)
      have hal := c4_alive (hU ω) hz hw h2 t.coe_nonneg
      exact ⟨hal, c4_notOut (h2 t t.coe_nonneg le_rfl hal)⟩
    intro t ht h0
    rcases ht.lt_or_eq with h | h
    · exact h1 t h
    have hal := (heA n ω t h.symm).1
    refine ⟨hal, ?_⟩
    have ht0 : (0 : ℝ) < t := by
      rw [← h] at h0
      exact_mod_cast h0
    obtain ⟨T', hT', -, hcont⟩ := state_continuousOn (hU ω) hz hw t.coe_nonneg hal
    have h3 : (nhdsWithin (t : ℝ) (Ico (0 : ℝ) t)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht0.ne]
      exact right_mem_Icc.2 ht0.le
    refine (c4Box_closed n).mem_of_tendsto ((hcont t ⟨t.coe_nonneg, hT'.le⟩).mono
      (fun r hr => ⟨hr.1, hr.2.le.trans hT'.le⟩ : Ico (0 : ℝ) t ⊆ Icc 0 T')) ?_
    refine eventually_nhdsWithin_of_forall fun r hr => ?_
    have h4 : ((r.toNNReal : ℝ≥0) : WithTop ℝ≥0) < e n ω := by
      rw [← h, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal r hr.1]
      exact hr.2
    have := (h1 r.toNNReal h4).2
    rwa [Real.coe_toNNReal r hr.1] at this
  set D : ℕ → Set Ω := fun n => A ∩ {ω | σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} ∩ {ω | σ ω < e n ω} ∩
    {ω | ρ ω ≤ min (e n ω) ((n : ℝ≥0) : WithTop ℝ≥0)} with hD
  have hstep : ∀ n : ℕ,
      ∫⁻ ω in D n, ENNReal.ofReal (F (farState (drive κ B ω) z w ((ρ ω).untopD 0).toReal)) ∂P ≤
        ∫⁻ ω in A, ENNReal.ofReal (F (farState (drive κ B ω) z w ((σ ω).untopD 0).toReal)) ∂P := by
    intro n
    set N : ℝ≥0 := (n : ℝ≥0) with hN
    set σ' : Ω → ℝ≥0 := fun ω => (min (σ ω) (N : WithTop ℝ≥0)).untopD 0 with hσ'd
    set τ' : Ω → ℝ≥0 := fun ω =>
      (max (min (σ ω) (N : WithTop ℝ≥0)) (min (ρ ω) (min (e n ω) (N : WithTop ℝ≥0)))).untopD 0 with hτ'd
    have hmN : ∀ ω, min (σ ω) (N : WithTop ℝ≥0) ≠ ⊤ := fun ω =>
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hMN : ∀ ω, max (min (σ ω) (N : WithTop ℝ≥0)) (min (ρ ω) (min (e n ω) (N : WithTop ℝ≥0))) ≤ (N : WithTop ℝ≥0) :=
      fun ω => max_le (min_le_right _ _) ((min_le_right _ _).trans (min_le_right _ _))
    have hMt : ∀ ω, max (min (σ ω) (N : WithTop ℝ≥0)) (min (ρ ω) (min (e n ω) (N : WithTop ℝ≥0))) ≠ ⊤ := fun ω =>
      ne_top_of_le_ne_top WithTop.coe_ne_top (hMN ω)
    have eσ : (fun ω => (σ' ω : WithTop ℝ≥0)) = fun ω => min (σ ω) (N : WithTop ℝ≥0) := funext fun ω => c4_untop (hmN ω)
    have eτ : (fun ω => (τ' ω : WithTop ℝ≥0)) =
        fun ω => max (min (σ ω) (N : WithTop ℝ≥0)) (min (ρ ω) (min (e n ω) (N : WithTop ℝ≥0))) :=
      funext fun ω => c4_untop (hMt ω)
    have hσ' : IsStoppingTime 𝓕 (fun ω => (σ' ω : WithTop ℝ≥0)) := eσ ▸ hσ.min_const N
    have hτ' : IsStoppingTime 𝓕 (fun ω => (τ' ω : WithTop ℝ≥0)) :=
      eτ ▸ (hσ.min_const N).max (hρ.min ((heS n).min_const N))
    set A' : Set Ω := A ∩ {ω | σ ω ≤ (N : WithTop ℝ≥0)} ∩ {ω | σ ω < e n ω} with hA'd
    have hA'σ : MeasurableSet[hσ.measurableSpace] A' := by
      have h1 : {ω | σ ω < e n ω} = {ω | e n ω ≤ σ ω}ᶜ := by
        ext ω
        simp
      rw [hA'd, h1]
      exact (hA.inter (hσ.measurableSet_le' N)).inter (IsStoppingTime.measurableSet_stopping_time_le (heS n) hσ).compl
    have hA'N : MeasurableSet[𝓕 N] A' := by
      have h1 : A' ∩ {ω | σ ω ≤ (N : WithTop ℝ≥0)} = A' :=
        inter_eq_left.2 fun ω hω => hω.1.2
      exact h1 ▸ hA'σ.2 N
    have hA'min : MeasurableSet[(hσ.min_const N).measurableSpace] A' :=
      (IsStoppingTime.measurableSet_min_const_iff hσ A').2 ⟨hA'σ, hA'N⟩
    have hA' : MeasurableSet[hσ'.measurableSpace] A' := by
      have e1 : hσ'.measurableSpace = (hσ.min_const N).measurableSpace := by
        congr 1
      rw [e1]; exact hA'min
    have hA'm : MeasurableSet A' := hσ.measurableSpace_le _ hA'σ
    have hσA : ∀ ω ∈ A', (σ' ω : WithTop ℝ≥0) = σ ω := fun ω hω => by
      rw [congrFun eσ ω, min_eq_left hω.1.2]
    have hτA : ∀ ω ∈ A', (τ' ω : WithTop ℝ≥0) = min (ρ ω) (min (e n ω) (N : WithTop ℝ≥0)) := fun ω hω => by
      rw [congrFun eτ ω, min_eq_left hω.1.2, max_eq_right]
      exact le_min (hσρ ω) (le_min hω.2.le hω.1.2)
    have hστ : ∀ ω, σ' ω ≤ τ' ω := fun ω => by
      rw [← WithTop.coe_le_coe, congrFun eσ ω, congrFun eτ ω]
      exact le_max_left _ _
    have hτN : ∀ ω, τ' ω ≤ N := fun ω => by
      rw [← WithTop.coe_le_coe, congrFun eτ ω]
      exact hMN ω
    have hUK : ∀ ω ∈ A', ∀ t : ℝ≥0, σ' ω ≤ t → t ≤ τ' ω → farState (drive κ B ω) z w t ∈ c4Box n ∩ G := by
      intro ω hω t h1 h2
      rw [← WithTop.coe_le_coe, hσA ω hω] at h1
      rw [← WithTop.coe_le_coe, hτA ω hω] at h2
      have h0 : 0 < e n ω := lt_of_le_of_lt bot_le hω.2
      have h3 := hbox n ω t (h2.trans ((min_le_right _ _).trans (min_le_left _ _))) h0
      exact ⟨h3.2, hAG ω hω.1.1 t h1 (h2.trans (min_le_left _ _)) h3.1⟩
    have hKc : IsCompact (c4Box n ∩ G) := (c4Box_compact n).inter_right hG
    have hKO : c4Box n ∩ G ⊆ fzO2 := inter_subset_left.trans (c4Box_sub n)
    obtain ⟨i1, i2, hle⟩ := flow_le hκ hS hF hKc hKO (fun x hx => hLF x (hKO hx) hx.2) hz hw hσ' hτ' N hστ hτN hA' hUK
    have p1 : ∀ᵐ ω ∂P.restrict A', 0 ≤ F (farState (drive κ B ω) z w (σ' ω)) :=
      ae_restrict_of_forall_mem hA'm fun ω hω => by
        have := hUK ω hω (σ' ω) le_rfl (hστ ω)
        exact hF0 _ (hKO this) this.2
    have p2 : ∀ᵐ ω ∂P.restrict A', 0 ≤ F (farState (drive κ B ω) z w (τ' ω)) :=
      ae_restrict_of_forall_mem hA'm fun ω hω => by
        have := hUK ω hω (τ' ω) (hστ ω) le_rfl
        exact hF0 _ (hKO this) this.2
    have hle' := ENNReal.ofReal_le_ofReal hle
    rw [ofReal_integral_eq_lintegral_ofReal i2 p2, ofReal_integral_eq_lintegral_ofReal i1 p1] at hle'
    have hDm : MeasurableSet (D n) := by
      have h1 : D n = A' ∩ {ω | ρ ω ≤ min (e n ω) (N : WithTop ℝ≥0)} := rfl
      rw [h1]
      exact hA'm.inter (measurableSet_le hρ.measurable' ((heS n).measurable'.min measurable_const))
    have hDA : D n ⊆ A' := fun ω hω => hω.1
    calc ∫⁻ ω in D n, ENNReal.ofReal (F (farState (drive κ B ω) z w ((ρ ω).untopD 0).toReal)) ∂P
        = ∫⁻ ω in D n, ENNReal.ofReal (F (farState (drive κ B ω) z w (τ' ω))) ∂P := by
          refine setLIntegral_congr_fun hDm fun ω hω => ?_
          have h1 : (τ' ω : WithTop ℝ≥0) = ρ ω := by rw [hτA ω (hDA hω), min_eq_left hω.2]
          have h2 : (ρ ω).untopD 0 = τ' ω := by rw [← h1]; rfl
          simp only [h2]
      _ ≤ ∫⁻ ω in A', ENNReal.ofReal (F (farState (drive κ B ω) z w (τ' ω))) ∂P := lintegral_mono_set hDA
      _ ≤ ∫⁻ ω in A', ENNReal.ofReal (F (farState (drive κ B ω) z w (σ' ω))) ∂P := hle'
      _ = ∫⁻ ω in A', ENNReal.ofReal (F (farState (drive κ B ω) z w ((σ ω).untopD 0).toReal)) ∂P := by
          refine setLIntegral_congr_fun hA'm fun ω hω => ?_
          have h2 : (σ ω).untopD 0 = σ' ω := by rw [← hσA ω hω]; rfl
          simp only [h2]
      _ ≤ _ := lintegral_mono_set fun ω hω => hω.1.1
  have hDmono : Monotone D := by
    intro n m hnm ω hω
    have h1 : ((n : ℝ≥0) : WithTop ℝ≥0) ≤ ((m : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_le_coe]; exact_mod_cast hnm
    exact ⟨⟨⟨hω.1.1.1, le_trans hω.1.1.2 h1⟩, lt_of_lt_of_le hω.1.2 (hemono ω hnm)⟩,
      le_trans hω.2 (min_le_min (hemono ω hnm) h1)⟩
  have hcover : (A ∩ {ω | ρ ω ≠ ⊤} : Set Ω) ≤ᵐ[P] (⋃ n, D n : Set Ω) := by
    filter_upwards [c4_ae_alive hκ hκ4 hS hz hw] with ω hal hω
    obtain ⟨hωA, hρt⟩ := hω
    refine mem_iUnion.2 ?_
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hρt
    obtain ⟨T', hT', -, hcont⟩ := state_continuousOn (hU ω) hz hw r.coe_nonneg (hal r)
    have hc : ContinuousOn (farState (drive κ B ω) z w) (Icc 0 r) := hcont.mono (Icc_subset_Icc_right hT'.le)
    have hne : (Icc (0 : ℝ) r).Nonempty := nonempty_Icc.2 r.coe_nonneg
    set g : E2 → ℝ := fun x => min (min x.1.1.im x.2.1.im) ‖x.1.1 - x.2.1‖ with hg
    have hgc : Continuous g := (c4_im1.min c4_im2).min c4_dif
    obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hgc.comp_continuousOn hc)
    obtain ⟨s1, -, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc.norm
    have hpos : 0 < g (farState (drive κ B ω) z w s0) := by
      have h1 : 0 < (fwdMap (drive κ B ω) s0 z).im := FwdHolo.mapsTo_fwdMap (hU ω) hs0.1 ⟨hz, (hal s0).1⟩
      have h2 : 0 < (fwdMap (drive κ B ω) s0 w).im := FwdHolo.mapsTo_fwdMap (hU ω) hs0.1 ⟨hw, (hal s0).2⟩
      have h3 : fwdMap (drive κ B ω) s0 z ≠ fwdMap (drive κ B ω) s0 w := fun e1 =>
        hzw (FwdHolo.injOn_fwdMap (hU ω) hs0.1 ⟨hz, (hal s0).1⟩ ⟨hw, (hal s0).2⟩ e1)
      exact lt_min (lt_min h1 h2) (norm_pos_iff.2 (sub_ne_zero.2 h3))
    obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt hpos
    obtain ⟨n2, hn2⟩ := exists_nat_gt (max ‖farState (drive κ B ω) z w s1‖ (r : ℝ))
    refine ⟨max n1 n2, ?_⟩
    set n := max n1 n2 with hn
    have h1n : 1 / ((n : ℝ) + 1) ≤ 1 / ((n1 : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.succ_le_succ (le_max_left n1 n2)
    have h2n : (n2 : ℝ) ≤ n := by exact_mod_cast le_max_right n1 n2
    have hout : ∀ s : ℝ, 0 ≤ s → s ≤ r → farState (drive κ B ω) z w s ∉ c4Out n := by
      intro s hs hsr hm
      have h3 : g (farState (drive κ B ω) z w s0) ≤ g (farState (drive κ B ω) z w s) := hmin ⟨hs, hsr⟩
      have h4 : 1 / ((n : ℝ) + 1) < g (farState (drive κ B ω) z w s) := lt_of_le_of_lt h1n (hn1.trans_le h3)
      have h5 : ‖farState (drive κ B ω) z w s‖ < n :=
        lt_of_le_of_lt (hmax ⟨hs, hsr⟩) (lt_of_le_of_lt (le_max_left _ _) (hn2.trans_le h2n))
      simp only [hg, lt_min_iff] at h4
      rcases hm with hm | hm | hm | hm
      · exact hm.not_gt h4.1.1
      · exact hm.not_gt h4.1.2
      · exact hm.not_gt h4.2
      · exact hm.not_gt h5
    have hre : (r : WithTop ℝ≥0) < e n ω := by
      refine lt_of_not_ge fun h => ?_
      obtain ⟨s, hs0, hsr, -, hm⟩ := (heI n ω r).1 h
      exact hout s hs0 hsr hm
    have hrn : (r : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact ((le_max_right _ _).trans hn2.le).trans h2n
    have hσr : σ ω ≤ (r : WithTop ℝ≥0) := hr ▸ hσρ ω
    refine ⟨⟨⟨hωA, hσr.trans hrn⟩, hσr.trans_lt hre⟩, ?_⟩
    show ρ ω ≤ min (e n ω) ((n : ℝ≥0) : WithTop ℝ≥0)
    rw [← hr]
    exact le_min hre.le hrn
  refine (lintegral_mono_set' hcover).trans ?_
  rw [setLIntegral_iUnion_of_directed _ hDmono.directed_le]
  exact iSup_le hstep

/-- **One point, the maximal inequality.** After the stopping time `σ` the logarithm of the conformal radius of `z` falls by
`y` with probability at most `8 S(σ) / (m y)`, integrated over an event `A` of the past of `σ`. -/
theorem c4_hit {κ : ℝ} (hκ : κ ∈ Ioo 0 4) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) {z : ℂ} (hz : 0 < z.im)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) {y : ℝ} (hy : 0 < y) :
    P (A ∩ {ω | ∃ t : ℝ, σ ω ≤ t ∧ z ∉ fwdHull (drive κ B ω) t ∧
        FwdClock.fwdLogCR (drive κ B ω) t z ≤ FwdClock.fwdLogCR (drive κ B ω) (σ ω) z - y}) ≤
      ENNReal.ofReal (8 / (c4m κ * y)) * ∫⁻ ω in A, ENNReal.ofReal (sine (fwdMap (drive κ B ω) (σ ω) z)) ∂P := by
  obtain ⟨h0, h4⟩ := hκ
  set w : ℂ := z + Complex.I with hwd
  have hw : 0 < w.im := by
    simp only [hwd, Complex.add_im, Complex.I_im]
    linarith
  have hzw : z ≠ w := fun e => by
    have := congrArg Complex.im e
    simp [hwd] at this
  have hm0 := c4m_pos h0 h4
  have hU : ∀ ω, Continuous (drive κ B ω) := fun ω => continuous_drive_path hS.cont ω
  have hU0 : ∀ ω, drive κ B ω 0 = 0 := fun ω => by simp [drive, hS.zero ω]
  have hlev : ∀ a : ℝ, IsClosed {x : E2 | x.1.2 ≤ a} := fun a =>
    isClosed_le (continuous_snd.comp continuous_fst) continuous_const
  choose τ hτS hτI hτA using fun a : ℝ => exists_first_time hS κ hz hw (hlev a)
  have hmono : ∀ ω (T t : ℝ), 0 ≤ T → T ≤ t → z ∉ fwdHull (drive κ B ω) t →
      FwdClock.fwdLogCR (drive κ B ω) t z ≤ FwdClock.fwdLogCR (drive κ B ω) T z :=
    fun ω T t hT hTt hzt => fwdLogCR_anti (hU ω) (hU0 ω) hT hTt hz hzt
  have hFd : ∀ c : ℝ, ContDiffOn ℝ 3 (fun y : E2 => c4One κ c y.1) fzO2 := by
    intro c x hx
    have hx' := hx
    unfold fzO2 at hx'
    have h1 : ContDiffAt ℝ 3 (c4One κ c) x.1 := by
      unfold c4One
      exact (c4_sine_contDiffAt hx'.1).add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd))
    exact (h1.comp x contDiffAt_fst).contDiffWithinAt
  have hLF : ∀ c : ℝ, ∀ x ∈ fzO2, dynkinGen farDrift (fzNoise2 κ) (fun y : E2 => c4One κ c y.1) x ≤ 0 := by
    intro c x hx
    have hx' := hx
    unfold fzO2 at hx'
    have h1 : ContDiffAt ℝ 2 (c4One κ c) x.1 := by
      unfold c4One
      exact (c4_sine_contDiffAt hx'.1).add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd))
    have h2 := gen_mul κ (K := fun _ => (1 : ℝ)) (x := x) h1 contDiffAt_const
    have h3 : dynkinGen farDrift1 (fzNoise κ) (fun _ => (1 : ℝ)) x.2 = 0 := by
      simp [dynkinGen, iteratedFDeriv_const_of_ne]
    simp only [mul_one, h3, mul_zero, add_zero, fderiv_fun_const, Pi.zero_apply, zero_apply] at h2
    rw [h2]
    refine (gen_c4One_le h0 h4 c hx'.1).trans ?_
    have : 0 ≤ sine x.1.1 := div_nonneg hx'.1.le (norm_nonneg _)
    have : 0 ≤ sine x.1.1 / ‖x.1.1‖ ^ 2 := by positivity
    have := mul_nonneg (by linarith : 0 ≤ c4m κ / 2) this
    linarith
  have hF0 : ∀ c : ℝ, ∀ x ∈ fzO2, x.1.2 ≤ c → 0 ≤ c4One κ c x.1 := by
    intro c x hx hxc
    have hx' := hx
    unfold fzO2 at hx'
    have h1 : 0 ≤ sine x.1.1 := div_nonneg hx'.1.le (norm_nonneg _)
    have h2 := mul_nonneg (by linarith : 0 ≤ c4m κ / 8) (by linarith : 0 ≤ c - x.1.2)
    unfold c4One
    linarith
  set E : Set Ω := A ∩ {ω | ∃ t : ℝ, σ ω ≤ t ∧ z ∉ fwdHull (drive κ B ω) t ∧
    FwdClock.fwdLogCR (drive κ B ω) t z ≤ FwdClock.fwdLogCR (drive κ B ω) (σ ω) z - y} with hE
  set I : ℝ≥0∞ := ∫⁻ ω in A, ENNReal.ofReal (sine (fwdMap (drive κ B ω) (σ ω) z)) ∂P with hI
  have main : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (c4m κ / 8 * y) * P E ≤ I + ENNReal.ofReal (c4m κ / 8 * δ) := by
    intro δ hδ
    set Ak : ℤ → Set Ω := fun k => A ∩ ({ω | τ (k * δ) ω ≤ (σ ω : WithTop ℝ≥0)} ∩
      {ω | τ ((k - 1) * δ) ω ≤ (σ ω : WithTop ℝ≥0)}ᶜ) with hAk
    set ρ : ℤ → Ω → WithTop ℝ≥0 := fun k ω => max (σ ω : WithTop ℝ≥0) (τ (k * δ - y) ω) with hρd
    have hAkσ : ∀ k, MeasurableSet[hσ.measurableSpace] (Ak k) := fun k =>
      hA.inter ((IsStoppingTime.measurableSet_stopping_time_le (hτS _) hσ).inter (IsStoppingTime.measurableSet_stopping_time_le (hτS _) hσ).compl)
    have hAkm : ∀ k, MeasurableSet (Ak k) := fun k => hσ.measurableSpace_le _ (hAkσ k)
    have hτmono : ∀ (a b : ℝ) (ω : Ω), a ≤ b → τ a ω ≤ (σ ω : WithTop ℝ≥0) → τ b ω ≤ (σ ω : WithTop ℝ≥0) := by
      intro a b ω hab h
      obtain ⟨s, hs0, hst, hal, hsC⟩ := (hτI a ω (σ ω)).1 h
      exact (hτI b ω (σ ω)).2 ⟨s, hs0, hst, hal, le_trans (show (farState (drive κ B ω) z w s).1.2 ≤ a from hsC) hab⟩
    have hdisj : Pairwise (Function.onFun Disjoint Ak) := by
      have key : ∀ k j : ℤ, k < j → Disjoint (Ak k) (Ak j) := by
        intro k j hkj
        refine Set.disjoint_left.2 fun ω h1 h2 => h2.2.2 ?_
        have h3 : (k : ℝ) ≤ (j : ℝ) - 1 := by
          have : k ≤ j - 1 := by omega
          exact_mod_cast this
        exact hτmono _ _ ω (mul_le_mul_of_nonneg_right h3 hδ.le) h1.2.1
      intro k j hkj
      rcases lt_or_gt_of_ne hkj with h | h
      · exact key k j h
      · exact (key j k h).symm
    have hk : ∀ k : ℤ, ENNReal.ofReal (c4m κ / 8 * y) * P (Ak k ∩ {ω | ρ k ω ≠ ⊤}) ≤
        ∫⁻ ω in Ak k, (ENNReal.ofReal (sine (fwdMap (drive κ B ω) (σ ω) z)) + ENNReal.ofReal (c4m κ / 8 * δ)) ∂P := by
      intro k
      have hstop := c4_stop h0 h4.le hS hz hw hzw (hFd (k * δ)) (hlev (k * δ)) (fun x hx _ => hLF _ x hx)
        (hF0 (k * δ)) (σ := fun ω => (σ ω : WithTop ℝ≥0)) (ρ := ρ k) hσ (hσ.max (hτS _))
        (fun ω => le_max_left _ _) (hAkσ k) (fun ω hω t ht _ hal => by
          obtain ⟨s, hs0, hst, -, hsC⟩ := (hτI (k * δ) ω (σ ω)).1 hω.2.1
          have h1 : s ≤ (t : ℝ) := hst.trans (NNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 ht))
          exact le_trans (hmono ω s t hs0 h1 hal.1) hsC)
      have hae := c4_ae_alive (κ := κ) h0 h4.le hS hz hw
      have hlow : ENNReal.ofReal (c4m κ / 8 * y) * P (Ak k ∩ {ω | ρ k ω ≠ ⊤}) ≤
          ∫⁻ ω in Ak k ∩ {ω | ρ k ω ≠ ⊤},
            ENNReal.ofReal (c4One κ (k * δ) (farState (drive κ B ω) z w ((ρ k ω).untopD 0).toReal).1) ∂P := by
        rw [← setLIntegral_const]
        have hm : MeasurableSet (Ak k ∩ {ω | ρ k ω ≠ ⊤}) :=
          (hAkm k).inter ((measurableSet_singleton ⊤).compl.preimage (hσ.max (hτS _)).measurable')
        refine lintegral_mono_ae ((ae_restrict_iff' hm).2 ?_)
        filter_upwards [hae] with ω hal hω
        refine ENNReal.ofReal_le_ofReal ?_
        have hne : τ (k * δ - y) ω ≠ ⊤ := ne_top_of_le_ne_top hω.2 (le_max_right _ _)
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
        obtain ⟨-, hrC⟩ := hτA (k * δ - y) ω r hr.symm
        set u : ℝ≥0 := (ρ k ω).untopD 0 with hu
        have hru : r ≤ u := by
          rw [← WithTop.coe_le_coe, hu, c4_untop hω.2, hr]
          exact le_max_right _ _
        have h1 := hmono ω r u r.coe_nonneg (NNReal.coe_le_coe.2 hru) (hal u).1
        have h2 : FwdClock.fwdLogCR (drive κ B ω) r z ≤ k * δ - y := hrC
        have h3 : 0 ≤ sine (fwdMap (drive κ B ω) u z) :=
          div_nonneg (FwdHolo.mapsTo_fwdMap (hU ω) u.coe_nonneg ⟨hz, (hal u).1⟩).le (norm_nonneg _)
        have h5 := mul_le_mul_of_nonneg_left (by linarith : y ≤ k * δ - FwdClock.fwdLogCR (drive κ B ω) u z)
          (by linarith : 0 ≤ c4m κ / 8)
        show c4m κ / 8 * y ≤ sine (fwdMap (drive κ B ω) u z) +
          c4m κ / 8 * (k * δ - FwdClock.fwdLogCR (drive κ B ω) u z)
        linarith
      refine hlow.trans (hstop.trans (lintegral_mono_ae ((ae_restrict_iff' (hAkm k)).2 ?_)))
      filter_upwards [hae] with ω hal hω
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      have h1 : (k - 1) * δ < FwdClock.fwdLogCR (drive κ B ω) (σ ω) z := by
        refine lt_of_not_ge fun h => hω.2.2 ?_
        exact (hτI _ ω (σ ω)).2 ⟨(σ ω : ℝ), (σ ω).coe_nonneg, le_rfl, hal _, h⟩
      have h2 := mul_le_mul_of_nonneg_left
        (by linarith : k * δ - FwdClock.fwdLogCR (drive κ B ω) (σ ω) z ≤ δ) (by linarith : 0 ≤ c4m κ / 8)
      show sine (fwdMap (drive κ B ω) (σ ω) z) +
        c4m κ / 8 * (k * δ - FwdClock.fwdLogCR (drive κ B ω) (σ ω) z) ≤ _
      linarith
    have hcov : (E : Set Ω) ≤ᵐ[P] (⋃ k, Ak k ∩ {ω | ρ k ω ≠ ⊤} : Set Ω) := by
      filter_upwards [c4_ae_alive (κ := κ) h0 h4.le hS hz hw] with ω hal hω
      obtain ⟨hωA, t, hσt, -, hfall⟩ := hω
      set ℓ := FwdClock.fwdLogCR (drive κ B ω) (σ ω) z with hℓ
      set k : ℤ := ⌈ℓ / δ⌉ with hk'
      have h1 : ℓ ≤ k * δ := (div_le_iff₀ hδ).1 (Int.le_ceil _)
      have h2 : (k - 1) * δ < ℓ := by
        have := Int.ceil_lt_add_one (ℓ / δ)
        rw [← hk'] at this
        exact (lt_div_iff₀ hδ).1 (by linarith)
      have ht0 : 0 ≤ t := (σ ω).coe_nonneg.trans hσt
      refine mem_iUnion.2 ⟨k, ⟨hωA, ?_, ?_⟩, ?_⟩
      · exact (hτI _ ω (σ ω)).2 ⟨(σ ω : ℝ), (σ ω).coe_nonneg, le_rfl, hal _, h1⟩
      · intro h
        obtain ⟨s, hs0, hst, -, hsC⟩ := (hτI _ ω (σ ω)).1 h
        have h3 := hmono ω s (σ ω) hs0 hst (hal _).1
        exact absurd (h2.trans_le (h3.trans hsC)) (lt_irrefl _)
      · have h3 : τ (k * δ - y) ω ≤ (t.toNNReal : WithTop ℝ≥0) := by
          refine (hτI _ ω t.toNNReal).2 ⟨t, ht0, (Real.coe_toNNReal t ht0).ge, hal t, ?_⟩
          show FwdClock.fwdLogCR (drive κ B ω) t z ≤ k * δ - y
          linarith
        exact ne_top_of_le_ne_top WithTop.coe_ne_top
          (max_le_max le_rfl h3 : ρ k ω ≤ max (σ ω : WithTop ℝ≥0) (t.toNNReal : WithTop ℝ≥0))
    calc ENNReal.ofReal (c4m κ / 8 * y) * P E
        ≤ ENNReal.ofReal (c4m κ / 8 * y) * ∑' k, P (Ak k ∩ {ω | ρ k ω ≠ ⊤}) :=
          mul_le_mul_right ((measure_mono_ae hcov).trans (measure_iUnion_le _)) _
      _ = ∑' k, ENNReal.ofReal (c4m κ / 8 * y) * P (Ak k ∩ {ω | ρ k ω ≠ ⊤}) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' k, ∫⁻ ω in Ak k,
            (ENNReal.ofReal (sine (fwdMap (drive κ B ω) (σ ω) z)) + ENNReal.ofReal (c4m κ / 8 * δ)) ∂P :=
          ENNReal.tsum_le_tsum hk
      _ = ∫⁻ ω in ⋃ k, Ak k,
            (ENNReal.ofReal (sine (fwdMap (drive κ B ω) (σ ω) z)) + ENNReal.ofReal (c4m κ / 8 * δ)) ∂P :=
          (lintegral_iUnion hAkm hdisj _).symm
      _ ≤ ∫⁻ ω in A,
            (ENNReal.ofReal (sine (fwdMap (drive κ B ω) (σ ω) z)) + ENNReal.ofReal (c4m κ / 8 * δ)) ∂P :=
          lintegral_mono_set (iUnion_subset fun k => inter_subset_left)
      _ = I + ENNReal.ofReal (c4m κ / 8 * δ) * P A := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ I + ENNReal.ofReal (c4m κ / 8 * δ) := by
          gcongr
          exact (mul_le_mul_right prob_le_one _).trans_eq (mul_one _)
  have hlim : ENNReal.ofReal (c4m κ / 8 * y) * P E ≤ I := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    have h1 := main (8 * ε / c4m κ) (by positivity)
    have h2 : c4m κ / 8 * (8 * ε / c4m κ) = ε := by field_simp
    rwa [h2, ENNReal.ofReal_coe_nnreal] at h1
  have h1 : ENNReal.ofReal (8 / (c4m κ * y)) * ENNReal.ofReal (c4m κ / 8 * y) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  calc P E = ENNReal.ofReal (8 / (c4m κ * y)) * (ENNReal.ofReal (c4m κ / 8 * y) * P E) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (8 / (c4m κ * y)) * I := mul_le_mul_right hlim _

end MoT.N23
