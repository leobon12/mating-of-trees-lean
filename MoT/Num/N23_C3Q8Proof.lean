import MoT.Num.N23_C3Def
import IGBlueprint.Lib.ExtBeffaraOnePoint

/-! # The one-point estimate in a domain, from the estimate in the half-plane

The map is nearly a similarity on a disc of radius much smaller than `R`, so the image of the disc about `z` lies between two
discs about `f z`. A disc whose radius is comparable to `R` is covered by finitely many small discs. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace MoT.N23
namespace Domain

lemma radius_le {x y : ℂ} {r r' : ℝ} (hr' : 0 ≤ r') (h : ball x r ⊆ ball y r') : r ≤ r' := by
  refine le_of_forall_lt fun ρ hρ => ?_
  rcases lt_or_ge ρ 0 with h0 | h0
  · exact h0.trans_le hr'
  have hn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
  have h1 : x + ρ ∈ ball y r' := h (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]; exact hρ)
  have h2 : x - ρ ∈ ball y r' := h (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]; exact hρ)
  rw [mem_ball, dist_eq_norm] at h1 h2
  have h3 := norm_sub_le (x + ρ - y) (x - ρ - y)
  rw [show x + (ρ : ℂ) - y - (x - ρ - y) = 2 * (ρ : ℂ) by ring, norm_mul, hn, Complex.norm_two] at h3
  linarith

/-- The distortion estimate for one map. -/
def Distorts (C : ℝ) (f : ℂ → ℂ) (z : ℂ) (R : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ R / 2 →
    ball (f z) (‖deriv f z‖ * e * (1 - C * e / R)) ⊆ f '' ball z e ∧
      f '' ball z e ⊆ ball (f z) (‖deriv f z‖ * e * (1 + C * e / R))

lemma ratio_le {C e R s : ℝ} (hC : 0 < C) (hR : 0 < R) (hs : e ≤ s * R) (hCs : C * s ≤ 1 / 2) :
    C * e / R ≤ 1 / 2 := by
  rw [div_le_iff₀ hR]
  have h1 := mul_le_mul_of_nonneg_left hs hC.le
  have h2 := mul_le_mul_of_nonneg_right hCs hR.le
  linarith [show C * (s * R) = C * s * R by ring]

/-- The height of `f z` is at least a constant times `|f'(z)| R`. -/
lemma height {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R) (hQ : Distorts C f z R)
    (hH : ∀ y ∈ ball z R, 0 < (f y).im) :
    0 < ‖deriv f z‖ ∧ ‖deriv f z‖ * (min (1 / (2 * C)) (1 / 2) / 2) * R ≤ (f z).im := by
  set e0 : ℝ := min (1 / (2 * C)) (1 / 2) with he0
  have he00 : 0 < e0 := lt_min (by positivity) (by norm_num)
  have hCe : C * e0 ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (1 / (2 * C)) (1 / 2)) hC.le
    rw [← he0] at h1
    exact h1.trans_eq (by field_simp)
  set e : ℝ := e0 * R with he
  have hepos : 0 < e := mul_pos he00 hR
  have heR : e ≤ R / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * C)) (1 / 2)) hR.le
    rw [← he0] at this
    linarith
  obtain ⟨hin, hout⟩ := hQ e hepos heR
  have hr : C * e / R ≤ 1 / 2 := ratio_le hC hR le_rfl hCe
  have hr0 : 0 ≤ C * e / R := by positivity
  have hd : 0 < ‖deriv f z‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have h1 : f z ∈ ball (f z) (‖deriv f z‖ * e * (1 + C * e / R)) := hout ⟨z, mem_ball_self hepos, rfl⟩
    rw [← h] at h1
    simp at h1
  refine ⟨hd, ?_⟩
  have hsub : ball (f z) (‖deriv f z‖ * e * (1 - C * e / R)) ⊆ {w : ℂ | 0 < w.im} := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := hin hw
    exact hH y (ball_subset_ball (by linarith) hy)
  have hzim : 0 < (f z).im := hH z (mem_ball_self hR)
  have h1 : ‖deriv f z‖ * e * (1 - C * e / R) ≤ (f z).im := by
    by_contra hlt
    push Not at hlt
    have h2 : f z - (f z).im * Complex.I ∈ ball (f z) (‖deriv f z‖ * e * (1 - C * e / R)) := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hzim.le]
      exact hlt
    have h3 := hsub h2
    simp at h3
  refine le_trans ?_ h1
  have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - C * e / R by linarith)
    (mul_nonneg hd.le hepos.le)
  refine le_trans (le_of_eq ?_) h2
  rw [he]; ring

lemma sin_arg_pos {w : ℂ} (hw : 0 < w.im) : 0 < Real.sin (Complex.arg w) := by
  rw [Complex.sin_arg]
  exact div_pos hw (norm_pos_iff.2 fun h => by rw [h] at hw; simp at hw)

lemma sin_arg_step {u v : ℂ} (hu : 0 < u.im) (h : ‖v - u‖ ≤ u.im / 2) :
    Real.sin (Complex.arg v) ≤ 3 * Real.sin (Complex.arg u) := by
  have h1 := abs_le.1 (Complex.abs_im_le_norm (v - u))
  rw [Complex.sub_im] at h1
  have h2 : u.im ≤ ‖u‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h3 : ‖u‖ - ‖v‖ ≤ ‖v - u‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have hv : ‖u‖ / 2 ≤ ‖v‖ := by linarith
  have hv0 : 0 < ‖v‖ := by linarith
  have hu0 : 0 < ‖u‖ := by linarith
  rw [Complex.sin_arg, Complex.sin_arg, ← mul_div_assoc, div_le_div_iff₀ hv0 hu0]
  have h4 := mul_le_mul (show v.im ≤ 3 / 2 * u.im by linarith [h1.2]) (show ‖u‖ ≤ 2 * ‖v‖ by linarith) hu0.le
    (by linarith)
  linarith

end Domain

open Domain in
set_option maxHeartbeats 1000000 in
/-- The one-point estimate in a domain, from the distortion estimate and the estimate in the half-plane. -/
theorem one_point_domain_of_estimate {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 4)
    (h5 : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (z : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (ball z R) →
      InjOn f (ball z R) →
      (∀ w ∈ closedBall z (R / 2), ‖f w - f z - deriv f z * (w - z)‖ ≤ C * ‖deriv f z‖ * ‖w - z‖ ^ 2 / R) ∧
      ∀ e : ℝ, 0 < e → e ≤ R / 2 →
        ball (f z) (‖deriv f z‖ * e * (1 - C * e / R)) ⊆ f '' ball z e ∧
          f '' ball z e ⊆ ball (f z) (‖deriv f z‖ * e * (1 + C * e / R)))
    (h7 : ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z : ℂ, 0 < z.im → ∀ ε : ℝ, 0 < ε → ε < z.im / 2 →
      |P.real {ω | infDist z (QuantumZipper.sleTrace κ B ω '' Ici 0) < ε} -
          c * ((ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1))| ≤
        C * ((ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) * (ε / z.im) ^ β) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D → DifferentiableOn ℂ f D →
      BijOn f D {w | 0 < w.im} → ∀ (z : ℂ) (R ε : ℝ), ball z R ⊆ D → 0 < ε → ε ≤ R / 2 →
      |P.real {ω | (f '' ball z ε ∩ QuantumZipper.sleTrace κ B ω '' Ici 0).Nonempty} -
          c * ((ε * ‖deriv f z‖ / (f z).im) ^ (1 - κ / 8) * Real.sin (Complex.arg (f z)) ^ (8 / κ - 1))| ≤
        C * ((ε * ‖deriv f z‖ / (f z).im) ^ (1 - κ / 8) * Real.sin (Complex.arg (f z)) ^ (8 / κ - 1)) * (ε / R) ^ β := by
  obtain ⟨C, hC, hQ⟩ := h5
  obtain ⟨c, C7, β7, hc, hC7, hβ7, h7⟩ := h7
  have hκ0 := hκ.1
  have hκ4 := hκ.2
  have hκ8 : κ < 8 := by linarith
  obtain ⟨_, C1, _, hC1, hone⟩ := IGBlueprint.Lib.ExtBeffara.one_point hκ0 hκ8
  set d : ℝ := 1 - κ / 8 with hd
  set a : ℝ := 8 / κ - 1 with ha
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  have ha0 : 0 ≤ a := by
    have : (1 : ℝ) ≤ 8 / κ := by rw [le_div_iff₀ hκ0]; linarith
    rw [ha]; linarith
  set β : ℝ := min β7 1 with hβ
  have hβ0 : 0 < β := lt_min hβ7 one_pos
  set k0 : ℝ := min (1 / (2 * C)) (1 / 2) / 2 with hk0
  have hk00 : 0 < k0 := by
    have : 0 < min (1 / (2 * C)) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
    positivity
  have hk01 : k0 ≤ 1 / 4 := by
    have := min_le_right (1 / (2 * C)) (1 / 2 : ℝ)
    rw [hk0]; linarith
  -- the small discs
  set s0 : ℝ := min (min (1 / 8) (1 / (8 * C))) (k0 / 12) with hs0def
  have hs0 : 0 < s0 := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hs8 : s0 ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hsC : C * s0 ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right (1 / 8) (1 / (8 * C))) :
      s0 ≤ 1 / (8 * C)) hC.le
    exact h1.trans_eq (by field_simp)
  have hsk : s0 ≤ k0 / 12 := min_le_right _ _
  set n : ℕ := ⌈1 / (2 * s0)⌉₊ with hndef
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := Nat.ceil_pos.2 (by positivity)
    exact_mod_cast this
  have hn : 1 / (2 * (n : ℝ)) ≤ s0 := by
    have h1 : 1 / (2 * s0) ≤ n := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    linarith [show (n : ℝ) * (2 * s0) = s0 * (2 * n) by ring]
  obtain ⟨T, hTsub, hTf, hcov⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).finite_cover_balls hs0
  set t0 : ℝ := min (k0 / 4) (1 / (2 * C)) with ht0def
  have ht0 : 0 < t0 := lt_min (by positivity) (by positivity)
  have ht0k : t0 ≤ k0 / 4 := min_le_left _ _
  have hCt0 : C * t0 ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (k0 / 4) (1 / (2 * C))) hC.le
    rw [← ht0def] at h1
    exact h1.trans_eq (by field_simp)
  -- the constants
  set x0 : ℝ := 1 / (2 * (2 + C)) with hx0
  have hx00 : 0 < x0 := by positivity
  set A : ℝ := (3 / (2 * k0)) ^ β with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  set Q : ℝ := hTf.toFinset.card * (C1 * ((3 : ℝ) ^ n) ^ a) with hQdef
  have hQ0 : 0 ≤ Q := by rw [hQdef]; positivity
  set G : ℝ := C1 * (1 + C / 2) ^ d + Q / x0 ^ d with hGdef
  have hG1 : 0 ≤ C1 * (1 + C / 2) ^ d := by positivity
  have hG2 : 0 ≤ Q / x0 ^ d := div_nonneg hQ0 (Real.rpow_nonneg hx00.le _)
  have hG0 : 0 ≤ G := add_nonneg hG1 hG2
  set C' : ℝ := c * C + 3 / 2 * C7 * A + (G + c) / t0 ^ β with hC'
  have hC'1 : 0 < c * C + 3 / 2 * C7 * A := by
    have := mul_pos hc hC
    have := mul_pos hC7 hA0
    linarith
  have hC'2 : 0 ≤ (G + c) / t0 ^ β := div_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)
  have hC'0 : 0 < C' := by rw [hC']; linarith
  refine ⟨c, C', β, hc, hC'0, hβ0, ?_⟩
  intro Ω _ P _ B hB D f _ hfd hfb z R ε hzR hε hεR
  have hR : 0 < R := by linarith
  have hfi : InjOn f (ball z R) := hfb.injOn.mono hzR
  have hfH : ∀ y ∈ ball z R, 0 < (f y).im := fun y hy => hfb.mapsTo (hzR hy)
  have hzd : Distorts C f z R := (hQ f z R hR (hfd.mono hzR) hfi).2
  obtain ⟨hlam, hht⟩ := height hC hR hzd hfH
  rw [← hk0] at hht
  set w : ℂ := f z with hw
  set lam : ℝ := ‖deriv f z‖ with hlamdef
  have hwim : 0 < w.im := hfH z (mem_ball_self hR)
  set X : ℝ := ε * lam / w.im with hX
  have hX0 : 0 < X := by rw [hX]; positivity
  set S : ℝ := Real.sin (Complex.arg w) with hS
  have hS0 : 0 < S := sin_arg_pos hwim
  set M : ℝ := X ^ d * S ^ a with hM
  have hM0 : 0 < M := mul_pos (Real.rpow_pos_of_pos hX0 _) (Real.rpow_pos_of_pos hS0 _)
  set t : ℝ := ε / R with ht
  have ht00 : 0 < t := div_pos hε hR
  set E : Set Ω := {ω | (f '' ball z ε ∩ QuantumZipper.sleTrace κ B ω '' Ici 0).Nonempty} with hE
  have htβ : 0 < t ^ β := Real.rpow_pos_of_pos ht00 _
  change |P.real E - c * M| ≤ C' * M * t ^ β
  have hmem : ∀ (r : ℝ) (ω : Ω), infDist w (QuantumZipper.sleTrace κ B ω '' Ici 0) < r ↔
      (ball w r ∩ QuantumZipper.sleTrace κ B ω '' Ici 0).Nonempty := by
    intro r ω
    rw [infDist_lt_iff (nonempty_Ici.image _)]
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨y, by rwa [mem_ball, dist_comm], hy⟩
    · rintro ⟨y, h, hy⟩
      exact ⟨y, hy, by rwa [dist_comm, ← mem_ball]⟩
  rcases le_or_gt t t0 with hsmall | hbig
  · -- a small disc
    have hXt : X ≤ t / k0 := by
      rw [hX, ht, div_div, div_le_div_iff₀ hwim (mul_pos hR hk00)]
      have := mul_le_mul_of_nonneg_left hht hε.le
      linarith [show ε * (lam * k0 * R) = ε * lam * (R * k0) by ring]
    have hCt : C * t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hsmall hC.le).trans hCt0
    have hCt' : 0 ≤ C * t := by positivity
    have htk : t / k0 ≤ 1 / 4 := by
      rw [div_le_iff₀ hk00]; linarith
    have ht1 : t ≤ 1 := by linarith
    have htle : t ≤ t ^ β := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge ht00 ht1 (min_le_right β7 1)
      rwa [Real.rpow_one, ← hβ] at h1
    have hCR : C * ε / R = C * t := by rw [ht]; ring
    obtain ⟨hin, hout⟩ := hzd ε hε hεR
    rw [hCR] at hin hout
    -- the two discs in the half-plane
    have key : ∀ σ : ℝ, -(C * t) ≤ σ → σ ≤ C * t →
        |P.real {ω | infDist w (QuantumZipper.sleTrace κ B ω '' Ici 0) < lam * ε * (1 + σ)} - c * (M * (1 + σ) ^ d)| ≤
          c * 0 + C7 * (M * (1 + σ) ^ d) * (A * t ^ β) := by
      intro σ hσ1 hσ2
      have h1σ : 0 < 1 + σ := by linarith
      have hr : lam * ε * (1 + σ) / w.im = X * (1 + σ) := by rw [hX]; ring
      have hXσ : X * (1 + σ) ≤ 3 / (2 * k0) * t := by
        have h1 := mul_le_mul hXt (show 1 + σ ≤ 3 / 2 by linarith) h1σ.le (by positivity)
        refine h1.trans_eq ?_
        field_simp
      have hXσ1 : X * (1 + σ) < 1 / 2 := by
        have h1 := mul_le_mul (hXt.trans htk) (show 1 + σ ≤ 3 / 2 by linarith) h1σ.le (by norm_num)
        exact h1.trans_lt (by norm_num)
      have hr0 : 0 < lam * ε * (1 + σ) := by positivity
      have hr2 : lam * ε * (1 + σ) < w.im / 2 := by
        have h1 := (div_lt_iff₀ hwim).1 (hr.trans_lt hXσ1)
        linarith
      have h := h7 P B hB w hwim _ hr0 hr2
      rw [hr] at h
      have hpow : (X * (1 + σ)) ^ d * S ^ a = M * (1 + σ) ^ d := by
        rw [hM, Real.mul_rpow hX0.le h1σ.le]; ring
      rw [hpow] at h
      refine h.trans ?_
      rw [mul_zero, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC7.le (mul_nonneg hM0.le (Real.rpow_nonneg h1σ.le _)))
      have hXσ0 : 0 < X * (1 + σ) := mul_pos hX0 h1σ
      have h2 : (X * (1 + σ)) ^ β7 ≤ (X * (1 + σ)) ^ β :=
        Real.rpow_le_rpow_of_exponent_ge hXσ0 (by linarith) (min_le_left _ _)
      refine h2.trans ((Real.rpow_le_rpow hXσ0.le hXσ hβ0.le).trans_eq ?_)
      rw [Real.mul_rpow (by positivity) ht00.le, hA]
    have hup := key (C * t) (by linarith) le_rfl
    have hlo := key (-(C * t)) le_rfl (by linarith)
    rw [mul_zero, zero_add] at hup hlo
    have hle1 : P.real {ω | infDist w (QuantumZipper.sleTrace κ B ω '' Ici 0) < lam * ε * (1 + -(C * t))} ≤ P.real E := by
      refine measureReal_mono (fun ω h => ?_)
      have h1 := (hmem _ ω).1 h
      rw [show (1 : ℝ) + -(C * t) = 1 - C * t by ring] at h1
      exact h1.mono (inter_subset_inter_left _ hin)
    have hle2 : P.real E ≤ P.real {ω | infDist w (QuantumZipper.sleTrace κ B ω '' Ici 0) < lam * ε * (1 + C * t)} := by
      refine measureReal_mono (fun ω h => ?_)
      exact (hmem _ ω).2 (h.mono (inter_subset_inter_left _ hout))
    have hpu : (1 + C * t) ^ d ≤ 1 + C * t := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + C * t by linarith) hd1
      rwa [Real.rpow_one] at h1
    have hpu1 : 1 ≤ (1 + C * t) ^ d := Real.one_le_rpow (by linarith) hd0.le
    have hpl : 1 - C * t ≤ (1 - C * t) ^ d := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 - C * t by linarith) (by linarith) hd1
      rwa [Real.rpow_one] at h1
    have hpl1 : (1 - C * t) ^ d ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hd0.le
    rw [show (1 : ℝ) + -(C * t) = 1 - C * t by ring] at hlo hle1
    have hAt : 0 ≤ C7 * M * (A * t ^ β) := by
      have := mul_pos hC7 hM0
      positivity
    have hup' := (abs_le.1 hup).2
    have hlo' := (abs_le.1 hlo).1
    have e1 : C7 * (M * (1 + C * t) ^ d) * (A * t ^ β) ≤ C7 * M * (A * t ^ β) * (3 / 2) := by
      have h1 := mul_le_mul_of_nonneg_left (hpu.trans (show 1 + C * t ≤ 3 / 2 by linarith)) hAt
      linarith [show C7 * (M * (1 + C * t) ^ d) * (A * t ^ β) = C7 * M * (A * t ^ β) * (1 + C * t) ^ d by ring]
    have e2 : C7 * (M * (1 - C * t) ^ d) * (A * t ^ β) ≤ C7 * M * (A * t ^ β) * (3 / 2) := by
      have h1 := mul_le_mul_of_nonneg_left (hpl1.trans (show (1 : ℝ) ≤ 3 / 2 by norm_num)) hAt
      linarith [show C7 * (M * (1 - C * t) ^ d) * (A * t ^ β) = C7 * M * (A * t ^ β) * (1 - C * t) ^ d by ring]
    have e3 : c * (M * (1 + C * t) ^ d) ≤ c * M + c * M * (C * t) := by
      have h1 := mul_le_mul_of_nonneg_left hpu (mul_pos hc hM0).le
      linarith [show c * (M * (1 + C * t) ^ d) = c * M * (1 + C * t) ^ d by ring,
        show c * M * (1 + C * t) = c * M + c * M * (C * t) by ring]
    have e4 : c * M - c * M * (C * t) ≤ c * (M * (1 - C * t) ^ d) := by
      have h1 := mul_le_mul_of_nonneg_left hpl (mul_pos hc hM0).le
      linarith [show c * (M * (1 - C * t) ^ d) = c * M * (1 - C * t) ^ d by ring,
        show c * M * (1 - C * t) = c * M - c * M * (C * t) by ring]
    have e5 : c * M * (C * t) ≤ c * M * (C * t ^ β) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htle hC.le) (mul_pos hc hM0).le
    have htot : c * M * (C * t ^ β) + C7 * M * (A * t ^ β) * (3 / 2) =
        (c * C + 3 / 2 * C7 * A) * (M * t ^ β) := by ring
    have hC'le : (c * C + 3 / 2 * C7 * A) * (M * t ^ β) ≤ C' * M * t ^ β := by
      have h1 : c * C + 3 / 2 * C7 * A ≤ C' := by rw [hC']; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hM0 htβ).le
      linarith [show C' * (M * t ^ β) = C' * M * t ^ β by ring]
    refine le_trans ?_ hC'le
    rw [abs_le]
    constructor <;> linarith
  · -- a disc comparable with `R`
    have ht2 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ hR]; linarith
    have hG : P.real E ≤ G * M := by
      have hMS : M = X ^ d * S ^ a := hM
      rcases le_or_gt X x0 with hX1 | hX1
      · -- the image of the disc is still small
        obtain ⟨-, hout⟩ := hzd ε hε hεR
        have hCR : C * ε / R = C * t := by rw [ht]; ring
        rw [hCR] at hout
        have hr0 : 0 < lam * ε * (1 + C / 2) := by positivity
        have hsub : f '' ball z ε ⊆ ball w (lam * ε * (1 + C / 2)) := by
          refine hout.trans (ball_subset_ball (mul_le_mul_of_nonneg_left ?_ (by positivity)))
          have := mul_le_mul_of_nonneg_left ht2 hC.le
          linarith
        have hXr : lam * ε * (1 + C / 2) / w.im = X * (1 + C / 2) := by rw [hX]; ring
        have hX2 : X * (1 + C / 2) ≤ 1 / 4 := by
          have h1 := mul_le_mul_of_nonneg_right hX1 (show (0 : ℝ) ≤ 1 + C / 2 by positivity)
          have h2 : x0 * (1 + C / 2) = 1 / 4 := by rw [hx0]; field_simp; ring
          exact h1.trans_eq h2
        have hr2 : lam * ε * (1 + C / 2) < w.im / 2 := by
          have h1 := (div_le_iff₀ hwim).1 (hXr.trans_le hX2)
          linarith
        have h := (hone P B hB w hwim _ hr0 hr2).2
        rw [hXr] at h
        have h' := ENNReal.toReal_le_of_le_ofReal (show 0 ≤ C1 * (X * (1 + C / 2)) ^ d * S ^ a by positivity) h
        have h2 : P.real E ≤ P.real {ω | infDist w (QuantumZipper.sleTrace κ B ω '' Ici 0) < lam * ε * (1 + C / 2)} :=
          measureReal_mono fun ω h => (hmem _ ω).2 (h.mono (inter_subset_inter_left _ hsub))
        refine h2.trans (h'.trans ?_)
        have h3 : C1 * (X * (1 + C / 2)) ^ d * S ^ a = C1 * (1 + C / 2) ^ d * M := by
          rw [hMS, Real.mul_rpow hX0.le (by positivity)]; ring
        rw [h3]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG2) hM0.le
      · -- cover the disc by discs whose images are small
        have hCs : ∀ y : ℂ, ‖y - z‖ ≤ R / 2 → Distorts C f y (R / 2) ∧ 0 < ‖deriv f y‖ ∧
            ‖deriv f y‖ * k0 * (R / 2) ≤ (f y).im := by
          intro y hy
          have hsub : ball y (R / 2) ⊆ ball z R := by
            refine ball_subset_ball' ?_
            rw [dist_eq_norm]; linarith
          have hR2 : (0 : ℝ) < R / 2 := by positivity
          have hd2 := (hQ f y (R / 2) hR2 (hfd.mono (hsub.trans hzR)) (hfi.mono hsub)).2
          have h2 := height hC hR2 hd2 fun p hp => hfH p (hsub hp)
          rw [← hk0] at h2
          exact ⟨hd2, h2⟩
        have hsin : ∀ τ : ℂ, ‖τ‖ ≤ 1 / 2 → Real.sin (Complex.arg (f (z + R * τ))) ≤ 3 ^ n * S := by
          intro τ hτ
          have hnorm : ∀ s : ℝ, 0 ≤ s → ‖(R : ℂ) * ((s : ℂ) * τ)‖ = R * (s * ‖τ‖) := by
            intro s hs
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR.le,
              Real.norm_of_nonneg hs]
          have hnear : ∀ i : ℕ, i ≤ n → ‖z + R * ((((i : ℝ) / n : ℝ) : ℂ) * τ) - z‖ ≤ R / 2 := by
            intro i hi
            have h1 : (i : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hi
            rw [add_sub_cancel_left, hnorm _ (by positivity)]
            have h2 := mul_le_mul h1 hτ (norm_nonneg _) zero_le_one
            rw [one_mul] at h2
            have h3 := mul_le_mul_of_nonneg_left h2 hR.le
            linarith
          have hind : ∀ i : ℕ, i ≤ n →
              Real.sin (Complex.arg (f (z + R * ((((i : ℝ) / n : ℝ) : ℂ) * τ)))) ≤ 3 ^ i * S := by
            intro i
            induction i with
            | zero => intro _; simp [hS, hw]
            | succ i ih =>
              intro hi
              have hi' : i ≤ n := Nat.le_of_succ_le hi
              set p : ℂ := z + R * ((((i : ℝ) / n : ℝ) : ℂ) * τ) with hp
              set p' : ℂ := z + R * (((((i + 1 : ℕ) : ℝ) / n : ℝ) : ℂ) * τ) with hp'
              have hpz := hnear i hi'
              rw [← hp] at hpz
              obtain ⟨hdist, hlp, hhp⟩ := hCs p hpz
              have hs0R : 0 < s0 * R := mul_pos hs0 hR
              have hstep : ‖p' - p‖ ≤ s0 * R := by
                have h1 : p' - p = (R : ℂ) * (((1 / n : ℝ) : ℂ) * τ) := by
                  rw [hp, hp']; push_cast; ring
                rw [h1, hnorm _ (by positivity)]
                have h2 := mul_le_mul_of_nonneg_left hτ (show (0 : ℝ) ≤ 1 / n by positivity)
                have h3 : 1 / (n : ℝ) * (1 / 2) = 1 / (2 * (n : ℝ)) := by ring
                have h4 := mul_le_mul_of_nonneg_left ((h2.trans_eq h3).trans hn) hR.le
                linarith
              have he : 2 * (s0 * R) ≤ R / 2 / 2 := by
                have := mul_le_mul_of_nonneg_right hs8 hR.le
                linarith
              have hmemp : p' ∈ ball p (2 * (s0 * R)) := by
                rw [mem_ball, dist_eq_norm]; linarith
              have h5 := (hdist _ (by positivity) he).2 ⟨p', hmemp, rfl⟩
              have h6 : C * (2 * (s0 * R)) / (R / 2) = 4 * (C * s0) := by field_simp; ring
              rw [h6, mem_ball, dist_eq_norm] at h5
              have h7 : ‖f p' - f p‖ ≤ (f p).im / 2 := by
                have h8 := mul_le_mul_of_nonneg_left (show 1 + 4 * (C * s0) ≤ 3 / 2 by linarith)
                  (show 0 ≤ ‖deriv f p‖ * (2 * (s0 * R)) by positivity)
                have h9 := mul_le_mul_of_nonneg_left hsk (show 0 ≤ ‖deriv f p‖ * R by positivity)
                linarith
              have hfp : 0 < (f p).im := hfH p (by
                rw [mem_ball, dist_eq_norm]; linarith)
              refine (sin_arg_step hfp h7).trans ?_
              rw [pow_succ']
              have := ih hi'
              linarith
          have h := hind n le_rfl
          rwa [div_self hn0.ne', Complex.ofReal_one, one_mul] at h
        have hcover : E ⊆ ⋃ τ ∈ hTf.toFinset, {ω | infDist (f (z + R * τ))
            (QuantumZipper.sleTrace κ B ω '' Ici 0) < (f (z + R * τ)).im / 4} := by
          intro ω hω
          obtain ⟨_, ⟨q, hq, rfl⟩, htr⟩ := hω
          have hqR : ‖q - z‖ < R / 2 := by rw [← dist_eq_norm]; exact (mem_ball.1 hq).trans_le hεR
          have hmemq : (q - z) / R ∈ closedBall (0 : ℂ) (1 / 2) := by
            rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
              div_le_iff₀ hR]
            linarith
          obtain ⟨τ, hτ, hqτ⟩ := mem_iUnion₂.1 (hcov hmemq)
          suffices f q ∈ ball (f (z + R * τ)) ((f (z + R * τ)).im / 4) from
            mem_iUnion₂.2 ⟨τ, hTf.mem_toFinset.2 hτ,
              (infDist_lt_iff (nonempty_Ici.image _)).2 ⟨f q, htr, by rwa [mem_ball, dist_comm] at this⟩⟩
          have hτ' : ‖τ‖ ≤ 1 / 2 := by simpa using hTsub hτ
          set y : ℂ := z + R * τ with hy
          have hyz : ‖y - z‖ ≤ R / 2 := by
            rw [hy, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
            have := mul_le_mul_of_nonneg_left hτ' hR.le
            linarith
          obtain ⟨hdist, hly, hhy⟩ := hCs y hyz
          have hqy : q ∈ ball y (s0 * R) := by
            have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
            have h1 : q - y = (R : ℂ) * ((q - z) / R - τ) := by rw [hy]; field_simp; ring
            rw [mem_ball, dist_eq_norm] at hqτ ⊢
            rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm s0]
            exact mul_lt_mul_of_pos_left hqτ hR
          have he : s0 * R ≤ R / 2 / 2 := by
            have := mul_le_mul_of_nonneg_right hs8 hR.le
            linarith
          have h5 := (hdist _ (mul_pos hs0 hR) he).2 ⟨q, hqy, rfl⟩
          have h6 : C * (s0 * R) / (R / 2) = 2 * (C * s0) := by field_simp
          rw [h6] at h5
          refine ball_subset_ball ?_ h5
          have h8 := mul_le_mul_of_nonneg_left (show 1 + 2 * (C * s0) ≤ 5 / 4 by linarith)
            (show 0 ≤ ‖deriv f y‖ * (s0 * R) from mul_nonneg hly.le (mul_pos hs0 hR).le)
          have h9 := mul_le_mul_of_nonneg_left hsk (show 0 ≤ ‖deriv f y‖ * R from mul_nonneg hly.le hR.le)
          have h10 : 0 ≤ ‖deriv f y‖ * R * k0 := mul_nonneg (mul_nonneg hly.le hR.le) hk00.le
          linarith
        have hterm : ∀ τ ∈ hTf.toFinset, P.real {ω | infDist (f (z + R * τ))
            (QuantumZipper.sleTrace κ B ω '' Ici 0) < (f (z + R * τ)).im / 4} ≤ C1 * ((3 : ℝ) ^ n) ^ a * S ^ a := by
          intro τ hτ
          have hτ' : ‖τ‖ ≤ 1 / 2 := by simpa using hTsub (hTf.mem_toFinset.1 hτ)
          set y : ℂ := z + R * τ with hy
          have hyim : 0 < (f y).im := hfH y (by
            rw [mem_ball, dist_eq_norm, hy, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hR.le]
            have := mul_le_mul_of_nonneg_left hτ' hR.le
            linarith)
          have h := (hone P B hB (f y) hyim ((f y).im / 4) (by positivity) (by linarith)).2
          have h1 : (f y).im / 4 / (f y).im = 1 / 4 := by field_simp
          rw [h1] at h
          have hsy := sin_arg_pos hyim
          have h' := ENNReal.toReal_le_of_le_ofReal
            (show 0 ≤ C1 * (1 / 4 : ℝ) ^ d * Real.sin (Complex.arg (f y)) ^ a from
              mul_nonneg (by positivity) (Real.rpow_nonneg hsy.le _)) h
          refine h'.trans ?_
          have h2 : (1 / 4 : ℝ) ^ d ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hd0.le
          have h3 : Real.sin (Complex.arg (f y)) ^ a ≤ ((3 : ℝ) ^ n) ^ a * S ^ a := by
            rw [← Real.mul_rpow (by positivity) hS0.le]
            exact Real.rpow_le_rpow hsy.le (hsin τ hτ') ha0
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h2 hC1.le) h3 (Real.rpow_nonneg hsy.le _)
            (by positivity)
          refine h4.trans_eq ?_
          ring
        have h1 : P.real E ≤ Q * S ^ a := by
          refine (measureReal_mono hcover (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
          refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq ?_
          rw [nsmul_eq_mul, hQdef]; ring
        have h2 : x0 ^ d * S ^ a ≤ M := by
          rw [hMS]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx00.le hX1.le hd0.le) (Real.rpow_nonneg hS0.le _)
        have h3 : Q * S ^ a ≤ Q / x0 ^ d * M := by
          have h4 := mul_le_mul_of_nonneg_left h2 hG2
          have h5 : Q / x0 ^ d * (x0 ^ d * S ^ a) = Q * S ^ a := by
            rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx00 _).ne']
          linarith
        exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hG1) hM0.le))
    have h1 : |P.real E - c * M| ≤ (G + c) * M := by
      have hP : 0 ≤ P.real E := measureReal_nonneg
      have h2 := mul_pos hc hM0
      have h3 := mul_nonneg hG0 hM0.le
      rw [abs_le]
      constructor <;> linarith
    have h2 : t0 ^ β ≤ t ^ β := Real.rpow_le_rpow ht0.le hbig.le hβ0.le
    have h3 : (G + c) * M ≤ (G + c) / t0 ^ β * M * t ^ β := by
      have h4 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ (G + c) / t0 ^ β * M from mul_nonneg hC'2 hM0.le)
      have h5 : (G + c) / t0 ^ β * M * t0 ^ β = (G + c) * M := by
        have := (Real.rpow_pos_of_pos ht0 β).ne'
        field_simp
      linarith
    refine h1.trans (h3.trans ?_)
    have h4 : (G + c) / t0 ^ β ≤ C' := by rw [hC']; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hM0.le) htβ.le

end MoT.N23
