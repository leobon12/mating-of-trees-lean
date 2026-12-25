import QuantumZipper.Proofs.Thm11.ForwardClock

/-!
# A point which is close to a force point after time one is never swallowed

Let `w = g z - W` follow the centered flow and let `w + σ X` be the distance to a force point, where `X > 0` is the gap
between the driver and the force point. If `w + σ X` is small compared with the gap, the point stays at distance at least
half the gap from the driver for as long as the ratio of the image derivative to the gap stays bounded.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace MoT.Num.N11_7

/-- The image derivative at the force point over the gap, normalised at time zero. -/
def quot (X : ℝ → ℝ) (t : ℝ) : ℝ := X 0 * Real.exp (-∫ s in (0 : ℝ)..t, 2 / X s ^ 2) / X t

/-- The algebra of the derivative. -/
theorem deriv_alg {a x w q σ : ℂ} (hx : x ≠ 0) (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : q = w + σ * x) (hσ : σ ^ 2 = 1) :
    σ * (2 * (a / x ^ 2)) - (a * x * -(2 / x ^ 2) * q - a * x * (2 / w + σ * (2 / x))) / q ^ 2
      = 2 * σ * a * q / (x ^ 2 * w) := by
  field_simp
  rw [hq]
  rcases sq_eq_one_iff.1 hσ with h | h <;> rw [h] <;> ring

/-- The differential equation alone keeps the point away from the driver. -/
theorem far_of_start {σ : ℝ} (hσ : σ ^ 2 = 1) {T R c : ℝ} (hT : 0 ≤ T) (hR : 1 ≤ R) (hc : 0 < c) {X : ℝ → ℝ}
    (hX : Continuous X) (hXpos : ∀ t, 0 < X t) {w : ℝ → ℂ} (hw : ContinuousOn w (Icc 0 T))
    (hw0 : ∀ t ∈ Icc (0 : ℝ) T, w t ≠ 0) (hQ0 : ∀ t ∈ Icc (0 : ℝ) T, w t + (σ * X t : ℝ) ≠ 0)
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => w s + (σ * X s : ℝ))
      (2 / w t + (σ * (2 / X t) : ℝ)) (Icc 0 T) t)
    (hA : ∀ t ∈ Icc (0 : ℝ) T, quot X t ≤ R) (hI : ∫ s in (0 : ℝ)..T, quot X s / X s ^ 2 ≤ R / c)
    (hstart : ‖w 0 + (σ * X 0 : ℝ)‖ ≤ X 0 / (3 * (R * (1 + 2 / c)))) :
    ∀ t ∈ Icc (0 : ℝ) T, X t / 2 ≤ ‖w t‖ := by
  set M : ℝ := R * (1 + 2 / c) with hM
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hM0 : 0 < M := by positivity
  have hRM : R ≤ M := by
    rw [hM]; exact le_mul_of_one_le_right hR0.le (le_add_of_nonneg_right (by positivity))
  set f : ℝ → ℝ := fun s => 2 / X s ^ 2 with hf
  have hfc : Continuous f := continuous_const.div (hX.pow 2) fun t => (pow_pos (hXpos t) 2).ne'
  set k : ℝ → ℝ := fun t => X 0 * Real.exp (-∫ s in (0 : ℝ)..t, f s) with hk
  have hkd : ∀ t, HasDerivAt k (k t * -f t) t := by
    intro t
    have h1 := (hfc.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp.const_mul (X 0)
    refine h1.congr_deriv ?_
    simp only [hk, Pi.neg_apply]; ring
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun t => (hkd t).continuousAt
  set A : ℝ → ℝ := fun t => k t / X t with hAdef
  have hAc : Continuous A := hkc.div hX fun t => (hXpos t).ne'
  have hApos : ∀ t, 0 < A t := fun t => div_pos (mul_pos (hXpos 0) (Real.exp_pos _)) (hXpos t)
  have hAq : ∀ t, quot X t = A t := fun t => rfl
  set a : ℝ → ℝ := fun s => A s / X s ^ 2 with ha
  have hac : Continuous a := hAc.div (hX.pow 2) fun t => (pow_pos (hXpos t) 2).ne'
  have ha0 : ∀ s, 0 ≤ a s := fun s => div_nonneg (hApos s).le (sq_nonneg _)
  set D : ℝ → ℝ := fun t => σ * ∫ s in (0 : ℝ)..t, 2 * a s with hD
  have hDd : ∀ t, HasDerivAt D (σ * (2 * a t)) t := fun t =>
    (((hac.const_mul 2).integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul σ
  set Q : ℝ → ℂ := fun t => w t + (σ * X t : ℝ) with hQdef
  have hQc : ContinuousOn Q (Icc 0 T) := hw.add (Complex.continuous_ofReal.comp (hX.const_mul σ)).continuousOn
  set h : ℝ → ℂ := fun t => (D t : ℂ) - (k t : ℂ) / Q t with hhdef
  set V : ℝ → ℝ := fun t => D t - σ * A t with hV
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  have habs : |σ| = 1 := by
    have h1 : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg σ) two_ne_zero).1 h1
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hsub : ∀ t ∈ Icc (0 : ℝ) T, h t - V t = (σ * k t : ℝ) * w t / ((X t : ℂ) * Q t) := by
    intro t ht
    have hXc : (X t : ℂ) ≠ 0 := by exact_mod_cast (hXpos t).ne'
    have hQt : Q t ≠ 0 := hQ0 t ht
    have e : (h t - V t) = (σ : ℂ) * (k t / X t) - (k t : ℂ) / Q t := by
      simp only [hhdef, hV, hAdef]; push_cast; ring
    rw [e]
    have hw' : w t = Q t - (σ : ℂ) * X t := by simp only [hQdef]; push_cast; ring
    rw [hw']
    push_cast
    field_simp
    linear_combination (X t : ℂ) * (k t : ℂ) * hσc
  have hnsub : ∀ t ∈ Icc (0 : ℝ) T, ‖h t - V t‖ = A t * ‖w t‖ / ‖Q t‖ := by
    intro t ht
    have hk0 : 0 < k t := mul_pos (hXpos 0) (Real.exp_pos _)
    rw [hsub t ht, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, habs, one_mul, abs_of_pos hk0, abs_of_pos (hXpos t)]
    simp only [hAdef, div_mul_eq_mul_div, div_div]
  set h' : ℝ → ℂ := fun t => 2 * (σ : ℂ) * (A t : ℂ) * Q t / ((X t : ℂ) ^ 2 * w t) with hh'
  have hhd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt h (h' t) (Icc 0 T) t := by
    intro t ht
    have hXc : (X t : ℂ) ≠ 0 := by exact_mod_cast (hXpos t).ne'
    have hQt : Q t ≠ 0 := hQ0 t ht
    have hwt := hw0 t ht
    have h1 := (hDd t).ofReal_comp.hasDerivWithinAt (s := Icc 0 T)
    have h2 := (hkd t).ofReal_comp.hasDerivWithinAt (s := Icc 0 T)
    refine (h1.sub (h2.div (hQ t ht) hQt)).congr_deriv ?_
    have e : k t = A t * X t := by
      simp only [hAdef]; rw [div_mul_cancel₀ _ (hXpos t).ne']
    have hQσ : Q t = w t + (σ : ℂ) * X t := by simp only [hQdef]; push_cast; ring
    simp only [hh', hf, ha, e]
    push_cast
    exact deriv_alg hXc hwt hQt hQσ hσc
  have hh'c : ContinuousOn h' (Icc 0 T) := by
    refine ContinuousOn.div ?_ ?_ fun t ht => mul_ne_zero
      (pow_ne_zero 2 (by exact_mod_cast (hXpos t).ne')) (hw0 t ht)
    · exact (continuousOn_const.mul (Complex.continuous_ofReal.comp hAc).continuousOn).mul hQc
    · exact ((Complex.continuous_ofReal.comp hX).pow 2).continuousOn.mul hw
  have h00 : h 0 = -((X 0 : ℂ) / Q 0) := by
    simp [hhdef, hD, hk]
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hn0 : 3 * M ≤ ‖h 0‖ := by
    have hQp : 0 < ‖Q 0‖ := norm_pos_iff.2 (hQ0 0 h0T)
    rw [h00, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hXpos 0), le_div_iff₀ hQp]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * M)).1 hstart
    linarith
  have hA0 : A 0 = 1 := by
    simp [hAdef, hk, (hXpos 0).ne']
  have haI : ∀ t ∈ Icc (0 : ℝ) T, ∫ s in (0 : ℝ)..t, a s ≤ R / c := by
    intro t ht
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hac.intervalIntegrable (μ := volume) 0 t)
      (hac.intervalIntegrable t T)
    have h2 : 0 ≤ ∫ s in t..T, a s := intervalIntegral.integral_nonneg ht.2 fun s _ => ha0 s
    have h3 : ∫ s in (0 : ℝ)..T, a s ≤ R / c := hI
    linarith
  have hVb : ∀ t ∈ Icc (0 : ℝ) T, |V t| ≤ M := by
    intro t ht
    have h1 : |D t| ≤ 2 * (R / c) := by
      simp only [hD]
      rw [abs_mul, habs, one_mul, intervalIntegral.integral_const_mul, abs_of_nonneg
        (mul_nonneg two_pos.le (intervalIntegral.integral_nonneg ht.1 fun s _ => ha0 s))]
      exact mul_le_mul_of_nonneg_left (haI t ht) two_pos.le
    have h2 : |σ * A t| ≤ R := by
      rw [abs_mul, habs, one_mul, abs_of_pos (hApos t)]
      exact hA t ht
    calc |V t| ≤ |D t| + |σ * A t| := abs_sub _ _
      _ ≤ 2 * (R / c) + R := add_le_add h1 h2
      _ = M := by rw [hM]; ring
  have hfar : ∀ t ∈ Icc (0 : ℝ) T, M < ‖h t - V t‖ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t1, ht1, hle⟩ := hcon
    set N : ℝ → ℝ := fun t => ‖h t - V t‖ with hN
    have hhc : ContinuousOn h (Icc 0 T) := fun t ht => (hhd t ht).continuousWithinAt
    have hNc : ContinuousOn N (Icc 0 T) := by
      have hVc : Continuous V := (continuous_iff_continuousAt.2 fun t => (hDd t).continuousAt).sub
        (hAc.const_mul σ)
      exact (hhc.sub (Complex.continuous_ofReal.comp hVc).continuousOn).norm
    have hN0 : M < N 0 := by
      have h1 : ‖h 0‖ - ‖(V 0 : ℂ)‖ ≤ N 0 := norm_sub_norm_le _ _
      have h2 : ‖(V 0 : ℂ)‖ ≤ R := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        simp only [hV, hD, intervalIntegral.integral_same, mul_zero, zero_sub, abs_neg, hA0, mul_one, habs]
        exact hR
      linarith
    set S : Set ℝ := {t | t ∈ Icc (0 : ℝ) T ∧ N t ≤ M} with hS
    have hScl : IsClosed S := by
      have := hNc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := M))
      exact this
    have hScp : IsCompact S := (isCompact_Icc (a := (0 : ℝ)) (b := T)).of_isClosed_subset hScl fun t ht => ht.1
    obtain ⟨τ, hτS, hτmin⟩ := hScp.exists_isLeast ⟨t1, ht1, hle⟩
    have hτ := hτS.1
    have hsubτ : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hNge : ∀ t ∈ Icc (0 : ℝ) τ, M ≤ N t := by
      intro t ht
      by_contra hlt
      have h1 : M ∈ Icc (N t) (N 0) := ⟨(not_le.1 hlt).le, hN0.le⟩
      obtain ⟨q, hq, hqM⟩ := intermediate_value_Icc' ht.1 (hNc.mono ((Icc_subset_Icc_right ht.2).trans hsubτ)) h1
      have hqS : q ∈ S := ⟨hsubτ ⟨hq.1, hq.2.trans ht.2⟩, hqM.le⟩
      have hτq := hτmin hqS
      have : t = τ := le_antisymm ht.2 (hτq.trans hq.2)
      exact hlt (this ▸ (by
        have : q = τ := le_antisymm (hq.2.trans ht.2) hτq
        rw [← this, hqM]))
    have hint : h τ - h 0 = ∫ s in (0 : ℝ)..τ, h' s := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 ?_ ?_ ?_).symm
      · exact fun t ht => ((hhd t (hsubτ ht)).continuousWithinAt).mono hsubτ
      · intro t ht
        have htT : t < T := lt_of_lt_of_le ht.2 hτ.2
        exact (hhd t (hsubτ (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 htT)
      · exact ContinuousOn.intervalIntegrable_of_Icc hτ.1 (hh'c.mono hsubτ)
    have hbound : ‖h τ - h 0‖ ≤ 2 * R / M * (R / c) := by
      rw [hint]
      have h1 : ∀ s ∈ Icc (0 : ℝ) τ, ‖h' s‖ ≤ 2 * R / M * a s := by
        intro s hs
        have hsT := hsubτ hs
        have hw0s := norm_pos_iff.2 (hw0 s hsT)
        have hQs := norm_pos_iff.2 (hQ0 s hsT)
        have hNs := hNge s hs
        simp only [hN] at hNs
        rw [hnsub s hsT, le_div_iff₀ (show 0 < ‖Q s‖ from hQs)] at hNs
        have e : ‖h' s‖ = 2 * A s * ‖Q s‖ / (X s ^ 2 * ‖w s‖) := by
          simp only [hh']
          rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, habs,
            abs_of_pos (hApos s), abs_of_pos (hXpos s), Complex.norm_two, mul_one]
        have hX2 := pow_pos (hXpos s) 2
        have e2 : 2 * R / M * a s = 2 * R * A s / (M * X s ^ 2) := by simp only [ha]; ring
        rw [e, e2, div_le_div_iff₀ (mul_pos hX2 hw0s) (mul_pos hM0 hX2)]
        have h2 : M * ‖Q s‖ ≤ R * ‖w s‖ := hNs.trans (mul_le_mul_of_nonneg_right (hA s hsT) (norm_nonneg _))
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg two_pos.le (hApos s).le) hX2.le)
        linarith
      have h2 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := h')
        (g := fun s => 2 * R / M * a s) hτ.1 (ae_of_all _ fun s hs => h1 s (Ioc_subset_Icc_self hs))
        ((hac.const_mul _).intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (haI τ hτ) (by positivity))
    have h1 : ‖h 0‖ - ‖h τ - h 0‖ ≤ ‖h τ‖ := by
      have := norm_le_insert (h τ) (h 0)
      linarith
    have h2 : ‖h τ‖ - ‖(V τ : ℂ)‖ ≤ N τ := norm_sub_norm_le _ _
    have h3 : ‖(V τ : ℂ)‖ ≤ M := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hVb τ hτ
    have h4 : 2 * R / M * (R / c) < M := by
      have e : 2 * R / M * (R / c) = 2 * R ^ 2 / c / M := by ring
      rw [e, div_lt_iff₀ hM0]
      have e2 : M * M = R ^ 2 * (1 + 4 / c + 4 / c ^ 2) := by rw [hM]; ring
      rw [e2]
      have e3 : 2 * R ^ 2 / c = R ^ 2 * (2 / c) := by ring
      rw [e3]
      refine mul_lt_mul_of_pos_left ?_ (pow_pos hR0 2)
      have e4 : (4 : ℝ) / c = 2 / c + 2 / c := by ring
      have h5 : 0 < 2 / c := by positivity
      have h6 : 0 ≤ 4 / c ^ 2 := by positivity
      linarith
    have h5 := hτS.2
    linarith
  intro t ht
  have h1 := hfar t ht
  have hQt := norm_pos_iff.2 (hQ0 t ht)
  have hQt' : 0 < ‖Q t‖ := hQt
  rw [hnsub t ht, lt_div_iff₀ hQt'] at h1
  have h2 : M * ‖Q t‖ < R * ‖w t‖ :=
    h1.trans_le (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _))
  have h3 : X t - ‖w t‖ ≤ ‖Q t‖ := by
    have h4 := norm_sub_norm_le ((σ * X t : ℝ) : ℂ) (-w t)
    rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs, abs_mul, habs, one_mul,
      abs_of_pos (hXpos t), add_comm _ (w t)] at h4
    exact h4
  have h6 := mul_le_mul_of_nonneg_left h3 hM0.le
  have h7 : R * ‖w t‖ ≤ M * ‖w t‖ := mul_le_mul_of_nonneg_right hRM (norm_nonneg _)
  have h8 : M * X t < M * (2 * ‖w t‖) := by nlinarith
  have := lt_of_mul_lt_mul_left h8 hM0.le
  linarith

/-- Along a forward solution the imaginary part is given by an exponential. -/
theorem im_solution {W : ℝ → ℝ} {z : ℂ} {T : ℝ} {u : ℝ → ℂ} (hu : QuantumZipper.IsForwardSol W z T u)
    (hT : 0 ≤ T) : ∀ t ∈ Icc (0 : ℝ) T, (u t).im = z.im * Real.exp (-∫ s in (0 : ℝ)..t, 2 / ‖u s‖ ^ 2) := by
  set v : ℝ → ℂ := IccExtend hT (restrict (Icc 0 T) u) with hv
  have hvu : ∀ t ∈ Icc (0 : ℝ) T, v t = u t := fun t ht => IccExtend_of_mem hT _ ht
  have hvc : Continuous v := (continuousOn_iff_continuous_restrict.1 hu.1).Icc_extend' (h := hT)
  have hv0 : ∀ t, v t ≠ 0 := fun t => (hu.2 _ (projIcc 0 T hT t).2).1
  have hg : Continuous fun s => 2 / v s := continuous_const.div hvc hv0
  have hg2 : Continuous fun s => 2 / ‖v s‖ ^ 2 :=
    continuous_const.div (hvc.norm.pow 2) fun s => pow_ne_zero 2 (norm_ne_zero_iff.2 (hv0 s))
  set G : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, 2 / v s with hG
  set E : ℝ → ℝ := fun t => (z.im + (G t).im) * Real.exp (∫ s in (0 : ℝ)..t, 2 / ‖v s‖ ^ 2) with hE
  have him : ∀ t ∈ Icc (0 : ℝ) T, (v t).im = z.im + (G t).im := by
    intro t ht
    have h1 := (hu.2 t ht).2
    have h2 : ∫ s in (0 : ℝ)..t, 2 / u s = G t := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      simp only [hvu s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hvu t ht, h1, h2]
    simp
  have hEd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt E 0 (Icc 0 T) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => (G s).im) (2 / v t).im t :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg.integral_hasStrictDerivAt 0 t).hasDerivAt)
    have h2 := ((hg2.integral_hasStrictDerivAt 0 t).hasDerivAt).exp
    refine ((h1.const_add z.im).mul h2).hasDerivWithinAt.congr_deriv ?_
    have h3 : (2 / v t).im = -(2 / ‖v t‖ ^ 2) * (z.im + (G t).im) := by
      rw [← him t ht, ← Complex.normSq_eq_norm_sq, Complex.div_im]
      simp only [Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [h3]; ring
  have hconst : ∀ t ∈ Icc (0 : ℝ) T, E t = E 0 := by
    refine constant_of_has_deriv_right_zero (fun t ht => (hEd t ht).continuousWithinAt) fun t ht => ?_
    exact (hEd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  intro t ht
  have h1 := hconst t ht
  have hE0 : E 0 = z.im := by simp [hE, hG]
  rw [hE0] at h1
  have h2 : ∫ s in (0 : ℝ)..t, 2 / ‖u s‖ ^ 2 = ∫ s in (0 : ℝ)..t, 2 / ‖v s‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [hvu s ⟨hs.1, hs.2.trans ht.2⟩]
  rw [h2, ← hvu t ht, him t ht, Real.exp_neg, eq_mul_inv_iff_mul_eq₀ (Real.exp_pos _).ne']
  exact h1

/-- A point of the half plane whose image at time one is close to a force point is never swallowed. -/
theorem not_swallowed {W F : ℝ → ℝ} (hW : Continuous W) (hF : Continuous F) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hpos : ∀ t, 1 ≤ t → 0 < σ * (W t - F t))
    (hFd : ∀ t, 1 ≤ t → HasDerivWithinAt F (2 / (F t - W t)) (Ici 1) t)
    {X : ℝ → ℝ} (hXdef : ∀ t, X t = σ * (W (1 + max t 0) - F (1 + max t 0)))
    {R c : ℝ} (hR : 1 ≤ R) (hc : 0 < c) (hA : ∀ t, 0 ≤ t → quot X t ≤ R)
    (hI : ∀ T, 0 ≤ T → ∫ s in (0 : ℝ)..T, quot X s / X s ^ 2 ≤ R / c)
    {z : ℂ} (hz : 0 < z.im) {u : ℝ → ℂ} (hu : QuantumZipper.IsForwardSol W z 1 u)
    (hstart : ‖u 1 + ((W 1 - F 1 : ℝ) : ℂ)‖ ≤ X 0 / (3 * (R * (1 + 2 / c)))) :
    QuantumZipper.swallowTime W z = ⊤ := by
  by_contra hfin
  set s : ℝ := (QuantumZipper.swallowTime W z).toReal with hs
  have hsw : QuantumZipper.swallowTime W z = ENNReal.ofReal s := (ENNReal.ofReal_toReal hfin).symm
  have hXc : Continuous X := by
    have e : X = fun t => σ * (W (1 + max t 0) - F (1 + max t 0)) := funext hXdef
    rw [e]
    have hm : Continuous fun t : ℝ => 1 + max t 0 := continuous_const.add (continuous_id.max continuous_const)
    exact ((hW.comp hm).sub (hF.comp hm)).const_mul σ
  have hXpos : ∀ t, 0 < X t := fun t => by
    rw [hXdef]; exact hpos _ (le_add_of_nonneg_right (le_max_right _ _))
  obtain ⟨p, hp, hpmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hu.1.norm
  obtain ⟨q, hq, hqmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).exists_isMinOn
    (nonempty_Icc.2 ENNReal.toReal_nonneg) hXc.continuousOn
  set δ : ℝ := min ‖u p‖ (X q / 2) with hδ
  have hδ0 : 0 < δ := lt_min (norm_pos_iff.2 (hu.2 p hp).1) (half_pos (hXpos q))
  have hlow : ∀ t, 0 ≤ t → t < s → z.im * Real.exp (-(2 / δ ^ 2 * s)) ≤ (QuantumZipper.fwdMap W t z).im := by
    intro t ht0 hts
    have hex : ∃ v, QuantumZipper.IsForwardSol W z t v ∧ ∀ r ∈ Icc (0 : ℝ) t, δ ≤ ‖v r‖ := by
      rcases le_or_gt t 1 with h1 | h1
      · refine ⟨u, QuantumZipper.isForwardSol_restrict hu ht0 h1, fun r hr => ?_⟩
        exact (min_le_left _ _).trans (hpmin ⟨hr.1, hr.2.trans h1⟩)
      have hzK : z ∉ QuantumZipper.fwdHull W t := fun h => by
        have := h.2
        rw [hsw] at this
        exact absurd ((ENNReal.ofReal_le_ofReal_iff ht0).1 this) (not_le.2 hts)
      obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull ht0 (show z ∈ QuantumZipper.H from hz) hzK
      have huv := QuantumZipper.isForwardSol_unique hW hz hu (QuantumZipper.isForwardSol_restrict hv zero_le_one h1.le)
      refine ⟨v, hv, fun r hr => ?_⟩
      rcases le_or_gt r 1 with hr1 | hr1
      · rw [← huv ⟨hr.1, hr1⟩]
        exact (min_le_left _ _).trans (hpmin ⟨hr.1, hr1⟩)
      set T : ℝ := t - 1 with hT
      have hT0 : 0 ≤ T := by rw [hT]; linarith
      have hmaps : MapsTo (fun r : ℝ => 1 + r) (Icc 0 T) (Icc 0 t) := fun r hr =>
        ⟨by linarith [hr.1], by have := hr.2; rw [hT] at this; linarith⟩
      have hXe : ∀ r, 0 ≤ r → ((σ * X r : ℝ) : ℂ) = ((W (1 + r) - F (1 + r) : ℝ) : ℂ) := by
        intro r hr
        rw [hXdef, max_eq_left hr, ← mul_assoc, ← sq, hσ, one_mul]
      have hvim : ∀ r ∈ Icc (0 : ℝ) t, 0 < (v r).im := fun r hr => by
        rw [im_solution hv ht0 r hr]; exact mul_pos hz (Real.exp_pos _)
      set g : ℝ → ℂ := IccExtend ht0 (restrict (Icc 0 t) fun r => 2 / v r) with hg
      have hgc : Continuous g := by
        have : ContinuousOn (fun r => 2 / v r) (Icc 0 t) :=
          continuousOn_const.div hv.1 fun r hr => (hv.2 r hr).1
        exact (continuousOn_iff_continuous_restrict.1 this).Icc_extend' (h := ht0)
      have hgv : ∀ r ∈ Icc (0 : ℝ) t, g r = 2 / v r := fun r hr => IccExtend_of_mem ht0 _ hr
      have hQe : ∀ r ∈ Icc (0 : ℝ) T, v (1 + r) + ((σ * X r : ℝ) : ℂ)
          = z + (∫ x in (0 : ℝ)..(1 + r), g x) - (F (1 + r) : ℂ) := by
        intro r hr
        have h2 := (hv.2 (1 + r) (hmaps hr)).2
        have h3 : ∫ x in (0 : ℝ)..(1 + r), 2 / v x = ∫ x in (0 : ℝ)..(1 + r), g x := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le (hmaps hr).1] at hx
          exact (hgv x ⟨hx.1, hx.2.trans (hmaps hr).2⟩).symm
        rw [hXe r hr.1, ← h3, h2]
        push_cast
        ring
      have key := far_of_start hσ hT0 hR hc hXc hXpos (w := fun r => v (1 + r))
        (hv.1.comp (continuous_const.add continuous_id).continuousOn hmaps)
        (fun r hr => (hv.2 _ (hmaps hr)).1) (fun r hr h0 => by
          have := congrArg Complex.im h0
          simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this
          exact (hvim _ (hmaps hr)).ne' this)
        (fun r hr => by
          have h1r : (1 : ℝ) ≤ 1 + r := le_add_of_nonneg_right hr.1
          have d1 : HasDerivAt (fun x => ∫ y in (0 : ℝ)..(1 + x), g y) (g (1 + r)) r :=
            ((hgc.integral_hasStrictDerivAt 0 (1 + r)).hasDerivAt).comp_const_add 1 r
          have d2 : HasDerivWithinAt (fun x => F (1 + x)) (2 / (F (1 + r) - W (1 + r))) (Icc 0 T) r := by
            have h4 := (hFd (1 + r) h1r).comp r ((hasDerivAt_id r).const_add 1).hasDerivWithinAt
              (s := Icc 0 T) fun x hx => le_add_of_nonneg_right hx.1
            simpa [Function.comp_def] using h4
          have d3 := (d1.const_add z).hasDerivWithinAt.sub d2.ofReal_comp
          have d4 := d3.congr_of_mem (f₁ := fun x => v (1 + x) + ((σ * X x : ℝ) : ℂ)) (fun x hx => hQe x hx) hr
          refine d4.congr_deriv ?_
          have e : F (1 + r) - W (1 + r) = -(σ * X r) := by
            rw [hXdef, max_eq_left hr.1, ← mul_assoc, ← sq, hσ]; ring
          have e2 : (2 : ℝ) / -(σ * X r) = -(σ * (2 / X r)) := by
            have hσi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← sq, hσ])
            rw [div_neg, div_eq_mul_inv, mul_inv, hσi]; ring
          rw [hgv _ (hmaps hr), e, e2]
          push_cast
          ring)
        (fun r hr => hA r hr.1) (hI T hT0) (by
          have : v (1 + 0) = u 1 := by rw [add_zero]; exact (huv ⟨zero_le_one, le_rfl⟩).symm
          have e := hXe 0 le_rfl
          rw [add_zero] at e
          rw [this, e]
          exact hstart)
      have hr' : r - 1 ∈ Icc (0 : ℝ) T := ⟨by linarith, by rw [hT]; linarith [hr.2]⟩
      have h5 := key (r - 1) hr'
      simp only [add_sub_cancel] at h5
      have h6 : X q ≤ X (r - 1) := hqmin ⟨hr'.1, by linarith [hr.2]⟩
      exact (min_le_right _ _).trans (le_trans (by linarith) h5)
    obtain ⟨v, hv, hvδ⟩ := hex
    rw [QuantumZipper.fwdMap_eq hW hz hv ⟨ht0, le_rfl⟩, im_solution hv ht0 t ⟨ht0, le_rfl⟩]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hz.le
    have hc1 : ContinuousOn (fun r => 2 / ‖v r‖ ^ 2) (Icc 0 t) :=
      continuousOn_const.div (hv.1.norm.pow 2) fun r hr => pow_ne_zero 2 (norm_ne_zero_iff.2 (hv.2 r hr).1)
    have h1 := intervalIntegral.integral_mono_on (μ := volume) ht0 (hc1.intervalIntegrable_of_Icc ht0)
      (intervalIntegrable_const (c := 2 / δ ^ 2)) fun r hr =>
        div_le_div_of_nonneg_left two_pos.le (pow_pos hδ0 2) (pow_le_pow_left₀ hδ0.le (hvδ r hr) 2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hts.le (by positivity)
  obtain ⟨t, ht0, hts, hlt⟩ := QuantumZipper.FwdClock.exists_im_fwdMap_lt_of_swallowTime hW hz hsw
    (mul_pos hz (Real.exp_pos (-(2 / δ ^ 2 * s))))
  exact absurd (hlow t ht0 hts) (not_le.2 hlt)

end MoT.Num.N11_7
