import MoT.Num.N14_Aux

/-!
# Two elementary bounds for the mean of the contact measure

The Gaussian sum bound over dyadic scales and the count of long gaps by the points of a mesh.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.N14

/-- A primitive of `exp (-|r|)`. -/
private def phi (r : ℝ) : ℝ := if r ≤ 0 then Real.exp r else 2 - Real.exp (-r)

private theorem phi_nonneg (r : ℝ) : 0 ≤ phi r := by
  unfold phi; split
  · exact (Real.exp_pos _).le
  · have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith

private theorem phi_le_two (r : ℝ) : phi r ≤ 2 := by
  unfold phi; split
  next h => have := Real.exp_le_one_iff.2 h; linarith
  next => have := Real.exp_pos (-r); linarith

private theorem phi_incr (r : ℝ) {e : ℝ} (he : 0 ≤ e) :
    Real.exp (-|r|) * (1 - Real.exp (-e)) ≤ phi (r + e) - phi r := by
  unfold phi
  rcases le_or_gt r 0 with hr | hr
  · rw [abs_of_nonpos hr, neg_neg, if_pos hr]
    split
    next h =>
      rw [Real.exp_add]
      have h1 : 2 ≤ Real.exp e + Real.exp (-e) := by
        have := Real.add_one_le_exp e
        have := Real.add_one_le_exp (-e)
        linarith
      nlinarith [Real.exp_pos r]
    next h =>
      have hx : 0 < Real.exp r := Real.exp_pos r
      have hx1 : Real.exp r ≤ 1 := Real.exp_le_one_iff.2 hr
      have hyx : Real.exp (-e) ≤ Real.exp r := Real.exp_le_exp.2 (by linarith [not_le.1 h])
      have e1 : Real.exp (-(r + e)) = Real.exp (-e) / Real.exp r := by
        rw [← Real.exp_sub]; ring_nf
      rw [e1]
      have h2 : Real.exp (-e) / Real.exp r ≤ 2 - 2 * Real.exp r + Real.exp r * Real.exp (-e) := by
        rw [div_le_iff₀ hx]
        nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hyx), mul_nonneg hx.le (sq_nonneg (1 - Real.exp r)),
          mul_nonneg (mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hyx)) hx.le]
      nlinarith
  · rw [abs_of_pos hr, if_neg (not_le.2 hr), if_neg (not_le.2 (by linarith : 0 < r + e))]
    have : Real.exp (-(r + e)) = Real.exp (-r) * Real.exp (-e) := by rw [← Real.exp_add]; ring_nf
    rw [this]; linarith

/-- The densities of a Brownian motion with drift, taken at the integer times, have a bounded sum. -/
theorem sum_drift_le {κ : ℝ} (hκ : 0 < κ) (N : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (√(j + 1 : ℝ))⁻¹ * Real.exp (-(κ * ((j + 1 : ℝ) - N) ^ 2 / (j + 1))) ≤
      12 * Real.exp (1 / (4 * κ)) := by
  set M := max N 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  let r : ℕ → ℝ := fun j => √(j + 1 : ℝ) - M / √(j + 1 : ℝ)
  have key : ∀ j : ℕ, (√(j + 1 : ℝ))⁻¹ * Real.exp (-(κ * ((j + 1 : ℝ) - N) ^ 2 / (j + 1))) ≤
      6 * Real.exp (1 / (4 * κ)) * (phi (r (j + 1)) - phi (r j)) := by
    intro j
    have ht : (0 : ℝ) < j + 1 := by positivity
    set s := √(j + 1 : ℝ) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 ht
    have hss : s ^ 2 = j + 1 := Real.sq_sqrt ht.le
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) j])
    set s' := √((j + 1 : ℕ) + 1 : ℝ) with hs'
    have hss' : s' ^ 2 = j + 2 := by
      rw [hs', Real.sq_sqrt (by positivity)]; push_cast; ring
    have hs'0 : 0 < s' := Real.sqrt_pos.2 (by positivity)
    have hle : s ≤ s' := Real.sqrt_le_sqrt (by push_cast; linarith)
    have h2s : s' ≤ 2 * s := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    set δ := r (j + 1) - r j with hδ
    have hrj : r j = s - M / s := rfl
    have hrj1 : r (j + 1) = s' - M / s' := rfl
    have hδ0 : 1 / (3 * s) ≤ δ := by
      have h1 : M / s' ≤ M / s := div_le_div_of_nonneg_left hM0 hs0 hle
      have h2 : 1 / (3 * s) ≤ s' - s := by
        rw [div_le_iff₀ (by positivity)]
        have : (s' - s) * (s' + s) = 1 := by nlinarith
        nlinarith [sub_nonneg.2 hle]
      rw [hδ, hrj, hrj1]; linarith
    have hδpos : 0 ≤ δ := le_trans (by positivity) hδ0
    have hexp : 1 / (6 * s) ≤ 1 - Real.exp (-δ) := by
      set e := 1 / (3 * s) with he
      have he0 : 0 < e := by positivity
      have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; linarith
      have h1 : Real.exp (-δ) ≤ Real.exp (-e) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-e) ≤ 1 / (1 + e) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp e])
      have h3 : e / 2 ≤ 1 - 1 / (1 + e) := by
        rw [le_sub_comm, div_le_iff₀ (by positivity)]
        nlinarith
      have h4 : 1 / (6 * s) = e / 2 := by rw [he]; field_simp; ring
      linarith
    have hgauss : Real.exp (-(κ * ((j + 1 : ℝ) - N) ^ 2 / (j + 1))) ≤ Real.exp (1 / (4 * κ)) * Real.exp (-|r j|) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : (r j) ^ 2 ≤ ((j + 1 : ℝ) - N) ^ 2 / (j + 1) := by
        have e1 : (r j) ^ 2 = ((j + 1 : ℝ) - M) ^ 2 / (j + 1) := by
          rw [hrj, ← hss]; field_simp
        rw [e1]
        refine div_le_div_of_nonneg_right ?_ ht.le
        rcases le_total N 0 with h | h
        · rw [hM, max_eq_right h]; nlinarith [mul_nonneg ht.le (neg_nonneg.2 h)]
        · rw [hM, max_eq_left h]
      have h2 : |r j| - 1 / (4 * κ) ≤ κ * (r j) ^ 2 := by
        have h3 : 0 ≤ κ * (|r j| - 1 / (2 * κ)) ^ 2 := by positivity
        have h4 : κ * (|r j| - 1 / (2 * κ)) ^ 2 = κ * (r j) ^ 2 - |r j| + 1 / (4 * κ) := by
          rw [← sq_abs (r j)]; field_simp; ring
        linarith
      have h5 := mul_le_mul_of_nonneg_left h1 hκ.le
      rw [mul_div_assoc]
      linarith
    have hinc := phi_incr (r j) hδpos
    rw [show r j + δ = r (j + 1) by rw [hδ]; ring] at hinc
    have h6 : Real.exp (-|r j|) * (1 / (6 * s)) ≤ phi (r (j + 1)) - phi (r j) :=
      le_trans (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le) hinc
    calc s⁻¹ * Real.exp (-(κ * ((j + 1 : ℝ) - N) ^ 2 / (j + 1)))
        ≤ s⁻¹ * (Real.exp (1 / (4 * κ)) * Real.exp (-|r j|)) :=
          mul_le_mul_of_nonneg_left hgauss (inv_nonneg.2 hs0.le)
      _ = 6 * Real.exp (1 / (4 * κ)) * (Real.exp (-|r j|) * (1 / (6 * s))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  refine le_trans (Finset.sum_le_sum fun j _ => key j) ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => phi (r j))]
  have h1 := phi_le_two (r n)
  have h2 := phi_nonneg (r 0)
  have h3 := Real.exp_pos (1 / (4 * κ))
  nlinarith

/-- **The Gaussian sum bound.** With `d = m a - σ² a² / 2`, `0 < a < 1` and positive tilted speed `m - σ² a`, the means of
`1 ∧ A e^{-m t + σ B_t}` at the times `t = j h`, weighted by `e^{d t}`, add to at most a multiple of `A ^ a`. -/
theorem gauss_sum {a m σ h d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hσ : 0 < σ) (hh : 0 < h) (hv : 0 < m - σ ^ 2 * a)
    (hd : d = m * a - σ ^ 2 * a ^ 2 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A →
      ∑' j : ℕ, ENNReal.ofReal (Real.exp (d * (j * h))) *
          ∫⁻ z, ENNReal.ofReal (min 1 (A * Real.exp (-m * (j * h) + z))) ∂gaussianReal 0 (σ ^ 2 * (j * h)).toNNReal ≤
        ENNReal.ofReal (C * A ^ a) := by
  set v := m - σ ^ 2 * a with hvdef
  set g : ℝ → ℝ := fun y => min (Real.exp (-a * y)) (Real.exp ((1 - a) * y)) with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => le_min (Real.exp_pos _).le (Real.exp_pos _).le
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hgm : Measurable fun y => ENNReal.ofReal (g y) := hgc.measurable.ennreal_ofReal
  have hgi : Integrable g := by
    have h1 : IntegrableOn g (Iic 0) :=
      Integrable.mono' (integrableOn_exp_mul_Iic (by linarith : 0 < 1 - a) 0) hgc.aestronglyMeasurable
        (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hg0 y)]; exact min_le_right _ _)
    have h2 : IntegrableOn g (Ioi 0) :=
      Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0) hgc.aestronglyMeasurable
        (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hg0 y)]; exact min_le_left _ _)
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact h1.union h2
  set G := ∫ y, g y with hG
  have hGnn : 0 ≤ G := integral_nonneg hg0
  have hGl : ∫⁻ y, ENNReal.ofReal (g y) = ENNReal.ofReal G :=
    (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)).symm
  set κ := v ^ 2 * h / (2 * σ ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  set K := (√(2 * π * σ ^ 2 * h))⁻¹ * (12 * Real.exp (1 / (4 * κ))) with hK
  have hK0 : 0 < K := by
    have : 0 < 2 * π * σ ^ 2 * h := by positivity
    have := Real.sqrt_pos.2 this
    positivity
  refine ⟨1 + K * G, by positivity, fun A hA => ?_⟩
  set l := Real.log A with hl
  have hAa : A ^ a = Real.exp (a * l) := by rw [Real.rpow_def_of_pos hA, mul_comm]
  have hAl : A = Real.exp l := (Real.exp_log hA).symm
  have hmin : ∀ x : ℝ, min 1 (Real.exp x) = Real.exp (a * x) * g x := by
    intro x
    rw [hg]; dsimp only
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add,
      show a * x + -a * x = 0 by ring, show a * x + (1 - a) * x = x by ring, Real.exp_zero]
  -- the term at time zero
  have h0 : ENNReal.ofReal (Real.exp (d * ((0 : ℕ) * h))) *
      ∫⁻ z, ENNReal.ofReal (min 1 (A * Real.exp (-m * ((0 : ℕ) * h) + z))) ∂gaussianReal 0 (σ ^ 2 * ((0 : ℕ) * h)).toNNReal ≤
      ENNReal.ofReal (A ^ a) := by
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, Real.toNNReal_zero,
      gaussianReal_zero_var, lintegral_dirac, zero_add, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : min 1 A = A ^ a * g l := by
      conv_lhs => rw [hAl]
      rw [hmin, hAa]
    rw [h1]
    refine mul_le_of_le_one_right (Real.rpow_nonneg hA.le _) ?_
    rcases le_total 0 l with h | h
    · exact le_trans (min_le_left _ _) (Real.exp_le_one_iff.2 (by nlinarith))
    · exact le_trans (min_le_right _ _) (Real.exp_le_one_iff.2 (by nlinarith))
  -- the terms at positive times, after the exponential tilt
  have hterm : ∀ j : ℕ, ENNReal.ofReal (Real.exp (d * ((j + 1 : ℕ) * h))) *
      ∫⁻ z, ENNReal.ofReal (min 1 (A * Real.exp (-m * ((j + 1 : ℕ) * h) + z)))
        ∂gaussianReal 0 (σ ^ 2 * ((j + 1 : ℕ) * h)).toNNReal =
      ENNReal.ofReal (A ^ a) * ∫⁻ y, gaussianPDF (l - v * ((j + 1 : ℕ) * h)) (σ ^ 2 * ((j + 1 : ℕ) * h)).toNNReal y *
        ENNReal.ofReal (g y) := by
    intro j
    set t : ℝ := (j + 1 : ℕ) * h with ht
    have ht0 : 0 < t := by rw [ht]; positivity
    have hs0 : 0 < σ ^ 2 * t := by positivity
    have hsne : (σ ^ 2 * t).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hs0
    have hsc : ((σ ^ 2 * t).toNNReal : ℝ) = σ ^ 2 * t := Real.coe_toNNReal _ hs0.le
    rw [gaussianReal_of_var_ne_zero _ hsne, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (by fun_prop), ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul (by fun_prop)),
      ← lintegral_const_mul (ENNReal.ofReal (A ^ a))
        (f := fun y => gaussianPDF (l - v * t) (σ ^ 2 * t).toNNReal y * ENNReal.ofReal (g y))
        ((measurable_gaussianPDF _ _).mul hgm)]
    rw [← lintegral_add_left_eq_self (μ := volume) (fun y => ENNReal.ofReal (A ^ a) *
      (gaussianPDF (l - v * t) (σ ^ 2 * t).toNNReal y * ENNReal.ofReal (g y))) (l - m * t)]
    refine lintegral_congr fun z => ?_
    have hF : min 1 (A * Real.exp (-m * t + z)) = Real.exp (a * (l - m * t + z)) * g (l - m * t + z) := by
      rw [← hmin]
      conv_lhs => rw [hAl, ← Real.exp_add]
      ring_nf
    have hpdf : Real.exp (d * t) * (gaussianPDFReal 0 (σ ^ 2 * t).toNNReal z * Real.exp (a * (l - m * t + z))) =
        A ^ a * gaussianPDFReal (l - v * t) (σ ^ 2 * t).toNNReal (l - m * t + z) := by
      have e1 : d * t + (-(z - 0) ^ 2 / (2 * (σ ^ 2 * t)) + a * (l - m * t + z)) =
          a * l + -(l - m * t + z - (l - v * t)) ^ 2 / (2 * (σ ^ 2 * t)) := by
        have hσt : σ ^ 2 * t ≠ 0 := hs0.ne'
        have hσ' : σ ≠ 0 := hσ.ne'
        have ht' : t ≠ 0 := ht0.ne'
        rw [hd, hvdef]; field_simp; ring
      have e2 := congrArg Real.exp e1
      simp only [Real.exp_add] at e2
      simp only [gaussianPDFReal, hsc, hAa]
      linear_combination (√(2 * π * (σ ^ 2 * t)))⁻¹ * e2
    have hp0 := gaussianPDFReal_nonneg 0 (σ ^ 2 * t).toNNReal z
    simp only [Pi.mul_apply, gaussianPDF]
    rw [hF, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    congr 1
    linear_combination g (l - m * t + z) * hpdf
  -- the sum of the densities
  have hdens : ∀ y : ℝ, ∑' j : ℕ, gaussianPDF (l - v * ((j + 1 : ℕ) * h)) (σ ^ 2 * ((j + 1 : ℕ) * h)).toNNReal y ≤
      ENNReal.ofReal K := by
    intro y
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : ∀ j : ℕ, gaussianPDFReal (l - v * ((j + 1 : ℕ) * h)) (σ ^ 2 * ((j + 1 : ℕ) * h)).toNNReal y =
        (√(2 * π * σ ^ 2 * h))⁻¹ * ((√(j + 1 : ℝ))⁻¹ *
          Real.exp (-(κ * ((j + 1 : ℝ) - (l - y) / (v * h)) ^ 2 / (j + 1)))) := by
      intro j
      have ht : (0 : ℝ) < j + 1 := by positivity
      have hsc : ((σ ^ 2 * ((j + 1 : ℕ) * h)).toNNReal : ℝ) = σ ^ 2 * ((j + 1) * h) := by
        rw [Real.coe_toNNReal _ (by positivity)]; push_cast; ring
      simp only [gaussianPDFReal, hsc]
      rw [show 2 * π * (σ ^ 2 * ((j + 1) * h)) = (2 * π * σ ^ 2 * h) * (j + 1) by ring,
        Real.sqrt_mul (by positivity), mul_inv, mul_assoc]
      congr 3
      have hv' : v ≠ 0 := hv.ne'
      have hh' : h ≠ 0 := hh.ne'
      have hσ' : σ ≠ 0 := hσ.ne'
      have ht' : (j : ℝ) + 1 ≠ 0 := ht.ne'
      rw [hκ]; push_cast; field_simp; ring
    simp only [key]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_drift_le hκ0 _ _) (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [tsum_eq_zero_add' ENNReal.summable]
  have hsum : ∑' j : ℕ, ENNReal.ofReal (Real.exp (d * ((j + 1 : ℕ) * h))) *
      ∫⁻ z, ENNReal.ofReal (min 1 (A * Real.exp (-m * ((j + 1 : ℕ) * h) + z)))
        ∂gaussianReal 0 (σ ^ 2 * ((j + 1 : ℕ) * h)).toNNReal ≤ ENNReal.ofReal (A ^ a) * ENNReal.ofReal (K * G) := by
    simp only [hterm]
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum
      (f := fun (j : ℕ) y => gaussianPDF (l - v * ((j + 1 : ℕ) * h)) (σ ^ 2 * ((j + 1 : ℕ) * h)).toNNReal y *
        ENNReal.ofReal (g y))
      fun j => ((measurable_gaussianPDF _ _).mul hgm).aemeasurable]
    refine mul_le_mul_right ?_ _
    simp only [ENNReal.tsum_mul_right]
    refine le_trans (lintegral_mono fun y => mul_le_mul_left (hdens y) _) (le_of_eq ?_)
    rw [lintegral_const_mul _ hgm, hGl, ← ENNReal.ofReal_mul hK0.le]
  refine le_trans (add_le_add h0 hsum) (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _),
    ← ENNReal.ofReal_add (Real.rpow_nonneg hA.le _) (mul_nonneg (Real.rpow_nonneg hA.le _) (mul_nonneg hK0.le hGnn))]
  congr 1; ring

/-- **Long gaps are counted on a mesh.** The gaps of length more than `δ` that start in `[x, y]` are at most as many as the
points `x + k δ / 2` of the mesh that lie within `δ / 2` of `E`. -/
theorem encard_gaps_le (E : Set ℝ) {x y δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    {g : ℝ × ℝ | RealGap E g.1 g.2 ∧ δ < g.2 - g.1 ∧ g.1 ∈ Icc x y}.encard ≤
      {k : ℕ | k ≤ ⌊(y - x) / (δ / 2)⌋₊ ∧ ∃ z ∈ E, |z - (x + k * (δ / 2))| ≤ δ / 2}.encard := by
  have h2 : 0 < δ / 2 := by positivity
  refine Set.encard_le_encard_of_injOn (f := fun g : ℝ × ℝ => ⌊(g.1 - x) / (δ / 2)⌋₊) ?_ ?_
  · rintro g ⟨hg, -, hgx, hgy⟩
    have hgE : g.1 ∈ E := hg.2.2.1.resolve_left (fun h => by linarith)
    have hq : 0 ≤ (g.1 - x) / (δ / 2) := div_nonneg (by linarith) h2.le
    refine ⟨Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) h2.le), ?_⟩
    have h3 := Nat.floor_le hq
    have h4 := Nat.lt_floor_add_one ((g.1 - x) / (δ / 2))
    rw [le_div_iff₀ h2] at h3
    rw [div_lt_iff₀ h2] at h4
    refine ⟨g.1, hgE, ?_⟩
    rw [abs_le]
    constructor <;> nlinarith
  · rintro g ⟨hg, hgl, hgx, -⟩ g' ⟨hg', hgl', hgx', -⟩ he
    have sep : ∀ p q : ℝ × ℝ, RealGap E p.1 p.2 → δ < p.2 - p.1 → x ≤ p.1 → RealGap E q.1 q.2 → p.1 < q.1 →
        ⌊(p.1 - x) / (δ / 2)⌋₊ < ⌊(q.1 - x) / (δ / 2)⌋₊ := by
      intro p q hp hpl hpx hq hlt
      have h1 := hp.right_le hq hlt
      have h3 : (p.1 - x) / (δ / 2) + 1 ≤ (q.1 - x) / (δ / 2) := by
        rw [div_add_one h2.ne', div_le_div_iff_of_pos_right h2]; linarith
      have h4 := Nat.floor_le_floor h3
      rw [Nat.floor_add_one (div_nonneg (by linarith) h2.le)] at h4
      omega
    rcases lt_trichotomy g.1 g'.1 with h | h | h
    · exact absurd he (sep g g' hg hgl hgx hg' h).ne
    · exact Prod.ext h ((h ▸ hg).right_unique hg')
    · exact absurd he (sep g' g hg' hgl' hgx' hg h).ne'

end MoT.N14
