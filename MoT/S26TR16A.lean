import MoT.S24JA

/-!
# 26.Tr16, part A: the law of the lifetime

`life_mass`: the density `Sk24.lifeDens` has mass one (as in `Sk24Test`, which imports join files). `life_map`: the lifetime of the excursion to `(0,l)`,
as a number in `[0,∞]`, has this density (24.J2). `life_scale`: at size `l` it is `l²` times the one at size one (24.J1). `dens_moment`, `dens_atom`:
moments of order `q < p`, no atoms.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26TR16

open MoT.Lev MoT.Sk24
open MoT.S02C9 (Mk)

/-- The density of the lifetime has the total mass one. -/
theorem life_mass {p r : ℝ} (hp : 0 < p) (hr : 0 < r) : ∫ t in Ioi (0 : ℝ), lifeDens p r t = 1 := by
  have h1 := integral_comp_rpow_Ioi (fun y : ℝ => y ^ (p - 1) * Real.exp (-(r ^ 2 / 2 * y))) (p := -1) (by norm_num)
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi hp (r := r ^ 2 / 2) (by positivity)
  rw [h2] at h1
  have e : ∀ t ∈ Ioi (0 : ℝ), lifeDens p r t = (π * bConst p / 2 * r ^ (2 * p)) *
      ((|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • ((t ^ (-1 : ℝ)) ^ (p - 1) * Real.exp (-(r ^ 2 / 2 * t ^ (-1 : ℝ))))) := fun t ht => by
    have ht : 0 < t := ht
    rw [← Real.rpow_mul ht.le, lifeDens, abs_neg, abs_one, one_mul, smul_eq_mul, ← mul_assoc (t ^ _), ← Real.rpow_add ht,
      show (-1 : ℝ) - 1 + -1 * (p - 1) = -p - 1 by ring, Real.rpow_neg_one, show -r ^ 2 / (2 * t) = -(r ^ 2 / 2 * t⁻¹) by field_simp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h1, bConst, Real.Gamma_add_one hp.ne',
    Real.div_rpow one_pos.le (by positivity), Real.one_rpow, Real.div_rpow (by positivity) two_pos.le, Real.rpow_mul hr.le, Real.rpow_two]
  have a1 : (r ^ 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have a2 : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have a3 := (Real.Gamma_pos_of_pos hp).ne'
  have a4 := Real.pi_pos.ne'
  field_simp

/-- The law on `(0,∞)` with the density of the lifetime. -/
def densLaw (p r : ℝ) : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal (lifeDens p r t)

theorem measurable_dens (p r : ℝ) : Measurable (lifeDens p r) := by unfold lifeDens; fun_prop

theorem bConst_pos {p : ℝ} (hp : 0 < p) : 0 < bConst p := by
  have h := life_mass hp one_pos
  by_contra h0
  have h1 : ∀ t ∈ Ioi (0 : ℝ), lifeDens p 1 t ≤ 0 := fun t ht => by
    have ht : 0 < t := ht
    have a : 0 ≤ t ^ (-p - 1) * (1 : ℝ) ^ (2 * p) * Real.exp (-1 ^ 2 / (2 * t)) := by positivity
    have b : π * bConst p / 2 ≤ 0 := by nlinarith [Real.pi_pos, not_lt.1 h0]
    calc lifeDens p 1 t = π * bConst p / 2 * (t ^ (-p - 1) * (1 : ℝ) ^ (2 * p) * Real.exp (-1 ^ 2 / (2 * t))) := by unfold lifeDens; ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg b a
  linarith [setIntegral_nonpos (μ := volume) measurableSet_Ioi h1]

theorem dens_nonneg {p r t : ℝ} (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) : 0 ≤ lifeDens p r t := by
  have := bConst_pos hp
  unfold lifeDens; positivity

theorem densLaw_univ {p r : ℝ} (hp : 0 < p) (hr : 0 < r) : densLaw p r univ = 1 := by
  have h := life_mass hp hr
  rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal, h, ENNReal.ofReal_one]
  · by_contra h1
    rw [integral_undef h1] at h
    exact zero_ne_one h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using dens_nonneg hp hr ht

/-- Moments of order `q < p`: `t^q` times the density is a multiple of the density for `p - q`. -/
theorem dens_moment {p r q : ℝ} (hq : q < p) (hq0 : 0 < q) (hr : 0 < r) :
    ∫⁻ x, x ^ q ∂(densLaw p r).map ENNReal.ofReal < ⊤ := by
  have hp : 0 < p - q := sub_pos.2 hq
  rw [lintegral_map (f := fun x : ℝ≥0∞ => x ^ q) (measurable_id.pow_const q) ENNReal.measurable_ofReal, densLaw,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_dens p r).ennreal_ofReal ((ENNReal.measurable_ofReal).pow_const q)]
  have hb := bConst_pos hp
  set C : ℝ := π * bConst p / 2 * r ^ (2 * p) / (π * bConst (p - q) / 2 * r ^ (2 * (p - q)))
  have e : ∀ t ∈ Ioi (0 : ℝ), ((fun t => ENNReal.ofReal (lifeDens p r t)) * fun t => ENNReal.ofReal t ^ q) t =
      ENNReal.ofReal C * ENNReal.ofReal (lifeDens (p - q) r t) := fun t ht => by
    have ht : 0 < t := ht
    have h1 := dens_nonneg (hq0.trans hq) hr ht
    have hr' := Real.rpow_pos_of_pos hr (2 * (p - q))
    have hC : 0 ≤ C := by
      have := bConst_pos (hq0.trans hq)
      positivity
    show ENNReal.ofReal _ * ENNReal.ofReal t ^ q = _
    rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hC]
    congr 1
    have h2 : t ^ (-(p - q) - 1) = t ^ (-p - 1) * t ^ q := by rw [← Real.rpow_add ht]; congr 1; ring
    have h3 := Real.pi_pos.ne'
    simp only [lifeDens, C, h2]
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul _ (measurable_dens _ _).ennreal_ofReal]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have h4 := densLaw_univ hp hr
  rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ] at h4
  rw [h4]; exact ENNReal.one_lt_top

/-- The law has no atoms. -/
theorem dens_atom (p r : ℝ) (c : ℝ≥0∞) : (densLaw p r).map ENNReal.ofReal {c} = 0 := by
  rw [Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton c)]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (ENNReal.measurable_ofReal (measurableSet_singleton c))]
  refine Subsingleton.measure_zero (fun s hs t ht => ?_) _
  have h : ENNReal.ofReal s = ENNReal.ofReal t := (show ENNReal.ofReal s = c from hs.1).trans (show ENNReal.ofReal t = c from ht.1).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (le_of_lt hs.2) (le_of_lt ht.2)).1 h

/-! ## The excursion -/

variable {σ ρ : ℝ}

theorem whiten_pos (hσ : 0 < σ) {l : ℝ} (hl : 0 < l) : 0 < ‖whiten σ ρ (0, l)‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have h2 : (whiten σ ρ (0, l)).im = l / σ := by
    unfold whiten
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  rw [h] at h2
  exact (div_pos hl hσ).ne h2

theorem expo_pos' (hρ : 0 < ρ ∧ ρ < 1) : 0 < expo ρ := by
  have := S02C9.expo_gt ⟨by linarith [hρ.1], hρ.2⟩
  linarith

theorem measurable_life : Measurable fun q : Mk => (q.2 : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp measurable_snd

/-- **Scaling of the lifetime**, from 24.J1. -/
theorem life_scale (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {l : ℝ} (hl : 0 < l) :
    (coneExc σ ρ (0, l)).map (fun q => (q.2 : ℝ≥0∞)) =
      ((coneExc σ ρ (0, 1)).map fun q => (q.2 : ℝ≥0∞)).map fun x => ENNReal.ofReal (l ^ 2) * x := by
  rw [((S24J.n24_J1 hσ hρ).1 l hl).2, Measure.map_map measurable_life (S02C9.measurable_scaleMark _),
    Measure.map_map (measurable_const_mul _) measurable_life]
  congr 1
  funext q
  show ((l.toNNReal ^ 2 * q.2 : ℝ≥0) : ℝ≥0∞) = _
  rw [ENNReal.coe_mul, ENNReal.ofReal_pow hl.le]; rfl

end MoT.S26TR16
