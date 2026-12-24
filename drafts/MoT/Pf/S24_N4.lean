import MoT.Pf.S24_N4a
import MoT.Pf.S24_RecPot

/-!
24.N4, second part: the integrals, the tail of `Y` and the limit law of `(X, Y/R)` under `ℙ°`. The calculus needs nothing; the
statements about `ℙ°` take the end density of Lemma 24.1 as a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec24Rec
open scoped NNReal ENNReal Real

namespace MoT.Sec24N4

/-! ### The integrals -/

private lemma measurable_potDens (p : ℝ) : Measurable (potDens p) := by
  unfold potDens harm
  exact ((measurable_norm.pow_const _).mul (Real.measurable_sin.comp (measurable_const.mul Complex.measurable_arg))
    |>.const_mul _).div (measurable_norm.pow_const _)

private lemma measurable_potDens_whiten (σ ρ p : ℝ) : Measurable fun q : ℝ × ℝ => potDens p (whiten σ ρ q) := by
  have h : Continuous (whiten σ ρ) := by unfold whiten; fun_prop
  exact (measurable_potDens p).comp h.measurable

/-- The two half lines `x > 0` and `l > 1`. -/
private def base : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 1))

private lemma base_eq : base = volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (1 : ℝ)) := by
  rw [base, Measure.prod_restrict]; rfl

private lemma ae_base : ∀ᵐ z ∂base, 0 < z.1 ∧ 1 < z.2 := by
  rw [base_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz
  exact ⟨hz.1, hz.2⟩

/-- The density of `(x, y/R)` without the factor `R^{1-p}`. -/
private def dens (σ ρ R : ℝ) (z : ℝ × ℝ) : ℝ :=
  R ^ (expo ρ + 1) * z.2 * Real.exp (-z.1) * potDens (expo ρ) (whiten σ ρ (z.1, R * z.2))

private def densLim (ρ κ : ℝ) (z : ℝ × ℝ) : ℝ := κ * (z.1 * Real.exp (-z.1) * z.2 ^ (-expo ρ))

private lemma measurable_dens (σ ρ R : ℝ) : Measurable (dens σ ρ R) := by
  unfold dens
  exact ((measurable_snd.const_mul _).mul (Real.measurable_exp.comp measurable_fst.neg)).mul
    ((measurable_potDens_whiten σ ρ _).comp (measurable_fst.prodMk (measurable_snd.const_mul R)))

private lemma one_lt_expo {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : 1 < expo ρ ∧ expo ρ < 2 := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hθ := angle_mem hρ'
  have h : π / 2 < angle ρ := by
    have hc : Real.cos (angle ρ) < 0 := by rw [cos_angle hρ']; linarith [hρ.1]
    by_contra hle
    rw [not_lt] at hle
    exact absurd hc (not_lt.2 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hle⟩))
  refine ⟨(one_lt_div hθ.1).2 hθ.2, (div_lt_iff₀ hθ.1).2 (by linarith)⟩

private lemma integrable_first : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-x) = 1 := by
  have e : EqOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 : ℝ) - 1)) (fun x => x * Real.exp (-x)) (Ioi 0) := fun x _ => by
    norm_num [mul_comm]
  refine ⟨(Real.GammaIntegral_convergent two_pos).congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, ← Real.Gamma_eq_integral two_pos, Real.Gamma_two]

private lemma integrable_second {p : ℝ} (hp : 1 < p) : IntegrableOn (fun l : ℝ => l ^ (-p)) (Ioi 1) ∧
    ∫ l in Ioi (1 : ℝ), l ^ (-p) = (p - 1)⁻¹ := by
  refine ⟨integrableOn_Ioi_rpow_of_lt (by linarith) one_pos, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow, show -p + 1 = -(p - 1) by ring, neg_div_neg_eq,
    one_div]

private lemma integrable_densLim {ρ : ℝ} (hp : 1 < expo ρ) (κ : ℝ) :
    Integrable (densLim ρ κ) base ∧ ∫ z, densLim ρ κ z ∂base = κ / (expo ρ - 1) := by
  refine ⟨(integrable_first.1.mul_prod (integrable_second hp).1).const_mul κ, ?_⟩
  unfold densLim base
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x * Real.exp (-x)) (fun l : ℝ => l ^ (-expo ρ)),
    integrable_first.2, (integrable_second hp).2, one_mul, div_eq_mul_inv]

/-- Dominated convergence: the densities converge in `L¹`. -/
private lemma tendsto_dens {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ R : ℝ, 0 < R → Integrable (dens σ ρ R) base ∧ ∀ᵐ z ∂base, 0 ≤ dens σ ρ R z) ∧
      Tendsto (fun R => ∫ z, |dens σ ρ R z - densLim ρ κ z| ∂base) atTop (𝓝 0) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hp := (one_lt_expo hρ).1
  obtain ⟨c, C, hc, hC, hb⟩ := potDens_whiten_bounds hσ hρ'
  obtain ⟨κ, hκ, hlim⟩ := potDens_whiten_side hσ hρ'
  set p := expo ρ with hpdef
  have hbound : ∀ R : ℝ, 0 < R → ∀ z : ℝ × ℝ, 0 < z.1 → 1 < z.2 →
      0 ≤ dens σ ρ R z ∧ dens σ ρ R z ≤ densLim ρ C z := by
    intro R hR z hx hl
    have hl0 : 0 < z.2 := one_pos.trans hl
    have hy : 0 < R * z.2 := mul_pos hR hl0
    obtain ⟨h1, h2⟩ := hb z.1 (R * z.2) hx hy
    have hU : 0 ≤ potDens p (whiten σ ρ (z.1, R * z.2)) := by
      refine le_trans ?_ h1
      exact mul_nonneg (mul_nonneg hc.le (le_min hx.le hy.le)) (Real.rpow_nonneg (add_pos hx hy).le _)
    have hfac : 0 ≤ R ^ (p + 1) * z.2 * Real.exp (-z.1) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) hl0.le) (Real.exp_pos _).le
    refine ⟨mul_nonneg hfac hU, ?_⟩
    have h3 : (z.1 + R * z.2) ^ (-p - 1) ≤ (R * z.2) ^ (-p - 1) :=
      Real.rpow_le_rpow_of_nonpos hy (by linarith) (by linarith)
    have h4 : potDens p (whiten σ ρ (z.1, R * z.2)) ≤ C * z.1 * (R * z.2) ^ (-p - 1) := by
      refine h2.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le) h3
        (Real.rpow_nonneg (add_pos hx hy).le _) (mul_nonneg hC.le hx.le)
    refine (mul_le_mul_of_nonneg_left h4 hfac).trans_eq ?_
    have e1 : (R * z.2) ^ (-p - 1) = (R ^ (p + 1))⁻¹ * (z.2 ^ (-p) * z.2⁻¹) := by
      rw [Real.mul_rpow hR.le hl0.le, show -p - 1 = -(p + 1) by ring, Real.rpow_neg hR.le,
        show -(p + 1) = -p + -1 by ring, Real.rpow_add hl0, Real.rpow_neg_one]
    have := (Real.rpow_pos_of_pos hR (p + 1)).ne'
    have := hl0.ne'
    rw [e1, densLim, ← hpdef]
    field_simp
  have hint : ∀ R : ℝ, 0 < R → Integrable (dens σ ρ R) base ∧ ∀ᵐ z ∂base, 0 ≤ dens σ ρ R z := by
    intro R hR
    refine ⟨(integrable_densLim hp C).1.mono' (measurable_dens σ ρ R).aestronglyMeasurable ?_, ?_⟩
    · filter_upwards [ae_base] with z hz
      rw [Real.norm_of_nonneg (hbound R hR z hz.1 hz.2).1]
      exact (hbound R hR z hz.1 hz.2).2
    · filter_upwards [ae_base] with z hz
      exact (hbound R hR z hz.1 hz.2).1
  refine ⟨κ, hκ, hint, ?_⟩
  have h0 : (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂base := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => densLim ρ C z + |densLim ρ κ z|) ?_ ?_
    ((integrable_densLim hp C).1.add (integrable_densLim hp κ).1.abs) ?_
  · refine Eventually.of_forall fun R => ?_
    have : Measurable (densLim ρ κ) := by unfold densLim; fun_prop
    exact ((measurable_dens σ ρ R).sub this).norm.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    filter_upwards [ae_base] with z hz
    obtain ⟨h1, h2⟩ := hbound R hR z hz.1 hz.2
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h1]
    exact add_le_add h2 le_rfl
  · filter_upwards [ae_base] with z hz
    have hx := hz.1
    have hl0 : 0 < z.2 := one_pos.trans hz.2
    have hy : Tendsto (fun R : ℝ => R * z.2) atTop atTop := tendsto_id.atTop_mul_const hl0
    have h1 : Tendsto (fun R : ℝ => (R * z.2) ^ (p + 1) * potDens p (whiten σ ρ (z.1, R * z.2)) / z.1) atTop (𝓝 κ) :=
      ((hlim z.1).tendsto_at (show z.1 ∈ Ioc 0 z.1 from ⟨hx, le_rfl⟩)).comp hy
    have h2 : Tendsto (fun R => dens σ ρ R z) atTop (𝓝 (densLim ρ κ z)) := by
      have h3 := h1.mul_const (z.1 * Real.exp (-z.1) * z.2 ^ (-p))
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have e1 : (R * z.2) ^ (p + 1) = R ^ (p + 1) * (z.2 ^ p * z.2) := by
        rw [Real.mul_rpow hR.le hl0.le, Real.rpow_add hl0, Real.rpow_one]
      have := (Real.rpow_pos_of_pos hl0 p).ne'
      have := hx.ne'
      rw [dens, ← hpdef, e1, Real.rpow_neg hl0.le]
      field_simp
    have h4 := (h2.sub_const (densLim ρ κ z)).abs
    rwa [sub_self, abs_zero] at h4

private lemma setLIntegral_Ioi_scale {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y in Ioi R, φ y = ENNReal.ofReal R * ∫⁻ l in Ioi (1 : ℝ), φ (R * l) := by
  have h : ∫⁻ l in Ioi (1 : ℝ), φ (R * l) = ENNReal.ofReal R⁻¹ * ∫⁻ y in Ioi R, φ y := by
    have e : (fun l => R * l) ⁻¹' Ioi R = Ioi (1 : ℝ) := by
      ext l
      exact lt_mul_iff_one_lt_right hR
    rw [← e, ← setLIntegral_map measurableSet_Ioi hφ (measurable_const_mul R), Real.map_volume_mul_left hR.ne',
      Measure.restrict_smul, lintegral_smul_measure, abs_of_pos (inv_pos.2 hR), smul_eq_mul]
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one, one_mul]

private lemma endInt_eq_set {σ ρ R : ℝ} (hR : 0 ≤ R) (g : ℝ × ℝ → ℝ≥0∞) :
    endInt σ ρ R g = ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi R,
      ENNReal.ofReal (Real.exp (-q.1) * q.2) * ENNReal.ofReal (potDens (expo ρ) (whiten σ ρ q)) * g q := by
  have hquad : MeasurableSet quadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  rw [endInt, ← lintegral_indicator hquad, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
  refine lintegral_congr fun q => ?_
  have htilt : tilt R (-q) = if R < q.2 then ENNReal.ofReal (Real.exp (-q.1) * q.2) else 0 := by
    simp only [tilt, Prod.snd_neg, Prod.fst_neg, neg_neg]
  by_cases h : q ∈ Ioi (0 : ℝ) ×ˢ Ioi R
  · have hq : q ∈ quadrant := ⟨h.1, lt_of_le_of_lt hR h.2⟩
    rw [indicator_of_mem h, indicator_of_mem hq, htilt, ite_eq_left (show R < q.2 from h.2)]
  · rw [indicator_of_notMem h]
    by_cases hq : q ∈ quadrant
    · rw [indicator_of_mem hq, htilt, ite_eq_right (show ¬ R < q.2 from fun h' => h ⟨hq.1, h'⟩), zero_mul, zero_mul]
    · rw [indicator_of_notMem hq]

/-- Tonelli and `y = R l`, for any integrand. -/
private lemma lintegral_scale {R : ℝ} (hR : 0 < R) {F G : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {c : ℝ≥0∞} (h : ∀ x l : ℝ, 0 < l → ENNReal.ofReal R * F (x, R * l) = c * G (x, l)) :
    ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi R, F q = c * ∫⁻ z, G z ∂base := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable, base,
    lintegral_prod _ hG.aemeasurable, ← lintegral_const_mul _ hG.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  have hFx : Measurable fun y : ℝ => F (x, y) := hF.comp measurable_prodMk_left
  have hGx : Measurable fun l : ℝ => G (x, l) := hG.comp measurable_prodMk_left
  have hFR : Measurable fun l : ℝ => F (x, R * l) := hFx.comp (measurable_const_mul R)
  rw [setLIntegral_Ioi_scale hR hFx, ← lintegral_const_mul _ hFR, ← lintegral_const_mul _ hGx]
  exact setLIntegral_congr_fun measurableSet_Ioi fun l hl => h x l (one_pos.trans hl)

private lemma dens_scale (σ ρ : ℝ) {R : ℝ} (hR : 0 < R) (x l : ℝ) (hl : 0 < l) (a : ℝ≥0∞) :
    ENNReal.ofReal R * (ENNReal.ofReal (Real.exp (-x) * (R * l)) *
        ENNReal.ofReal (potDens (expo ρ) (whiten σ ρ (x, R * l))) * a) =
      ENNReal.ofReal (R ^ (1 - expo ρ)) * (ENNReal.ofReal (dens σ ρ R (x, l)) * a) := by
  have e2 : R * (Real.exp (-x) * (R * l) * potDens (expo ρ) (whiten σ ρ (x, R * l))) =
      R ^ (1 - expo ρ) * dens σ ρ R (x, l) := by
    have : R ^ (1 - expo ρ) * R ^ (expo ρ + 1) = R * R := by
      rw [← Real.rpow_add hR, show 1 - expo ρ + (expo ρ + 1) = 1 + 1 by ring, Real.rpow_add hR, Real.rpow_one]
    rw [dens]
    linear_combination (-(l * Real.exp (-x) * potDens (expo ρ) (whiten σ ρ (x, R * l)))) * this
  have h1 : (0 : ℝ) ≤ Real.exp (-x) * (R * l) := mul_nonneg (Real.exp_pos _).le (mul_pos hR hl).le
  have key : ENNReal.ofReal R * (ENNReal.ofReal (Real.exp (-x) * (R * l)) *
        ENNReal.ofReal (potDens (expo ρ) (whiten σ ρ (x, R * l)))) =
      ENNReal.ofReal (R ^ (1 - expo ρ)) * ENNReal.ofReal (dens σ ρ R (x, l)) := by
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hR.le, e2, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  rw [← mul_assoc (ENNReal.ofReal R), ← mul_assoc (ENNReal.ofReal (R ^ (1 - expo ρ))), key]

/-- The change of variables `y = R l`. -/
private lemma endInt_eq_base {σ ρ R : ℝ} (hR : 0 < R) {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    endInt σ ρ R (fun q => h (q.1, q.2 / R)) =
      ENNReal.ofReal (R ^ (1 - expo ρ)) * ∫⁻ z, ENNReal.ofReal (dens σ ρ R z) * h z ∂base := by
  have hF : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-q.1) * q.2) * ENNReal.ofReal (potDens (expo ρ) (whiten σ ρ q)) * h (q.1, q.2 / R) :=
    (((Real.measurable_exp.comp measurable_fst.neg).mul measurable_snd).ennreal_ofReal.mul
      (measurable_potDens_whiten σ ρ _).ennreal_ofReal).mul
      (hh.comp (measurable_fst.prodMk (measurable_snd.div_const R)))
  have hG : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (dens σ ρ R z) * h z :=
    (measurable_dens σ ρ R).ennreal_ofReal.mul hh
  rw [endInt_eq_set hR.le]
  refine lintegral_scale hR hF hG fun x l hl => ?_
  have e : R * l / R = l := by field_simp
  dsimp only
  rw [e]
  exact dens_scale σ ρ hR x l hl _

/-- The weight of a set in the variables `(x, y/R)`. -/
private lemma endInt_indicator {σ ρ R : ℝ} (hR : 0 < R) (hint : Integrable (dens σ ρ R) base)
    (h0 : ∀ᵐ z ∂base, 0 ≤ dens σ ρ R z) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    (endInt σ ρ R (fun q => A.indicator 1 (q.1, q.2 / R))).toReal =
      R ^ (1 - expo ρ) * ∫ z in A, dens σ ρ R z ∂base := by
  have e : ∫⁻ z, ENNReal.ofReal (dens σ ρ R z) * A.indicator 1 z ∂base =
      ENNReal.ofReal (∫ z in A, dens σ ρ R z ∂base) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_restrict_of_ae h0), ← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  rw [endInt_eq_base (h := A.indicator 1) hR (measurable_one.indicator hA), e, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae h0))]

private lemma endInt_one {σ ρ R : ℝ} (hR : 0 < R) (hint : Integrable (dens σ ρ R) base)
    (h0 : ∀ᵐ z ∂base, 0 ≤ dens σ ρ R z) :
    (endInt σ ρ R 1).toReal = R ^ (1 - expo ρ) * ∫ z, dens σ ρ R z ∂base := by
  have h := endInt_indicator hR hint h0 MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  have e : (fun q : ℝ × ℝ => (univ : Set (ℝ × ℝ)).indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1, q.2 / R)) = 1 := by
    funext q
    rw [indicator_of_mem (mem_univ _)]
    rfl
  rwa [e] at h

/-- (b): the total weight is finite and not zero, also beyond every level. -/
theorem endInt_pos_lt_top {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (R : ℝ) (hR : 0 ≤ R) :
    0 < endInt σ ρ R 1 ∧ endInt σ ρ R 1 < ⊤ := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨hp, hp2⟩ := one_lt_expo hρ
  obtain ⟨c, C, hc, hC, hb⟩ := potDens_whiten_bounds hσ hρ'
  set p := expo ρ with hpdef
  have hU : ∀ x y : ℝ, 0 < x → 0 < y → 0 < potDens p (whiten σ ρ (x, y)) := fun x y hx hy =>
    lt_of_lt_of_le (mul_pos (mul_pos hc (lt_min hx hy)) (Real.rpow_pos_of_pos (add_pos hx hy) _)) (hb x y hx hy).1
  have hm : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-q.1) * q.2) * ENNReal.ofReal (potDens p (whiten σ ρ q)) :=
    ((Real.measurable_exp.comp measurable_fst.neg).mul measurable_snd).ennreal_ofReal.mul
      (measurable_potDens_whiten σ ρ _).ennreal_ofReal
  rw [endInt_eq_set hR, ← hpdef]
  simp only [Pi.one_apply, mul_one]
  constructor
  · rw [setLIntegral_pos_iff hm]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ) ×ˢ Ioi R) fun q hq => ⟨?_, hq⟩)
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi, Real.volume_Ioi]
      exact ENNReal.mul_pos ENNReal.top_ne_zero ENNReal.top_ne_zero
    · have hx : 0 < q.1 := hq.1
      have hy : 0 < q.2 := lt_of_le_of_lt hR hq.2
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (mul_pos (Real.exp_pos _) hy)).ne'
        (ENNReal.ofReal_pos.2 (hU _ _ hx hy)).ne').ne'
  · set f : ℝ → ℝ := fun x => Real.exp (-x) + x * Real.exp (-x) with hf
    set g : ℝ → ℝ := fun y => if y ≤ 1 then y ^ (1 - p) else y ^ (-p) with hg
    have hfi : IntegrableOn f (Ioi 0) := (integrableOn_exp_neg_Ioi 0).add integrable_first.1
    have hgi : IntegrableOn g (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      refine IntegrableOn.union ?_ ?_
      · have h : IntegrableOn (fun y : ℝ => y ^ (1 - p)) (Ioc 0 1) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
            (intervalIntegral.intervalIntegrable_rpow' (by linarith))
        exact h.congr_fun (fun y hy => (ite_eq_left hy.2).symm) measurableSet_Ioc
      · exact (integrable_second hp).1.congr_fun (fun y hy => (ite_eq_right (not_le.2 hy)).symm) measurableSet_Ioi
    have hprod : ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (C * (f q.1 * g q.2)) < ⊤ := by
      have h : IntegrableOn (fun q : ℝ × ℝ => C * (f q.1 * g q.2)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (hfi.mul_prod hgi).const_mul C
      exact h.setLIntegral_lt_top
    refine lt_of_le_of_lt ?_ hprod
    refine (lintegral_mono_set (s := Ioi (0 : ℝ) ×ˢ Ioi R) (t := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (Set.prod_mono le_rfl (Ioi_subset_Ioi hR))).trans
      (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioi) fun q hq => ?_)
    have hx : 0 < q.1 := hq.1
    have hy : 0 < q.2 := hq.2
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hy.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxy := add_pos hx hy
    have h1 : q.2 * potDens p (whiten σ ρ q) ≤ C * ((1 + q.1) * g q.2) := by
      have h2 := (hb q.1 q.2 hx hy).2
      refine (mul_le_mul_of_nonneg_left h2 hy.le).trans ?_
      have hgn : 0 ≤ g q.2 := by
        rw [hg]
        dsimp only
        split <;> exact Real.rpow_nonneg hy.le _
      have key : q.2 * min q.1 q.2 * (q.1 + q.2) ^ (-p - 1) ≤ (1 + q.1) * g q.2 := by
        by_cases h1 : q.2 ≤ 1
        · have e : g q.2 = q.2 ^ (1 - p) := ite_eq_left h1
          have h3 : q.2 * min q.1 q.2 ≤ (q.1 + q.2) * (q.1 + q.2) :=
            mul_le_mul (by linarith) ((min_le_left _ _).trans (by linarith)) (le_min hx.le hy.le) hxy.le
          have h4 : (q.1 + q.2) * (q.1 + q.2) * (q.1 + q.2) ^ (-p - 1) = (q.1 + q.2) ^ (1 - p) := by
            rw [show 1 - p = 1 + 1 + (-p - 1) by ring, Real.rpow_add hxy, Real.rpow_add hxy, Real.rpow_one]
          calc q.2 * min q.1 q.2 * (q.1 + q.2) ^ (-p - 1)
              ≤ (q.1 + q.2) * (q.1 + q.2) * (q.1 + q.2) ^ (-p - 1) :=
                mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hxy.le _)
            _ = (q.1 + q.2) ^ (1 - p) := h4
            _ ≤ q.2 ^ (1 - p) := Real.rpow_le_rpow_of_nonpos hy (by linarith) (by linarith)
            _ ≤ (1 + q.1) * g q.2 := by
                rw [e]
                exact le_mul_of_one_le_left (Real.rpow_nonneg hy.le _) (by linarith)
        · have e : g q.2 = q.2 ^ (-p) := ite_eq_right h1
          have h3 : (q.1 + q.2) ^ (-p - 1) ≤ q.2 ^ (-p - 1) :=
            Real.rpow_le_rpow_of_nonpos hy (by linarith) (by linarith)
          have h4 : q.2 * q.2 ^ (-p - 1) = q.2 ^ (-p) := by
            rw [show -p = 1 + (-p - 1) by ring, Real.rpow_add hy, Real.rpow_one]
            ring_nf
          calc q.2 * min q.1 q.2 * (q.1 + q.2) ^ (-p - 1)
              ≤ q.2 * q.1 * q.2 ^ (-p - 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) hy.le) h3 (Real.rpow_nonneg hxy.le _)
                  (mul_nonneg hy.le hx.le)
            _ = q.1 * q.2 ^ (-p) := by rw [← h4]; ring
            _ ≤ (1 + q.1) * g q.2 := by
                rw [e]
                exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hy.le _)
      calc q.2 * (C * min q.1 q.2 * (q.1 + q.2) ^ (-p - 1))
          = C * (q.2 * min q.1 q.2 * (q.1 + q.2) ^ (-p - 1)) := by ring
        _ ≤ C * ((1 + q.1) * g q.2) := mul_le_mul_of_nonneg_left key hC.le
    calc Real.exp (-q.1) * q.2 * potDens p (whiten σ ρ q)
        = Real.exp (-q.1) * (q.2 * potDens p (whiten σ ρ q)) := by ring
      _ ≤ Real.exp (-q.1) * (C * ((1 + q.1) * g q.2)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C * (f q.1 * g q.2) := by rw [hf]; ring

private lemma abs_setIntegral_sub {f g : ℝ × ℝ → ℝ} (hf : Integrable f base) (hg : Integrable g base)
    (A : Set (ℝ × ℝ)) : |(∫ z in A, f z ∂base) - ∫ z in A, g z ∂base| ≤ ∫ z, |f z - g z| ∂base := by
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral (hf.sub hg).abs (Eventually.of_forall fun z => abs_nonneg _)

private lemma tendsto_setIntegral_dens {σ ρ κ : ℝ} (hp : 1 < expo ρ)
    (hint : ∀ R : ℝ, 0 < R → Integrable (dens σ ρ R) base ∧ ∀ᵐ z ∂base, 0 ≤ dens σ ρ R z)
    (hlim : Tendsto (fun R => ∫ z, |dens σ ρ R z - densLim ρ κ z| ∂base) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ z, dens σ ρ R z ∂base) atTop (𝓝 (κ / (expo ρ - 1))) := by
  rw [← (integrable_densLim hp κ).2]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h := abs_setIntegral_sub (hint R hR).1 (integrable_densLim hp κ).1 univ
  simpa only [Measure.restrict_univ, Real.norm_eq_abs] using h

/-- (c): the tail has exact order `R^{1-p}`. -/
theorem tendsto_endInt {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun R : ℝ => R ^ (expo ρ - 1) * (endInt σ ρ R 1).toReal) atTop (𝓝 κ) := by
  have hp := (one_lt_expo hρ).1
  obtain ⟨κ, hκ, hint, hlim⟩ := tendsto_dens hσ hρ
  refine ⟨κ / (expo ρ - 1), div_pos hκ (by linarith), (tendsto_setIntegral_dens hp hint hlim).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [endInt_one hR (hint R hR).1 (hint R hR).2, ← mul_assoc, ← Real.rpow_add hR,
    show expo ρ - 1 + (1 - expo ρ) = 0 by ring, Real.rpow_zero, one_mul]

private lemma limit_law {ρ κ : ℝ} (hp : 1 < expo ρ) (hκ : 0 < κ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-x)) *
        ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) * A.indicator 1 (x, l)).toReal =
      (∫ z in A, densLim ρ κ z ∂base) / (κ / (expo ρ - 1)) := by
  have hp1 : 0 < expo ρ - 1 := by linarith
  have hc : 0 ≤ (expo ρ - 1) / κ := (div_pos hp1 hκ).le
  have h0 : ∀ᵐ z ∂base, 0 ≤ densLim ρ κ z := by
    filter_upwards [ae_base] with z hz
    exact mul_nonneg hκ.le (mul_nonneg (mul_nonneg hz.1.le (Real.exp_pos _).le)
      (Real.rpow_nonneg (one_pos.trans hz.2).le _))
  have e : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-x)) *
        ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) * A.indicator 1 (x, l) =
      ∫⁻ z in A, ENNReal.ofReal ((expo ρ - 1) / κ * densLim ρ κ z) ∂base := by
    have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((expo ρ - 1) / κ * densLim ρ κ z) := by
      unfold densLim; fun_prop
    rw [← lintegral_indicator hA]
    conv_rhs => rw [base]
    rw [lintegral_prod _ (hm.indicator hA).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    have hm2 : Measurable fun l : ℝ => ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) * A.indicator 1 (x, l) :=
      (by fun_prop : Measurable fun l : ℝ => ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ))).mul
        ((measurable_one.indicator hA).comp measurable_prodMk_left)
    rw [← lintegral_const_mul _ hm2]
    refine lintegral_congr fun l => ?_
    by_cases h : (x, l) ∈ A
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one,
        ← ENNReal.ofReal_mul (mul_nonneg hx0.le (Real.exp_pos _).le)]
      congr 1
      rw [densLim]
      field_simp
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, mul_zero]
  rw [e, ← ofReal_integral_eq_lintegral_ofReal
      (((integrable_densLim hp κ).1.const_mul _).integrableOn) (ae_restrict_of_ae (h0.mono fun z hz => mul_nonneg hc hz)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae (h0.mono fun z hz => mul_nonneg hc hz))),
    integral_const_mul]
  have := hκ.ne'
  have := hp1.ne'
  field_simp

/-- (d): the law of `(x, y/R)` given `y > R` tends in total variation to `x e^{-x} dx ⊗ (p-1) l^{-p} 1{l>1} dl`. -/
theorem tendsto_endLaw {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      |(endInt σ ρ R (fun q => A.indicator 1 (q.1, q.2 / R)) / endInt σ ρ R 1).toReal -
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-x)) *
          ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) * A.indicator 1 (x, l)).toReal| ≤ ε := by
  intro ε hε
  have hp := (one_lt_expo hρ).1
  obtain ⟨κ, hκ, hint, hlim⟩ := tendsto_dens hσ hρ
  set M := κ / (expo ρ - 1) with hM
  have hM0 : 0 < M := div_pos hκ (by linarith)
  have hmass := tendsto_setIntegral_dens hp hint hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds (show 0 < ε * (M / 2) / 2 by positivity)),
    hmass.eventually (lt_mem_nhds (show M / 2 < M by linarith))] with R hR hsmall hbig A hA
  rw [ENNReal.toReal_div, endInt_indicator hR (hint R hR).1 (hint R hR).2 hA, endInt_one hR (hint R hR).1 (hint R hR).2,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hR _).ne', limit_law hp hκ hA, ← hM]
  set a := ∫ z in A, dens σ ρ R z ∂base
  set b := ∫ z, dens σ ρ R z ∂base with hb
  set a' := ∫ z in A, densLim ρ κ z ∂base with ha'
  set η := ∫ z, |dens σ ρ R z - densLim ρ κ z| ∂base
  have hb0 : 0 < b := lt_trans (by positivity) hbig
  have h1 : |a - a'| ≤ η := abs_setIntegral_sub (hint R hR).1 (integrable_densLim hp κ).1 A
  have h2 : |M - b| ≤ η := by
    have h := abs_setIntegral_sub (hint R hR).1 (integrable_densLim hp κ).1 univ
    simp only [Measure.restrict_univ, (integrable_densLim hp κ).2, ← hb, ← hM] at h
    rwa [abs_sub_comm]
  have h0 : ∀ᵐ z ∂base, 0 ≤ densLim ρ κ z := by
    filter_upwards [ae_base] with z hz
    exact mul_nonneg hκ.le (mul_nonneg (mul_nonneg hz.1.le (Real.exp_pos _).le)
      (Real.rpow_nonneg (one_pos.trans hz.2).le _))
  have ha0 : 0 ≤ a' := integral_nonneg_of_ae (ae_restrict_of_ae h0)
  have haM : a' ≤ M := by
    rw [hM, ← (integrable_densLim hp κ).2]
    exact setIntegral_le_integral (integrable_densLim hp κ).1 h0
  have e : a / b - a' / M = ((a - a') + a' / M * (M - b)) / b := by
    have := hM0.ne'
    have := hb0.ne'
    field_simp
    ring
  have hq : |a' / M| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha0 hM0.le)]
    exact (div_le_one hM0).2 haM
  rw [e, abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
  have h3 : |a' / M * (M - b)| ≤ η := by
    rw [abs_mul]
    calc |a' / M| * |M - b| ≤ 1 * η := mul_le_mul hq h2 (abs_nonneg _) zero_le_one
      _ = η := one_mul _
  calc |a - a' + a' / M * (M - b)| ≤ |a - a'| + |a' / M * (M - b)| := abs_add_le _ _
    _ ≤ η + η := add_le_add h1 h3
    _ ≤ ε * (M / 2) := by linarith
    _ ≤ ε * b := mul_le_mul_of_nonneg_left hbig.le hε.le

/-! ### The law `ℙ°` -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {C : ℝ≥0}

/-- The end density in the two bank totals. -/
theorem potInt_end (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y))
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    potInt P ℓ (fun ω T => g (-Z T ω)) = C * ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ *
      ∫⁻ q in quadrant, g q * ENNReal.ofReal (potDens (expo ρ) (whiten σ ρ q)) := by
  set inv : ℂ → ℝ × ℝ := fun w =>
    (σ * Real.sin (angle ρ) * w.re - σ * Real.cos (angle ρ) * w.im, σ * w.im) with hinv
  have hinvm : Measurable inv :=
    ((Complex.measurable_re.const_mul _).sub (Complex.measurable_im.const_mul _)).prodMk
      (Complex.measurable_im.const_mul _)
  have hinvw : ∀ q, inv (whiten σ ρ q) = q := by
    intro q
    have hs := (sin_angle_pos hρ).ne'
    have hσ' := hσ.ne'
    refine Prod.ext ?_ ?_
    · simp only [hinv, whiten_re, whiten_im]
      field_simp
      ring
    · simp only [hinv, whiten_im]
      field_simp
  have h := hend (fun w => g (inv w)) (hg.comp hinvm)
  simp only [hinvw] at h
  rw [h, lintegral_sector hσ hρ, mul_assoc]
  simp only [hinvw]

private lemma measurable_weight (R : ℝ) : Measurable fun q : ℝ × ℝ => tilt R (-q) := by
  have h : Measurable (tilt R) :=
    .ite (measurableSet_lt measurable_const measurable_snd.neg)
      (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp measurable_fst).mul measurable_snd.neg))
      measurable_const
  exact h.comp measurable_neg

private lemma potInt_weight (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y))
    (R : ℝ) (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    potInt P ℓ (fun ω T => tilt R (Z T ω) * g (-Z T ω)) =
      C * ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ * endInt σ ρ R g := by
  have h := potInt_end (Z := Z) hσ hρ hend (fun q => tilt R (-q) * g q) ((measurable_weight R).mul hg)
  simp only [neg_neg] at h
  rw [h, endInt]
  congr 1
  exact lintegral_congr fun q => mul_right_comm _ _ _

private lemma const_ne (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hC : 0 < C) :
    (C : ℝ≥0∞) * ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ ≠ 0 ∧
      (C : ℝ≥0∞) * ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ ≠ ⊤ := by
  have hs := sin_angle_pos hρ
  have hd : 0 < (σ ^ 2 * Real.sin (angle ρ))⁻¹ := by positivity
  exact ⟨mul_ne_zero (ENNReal.coe_ne_zero.2 hC.ne') (ENNReal.ofReal_pos.2 hd).ne',
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩

private lemma tagPot_eq (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y)) (R : ℝ) (hR : 0 ≤ R) :
    tagPot P ℓ Z univ = C * ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ * endInt σ ρ 0 1 ∧
      tagPot P ℓ Z (longBank Z R) = C * ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ * endInt σ ρ R 1 := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  constructor
  · rw [tagPot_univ hZ hℓ, ← potInt_weight (Z := Z) hσ hρ' hend 0 1 measurable_one]
    simp only [Pi.one_apply, mul_one]
  · rw [tagPot_longBank hZ hℓ R hR, ← potInt_weight (Z := Z) hσ hρ' hend R 1 measurable_one]
    simp only [Pi.one_apply, mul_one]

/-- (b) for `ℙ°`: `0 < ∫ e^{-X} Y d𝔘 < ∞`. -/
theorem tagPot_univ_pos_lt_top (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hC : 0 < C)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y)) :
    0 < tagPot P ℓ Z univ ∧ tagPot P ℓ Z univ < ⊤ := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have h := endInt_pos_lt_top hσ hρ 0 le_rfl
  have hc := const_ne hσ hρ' hC
  rw [(tagPot_eq hσ hρ hZ hℓ hend 0 le_rfl).1]
  exact ⟨ENNReal.mul_pos hc.1 h.1.ne', ENNReal.mul_lt_top hc.2.lt_top h.2⟩

private lemma tagLaw_longBank (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hC : 0 < C)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y)) (R : ℝ) (hR : 0 ≤ R) :
    tagLaw P ℓ Z (longBank Z R) = endInt σ ρ R 1 / endInt σ ρ 0 1 := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hc := const_ne hσ hρ' hC
  obtain ⟨h1, h2⟩ := tagPot_eq hσ hρ hZ hℓ hend R hR
  rw [tagLaw, Measure.smul_apply, smul_eq_mul, h1, h2, mul_comm, ← div_eq_mul_inv,
    ENNReal.mul_div_mul_left _ _ hc.1 hc.2]

/-- (c) for `ℙ°`: `R^{p-1} ℙ°(Y > R) → κ ∈ (0,∞)`. -/
theorem tendsto_tagLaw_longBank (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hC : 0 < C)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y)) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun R : ℝ => R ^ (expo ρ - 1) * (tagLaw P ℓ Z (longBank Z R)).toReal) atTop (𝓝 κ) := by
  obtain ⟨κ, hκ, h⟩ := tendsto_endInt hσ hρ
  have h0 := endInt_pos_lt_top hσ hρ 0 le_rfl
  have h0' : 0 < (endInt σ ρ 0 1).toReal := ENNReal.toReal_pos h0.1.ne' h0.2.ne
  refine ⟨κ / (endInt σ ρ 0 1).toReal, div_pos hκ h0', (h.div_const _).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [tagLaw_longBank hσ hρ hZ hℓ hC hend R hR, ENNReal.toReal_div, mul_div_assoc]

private lemma tagLawLong_banks (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hC : 0 < C)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y)) (R : ℝ) (hR : 0 ≤ R)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    tagLawLong P ℓ Z R ((fun q => (bankX Z q, bankY Z q / R)) ⁻¹' A) =
      endInt σ ρ R (fun q => A.indicator 1 (q.1, q.2 / R)) / endInt σ ρ R 1 := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hc := const_ne hσ hρ' hC
  have h0 := tagPot_univ_pos_lt_top hσ hρ hZ hℓ hC hend
  have := sigmaFinite_recPot hℓ
  have hZm := aemeasurable_recPot hZ hℓ
  set S : Set (Ω × ℝ≥0) := (fun q => (bankX Z q, bankY Z q / R)) ⁻¹' A with hS
  set L : Set (Ω × ℝ≥0) := longBank Z R with hL
  have hac : tagLaw P ℓ Z ≪ recPot P ℓ := (withDensity_absolutelyContinuous _ _).smul_left _
  have hSm : NullMeasurableSet S (recPot P ℓ) :=
    ((hZm.fst.neg.prodMk (hZm.snd.neg.div_const R)).nullMeasurableSet_preimage hA)
  have hLm : NullMeasurableSet L (recPot P ℓ) := nullMeasurableSet_lt aemeasurable_const hZm.snd.neg
  have hwm : AEMeasurable (tagWeight Z) (recPot P ℓ) :=
    ((Real.measurable_exp.comp_aemeasurable hZm.fst.neg.neg).mul hZm.snd.neg).ennreal_ofReal
  have hSL : tagPot P ℓ Z (S ∩ L) =
      C * ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ * endInt σ ρ R (fun q => A.indicator 1 (q.1, q.2 / R)) := by
    have hg : Measurable fun q : ℝ × ℝ => A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1, q.2 / R) :=
      (measurable_one.indicator hA).comp (measurable_fst.prodMk (measurable_snd.div_const R))
    have e : ∀ q : Ω × ℝ≥0, (S ∩ L).indicator (tagWeight Z) q =
        tilt R (Z q.2 q.1) * A.indicator 1 ((-Z q.2 q.1).1, (-Z q.2 q.1).2 / R) := by
      intro q
      have htilt : L.indicator (tagWeight Z) q = tilt R (Z q.2 q.1) := by
        simp only [hL, indicator, longBank, mem_ofPred_eq, tagWeight, tilt, bankX, bankY, neg_neg]
      have hmem : q ∈ S ↔ ((-Z q.2 q.1).1, (-Z q.2 q.1).2 / R) ∈ A := Iff.rfl
      rw [← indicator_indicator, ← htilt]
      by_cases h : q ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (hmem.1 h), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.2 h), mul_zero]
    have hm : AEMeasurable ((S ∩ L).indicator (tagWeight Z)) (recPot P ℓ) := hwm.indicator₀ (hSm.inter hLm)
    have hm' : AEMeasurable (fun q : Ω × ℝ≥0 => tilt R (Z q.2 q.1) *
        A.indicator 1 ((-Z q.2 q.1).1, (-Z q.2 q.1).2 / R)) (recPot P ℓ) := hm.congr (Eventually.of_forall e)
    rw [tagPot, withDensity_apply', ← lintegral_indicator₀ (hSm.inter hLm), lintegral_congr e,
      lintegral_recPot hℓ (fun ω T => tilt R (Z T ω) * A.indicator 1 ((-Z T ω).1, (-Z T ω).2 / R)) hm']
    exact potInt_weight (Z := Z) hσ hρ' hend R (fun q => A.indicator 1 (q.1, q.2 / R)) hg
  have hLv := (tagPot_eq hσ hρ hZ hℓ hend R hR).2
  rw [← hL] at hLv
  rw [tagLawLong, ← hL, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply₀ (hSm.mono_ac
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hac)),
    tagLaw, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.2 h0.2.ne) (ENNReal.inv_ne_top.2 h0.1.ne'), hSL, hLv,
    ENNReal.mul_div_mul_left _ _ hc.1 hc.2]

/-- (d) for `ℙ°`: `ℙ°((X, Y/R) ∈ · | Y > R)` tends in total variation to the product law. -/
theorem tendsto_tagLawLong_banks (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hC : 0 < C)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      |(tagLawLong P ℓ Z R ((fun q => (bankX Z q, bankY Z q / R)) ⁻¹' A)).toReal -
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-x)) *
          ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) * A.indicator 1 (x, l)).toReal| ≤ ε := by
  intro ε hε
  filter_upwards [tendsto_endLaw hσ hρ ε hε, eventually_ge_atTop (0 : ℝ)] with R h hR A hA
  rw [tagLawLong_banks hσ hρ hZ hℓ hC hend R hR hA]
  exact h A hA

end MoT.Sec24N4
