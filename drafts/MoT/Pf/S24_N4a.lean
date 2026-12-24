import MoT.Pf.S24_RecDef

/-!
24.N4, first part: the quadrant and the sector under `A`, and the bounds of `U` near the sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec24Rec
open scoped NNReal ENNReal Real

namespace MoT.Sec24N4

/-! ### The quadrant and the sector -/

lemma angle_mem {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : 0 < angle ρ ∧ angle ρ < π :=
  ⟨Real.arccos_pos.2 (by linarith [hρ.1]), Real.arccos_lt_pi.2 (by linarith [hρ.2])⟩

lemma sin_angle_pos {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : 0 < Real.sin (angle ρ) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_mem hρ).1 (angle_mem hρ).2

lemma cos_angle {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : Real.cos (angle ρ) = -ρ :=
  Real.cos_arccos (by linarith [hρ.2]) (by linarith [hρ.1])

lemma whiten_re (σ ρ : ℝ) (q : ℝ × ℝ) :
    (whiten σ ρ q).re = (q.1 + q.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) := by
  simp [whiten, -Complex.ofReal_div, -Complex.ofReal_mul, -Complex.ofReal_add]

lemma whiten_im (σ ρ : ℝ) (q : ℝ × ℝ) : (whiten σ ρ q).im = q.2 / σ := by
  simp [whiten, -Complex.ofReal_div, -Complex.ofReal_mul, -Complex.ofReal_add]

/-- The distances to the two sides. -/
private lemma norm_mul_sin {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (q : ℝ × ℝ) :
    ‖whiten σ ρ q‖ * Real.sin (whiten σ ρ q).arg = q.2 / σ ∧
      ‖whiten σ ρ q‖ * Real.sin (angle ρ - (whiten σ ρ q).arg) = q.1 / σ := by
  have h1 := Complex.norm_mul_sin_arg (whiten σ ρ q)
  have h2 := Complex.norm_mul_cos_arg (whiten σ ρ q)
  rw [whiten_im] at h1
  rw [whiten_re] at h2
  refine ⟨h1, ?_⟩
  have hs := (sin_angle_pos hρ).ne'
  have hσ' := hσ.ne'
  rw [Real.sin_sub]
  calc ‖whiten σ ρ q‖ * (Real.sin (angle ρ) * Real.cos (whiten σ ρ q).arg -
        Real.cos (angle ρ) * Real.sin (whiten σ ρ q).arg)
      = Real.sin (angle ρ) * (‖whiten σ ρ q‖ * Real.cos (whiten σ ρ q).arg) -
        Real.cos (angle ρ) * (‖whiten σ ρ q‖ * Real.sin (whiten σ ρ q).arg) := by ring
    _ = q.1 / σ := by
        rw [h1, h2]
        field_simp
        ring

private lemma whiten_mem_sector {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (q : ℝ × ℝ) :
    whiten σ ρ q ∈ sector (angle ρ) ↔ q ∈ quadrant := by
  have hθ := angle_mem hρ
  obtain ⟨h1, h2⟩ := norm_mul_sin hσ hρ q
  have hπ := Complex.neg_pi_lt_arg (whiten σ ρ q)
  have hπ' := Complex.arg_le_pi (whiten σ ρ q)
  constructor
  · rintro ⟨ha, hb⟩
    have hw : 0 < ‖whiten σ ρ q‖ := by
      refine norm_pos_iff.2 fun h => ?_
      rw [h, Complex.arg_zero] at ha
      exact lt_irrefl _ ha
    have e1 : 0 < q.2 / σ := h1 ▸ mul_pos hw (Real.sin_pos_of_pos_of_lt_pi ha (hb.trans hθ.2))
    have e2 : 0 < q.1 / σ := h2 ▸ mul_pos hw (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hb) (by linarith [hθ.2]))
    exact ⟨(div_pos_iff_of_pos_right hσ).1 e2, (div_pos_iff_of_pos_right hσ).1 e1⟩
  · rintro ⟨hx, hy⟩
    have him : 0 < (whiten σ ρ q).im := by rw [whiten_im]; exact div_pos hy hσ
    have ha : 0 < (whiten σ ρ q).arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h => ?_
      exact him.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    have ha' : (whiten σ ρ q).arg < π := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
    refine ⟨ha, ?_⟩
    have e2 : 0 < ‖whiten σ ρ q‖ * Real.sin (angle ρ - (whiten σ ρ q).arg) := h2 ▸ div_pos hx hσ
    have hs := pos_of_mul_pos_right e2 (norm_nonneg _)
    by_contra hc
    rw [not_lt] at hc
    exact absurd hs (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hθ.1])))

/-- `A` as a map of the plane in the two coordinates. -/
private def lin (σ ρ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  LinearMap.prod ((σ * Real.sin (angle ρ))⁻¹ • (LinearMap.fst ℝ ℝ ℝ + Real.cos (angle ρ) • LinearMap.snd ℝ ℝ ℝ))
    (σ⁻¹ • LinearMap.snd ℝ ℝ ℝ)

private lemma det_lin (σ ρ : ℝ) : LinearMap.det (lin σ ρ) = (σ ^ 2 * Real.sin (angle ρ))⁻¹ := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, lin]
  ring

private lemma whiten_eq_lin (σ ρ : ℝ) (q : ℝ × ℝ) : whiten σ ρ q = Complex.measurableEquivRealProd.symm (lin σ ρ q) := by
  apply Complex.ext
  · rw [whiten_re]
    simp [lin, Complex.measurableEquivRealProd]
    ring
  · rw [whiten_im]
    simp [lin, Complex.measurableEquivRealProd]
    ring

/-- The sector is the image of the quadrant under `A`, whose determinant is `1/(σ² sin θ)`. -/
theorem lintegral_sector {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (f : ℂ → ℝ≥0∞) :
    ∫⁻ y in sector (angle ρ), f y =
      ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ * ∫⁻ q in quadrant, f (whiten σ ρ q) := by
  have hs := sin_angle_pos hρ
  have hd : 0 < (σ ^ 2 * Real.sin (angle ρ))⁻¹ := by positivity
  have hdet : LinearMap.det (lin σ ρ) ≠ 0 := by rw [det_lin]; exact hd.ne'
  have hsec : MeasurableSet (sector (angle ρ)) :=
    (measurableSet_lt measurable_const Complex.measurable_arg).inter
      (measurableSet_lt Complex.measurable_arg measurable_const)
  have hquad : MeasurableSet quadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  set e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    ((lin σ ρ).equivOfDetNeZero hdet).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv with he
  have hecoe : ∀ q, e q = lin σ ρ q := fun q => rfl
  set F : ℝ × ℝ → ℝ≥0∞ := fun z => (sector (angle ρ)).indicator f (Complex.measurableEquivRealProd.symm z) with hF
  have h1 : ∫⁻ y in sector (angle ρ), f y = ∫⁻ z, F z := by
    rw [← lintegral_indicator hsec]
    exact ((Complex.volume_preserving_equiv_real_prod.symm _).lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding _).symm
  have h2 : ∫⁻ q in quadrant, f (whiten σ ρ q) = ∫⁻ q, F (e q) := by
    rw [← lintegral_indicator hquad]
    refine lintegral_congr fun q => ?_
    have hq : F (e q) = (sector (angle ρ)).indicator f (whiten σ ρ q) := by rw [whiten_eq_lin, hF, hecoe]
    rw [hq]
    by_cases h : q ∈ quadrant
    · rw [indicator_of_mem h, indicator_of_mem ((whiten_mem_sector hσ hρ q).2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (whiten_mem_sector hσ hρ q).1 h)]
  have h3 : ∫⁻ q, F (e q) = ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ)) * ∫⁻ z, F z := by
    rw [← lintegral_map_equiv F e]
    have : Measure.map e volume = ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ)) • volume := by
      have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ)) hdet
      rw [det_lin, inv_inv, abs_of_pos (by positivity)] at h
      exact h
    rw [this, lintegral_smul_measure, smul_eq_mul]
  rw [h1, h2, h3, ← mul_assoc, ← ENNReal.ofReal_mul hd.le, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-! ### Bounds of `U` -/

private lemma potDens_eq {p : ℝ} {w : ℂ} (hw : w ≠ 0) :
    potDens p w = 2 / π * Real.sin (p * w.arg) * ‖w‖ ^ (-p) := by
  have h : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h' := (Real.rpow_pos_of_pos h p).ne'
  rw [potDens, harm, Real.rpow_neg h.le, two_mul, Real.rpow_add h]
  field_simp

private lemma norm_bounds {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      a * (x + y) ≤ ‖whiten σ ρ (x, y)‖ ∧ ‖whiten σ ρ (x, y)‖ ≤ b * (x + y) := by
  have hs := sin_angle_pos hρ
  have habs : |ρ| < 1 := abs_lt.2 hρ
  have hk : 0 < (1 - |ρ|) / 2 := by linarith
  have hσs : 0 < σ * Real.sin (angle ρ) := mul_pos hσ hs
  refine ⟨Real.sqrt ((1 - |ρ|) / 2) / (σ * Real.sin (angle ρ)), (σ * Real.sin (angle ρ))⁻¹,
    div_pos (Real.sqrt_pos.2 hk) hσs, inv_pos.2 hσs, fun x y hx hy => ?_⟩
  have hsq : ‖whiten σ ρ (x, y)‖ ^ 2 = (x ^ 2 + y ^ 2 - 2 * ρ * (x * y)) / (σ * Real.sin (angle ρ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, whiten_re, whiten_im]
    have hc := cos_angle hρ
    have h1 := Real.sin_sq_add_cos_sq (angle ρ)
    have hs' := hs.ne'
    have hσ' := hσ.ne'
    field_simp
    linear_combination y ^ 2 * h1 + (2 * x * y) * hc
  have hxy := mul_nonneg hx hy
  have hρ1 := le_abs_self ρ
  have hρ2 := neg_abs_le ρ
  have low : (1 - |ρ|) / 2 * (x + y) ^ 2 ≤ x ^ 2 + y ^ 2 - 2 * ρ * (x * y) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (1 + |ρ|) / 2) (sq_nonneg (x - y)),
      mul_nonneg (by linarith : 0 ≤ |ρ| - ρ) hxy]
  have up : x ^ 2 + y ^ 2 - 2 * ρ * (x * y) ≤ (x + y) ^ 2 := by
    nlinarith [mul_nonneg (by linarith [hρ.1] : 0 ≤ 1 + ρ) hxy]
  have hxy' : 0 ≤ x + y := add_nonneg hx hy
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [hsq, mul_pow, div_pow, Real.sq_sqrt hk.le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right low (sq_nonneg _)
  · refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (inv_nonneg.2 hσs.le) hxy') ?_
    rw [hsq, mul_pow ((σ * Real.sin (angle ρ))⁻¹), inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right up (sq_nonneg _)

/-- `sin(π a/θ)` is comparable with the smaller of the sines of the two angles to the sides. -/
private lemma sin_bounds {θ : ℝ} (hθ : 0 < θ ∧ θ < π) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : ℝ, 0 < t → t < θ →
      a * min (Real.sin t) (Real.sin (θ - t)) ≤ Real.sin (π / θ * t) ∧
      Real.sin (π / θ * t) ≤ b * min (Real.sin t) (Real.sin (θ - t)) := by
  set δ := min (Real.sin (θ / 2)) (Real.sin θ) with hδ
  have hδ0 : 0 < δ := lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.1, hθ.2]))
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  set K := max (π / 2) (θ / (2 * δ)) with hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity : 0 < π / 2) (le_max_left _ _)
  have hp : 0 < π / θ := div_pos Real.pi_pos hθ.1
  refine ⟨2 / π * (π / θ), π / θ * K, by positivity, mul_pos hp hK0, fun t ht htθ => ?_⟩
  have hδle : ∀ u, θ / 2 ≤ u → u ≤ θ → δ ≤ Real.sin u := by
    intro u hu hu'
    by_cases h : u ≤ π / 2
    · refine (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ h hu)
      linarith [hθ.1, Real.pi_pos]
    · rw [not_le] at h
      refine (min_le_right _ _).trans ?_
      rw [← Real.sin_pi_sub u, ← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hθ.2]) (by linarith) (by linarith)
  have key : ∀ m o : ℝ, 0 < m → m ≤ θ / 2 → m + o = θ →
      2 / π * (π / θ) * min (Real.sin m) (Real.sin o) ≤ Real.sin (π / θ * m) ∧
        Real.sin (π / θ * m) ≤ π / θ * K * min (Real.sin m) (Real.sin o) := by
    intro m o hm hm2 hmo
    have hpm : π / θ * m ≤ π / 2 := by
      calc π / θ * m ≤ π / θ * (θ / 2) := mul_le_mul_of_nonneg_left hm2 hp.le
        _ = π / 2 := by field_simp [hθ.1.ne']
    have hm' : m ≤ π / 2 := by linarith [hθ.2]
    have hsm : Real.sin m ≤ m := Real.sin_le hm.le
    have hj : 2 / π * m ≤ Real.sin m := Real.mul_le_sin hm.le hm'
    have ho : δ ≤ Real.sin o := hδle o (by linarith) (by linarith)
    have hmin : min (Real.sin m) (Real.sin o) ≤ m := (min_le_left _ _).trans hsm
    have hmK : m ≤ K * min (Real.sin m) (Real.sin o) := by
      rw [mul_min_of_nonneg _ _ hK0.le]
      refine le_min ?_ ?_
      · calc m = π / 2 * (2 / π * m) := by field_simp
          _ ≤ K * Real.sin m := mul_le_mul (le_max_left _ _) hj (by positivity) hK0.le
      · calc m ≤ θ / (2 * δ) * δ := by
              refine hm2.trans_eq ?_
              field_simp
          _ ≤ K * Real.sin o := mul_le_mul (le_max_right _ _) ho hδ0.le hK0.le
    constructor
    · refine le_trans ?_ (Real.mul_le_sin (mul_nonneg hp.le hm.le) hpm)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin hp.le) (by positivity)
    · refine (Real.sin_le (mul_nonneg hp.le hm.le)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmK hp.le
  rcases le_total t (θ / 2) with h | h
  · exact key t (θ - t) ht h (by ring)
  · have e : Real.sin (π / θ * t) = Real.sin (π / θ * (θ - t)) := by
      rw [← Real.sin_pi_sub]
      congr 1
      field_simp [hθ.1.ne']
    rw [e, min_comm]
    exact key (θ - t) t (by linarith) (by linarith) (by ring)

/-- (a), first part: `U(A(x,y)) ≍ (x ∧ y)(x + y)^{-p-1}`. -/
theorem potDens_whiten_bounds {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      c * min x y * (x + y) ^ (-expo ρ - 1) ≤ potDens (expo ρ) (whiten σ ρ (x, y)) ∧
      potDens (expo ρ) (whiten σ ρ (x, y)) ≤ C * min x y * (x + y) ^ (-expo ρ - 1) := by
  obtain ⟨a, b, ha, hb, hn⟩ := norm_bounds hσ hρ
  obtain ⟨c, d, hc, hd, hsin⟩ := sin_bounds (angle_mem hρ)
  have hp : 0 < expo ρ := div_pos Real.pi_pos (angle_mem hρ).1
  set p := expo ρ with hpdef
  refine ⟨2 / π * c / σ * b ^ (-p - 1), 2 / π * d / σ * a ^ (-p - 1),
    mul_pos (div_pos (mul_pos (by positivity) hc) hσ) (Real.rpow_pos_of_pos hb _),
    mul_pos (div_pos (mul_pos (by positivity) hd) hσ) (Real.rpow_pos_of_pos ha _), fun x y hx hy => ?_⟩
  set w := whiten σ ρ (x, y) with hw
  have hxy : 0 < x + y := add_pos hx hy
  obtain ⟨n1, n2⟩ := hn x y hx.le hy.le
  rw [← hw] at n1 n2
  have hn0 : 0 < ‖w‖ := lt_of_lt_of_le (mul_pos ha hxy) n1
  have hw0 : w ≠ 0 := norm_pos_iff.1 hn0
  have hmem : w ∈ sector (angle ρ) := (whiten_mem_sector hσ hρ (x, y)).2 ⟨hx, hy⟩
  obtain ⟨s1, s2⟩ := norm_mul_sin hσ hρ (x, y)
  rw [← hw] at s1 s2
  have hmin : min (Real.sin w.arg) (Real.sin (angle ρ - w.arg)) = min x y / σ / ‖w‖ := by
    have e1 : Real.sin w.arg = y / σ / ‖w‖ := by rw [eq_div_iff hn0.ne', mul_comm]; exact s1
    have e2 : Real.sin (angle ρ - w.arg) = x / σ / ‖w‖ := by rw [eq_div_iff hn0.ne', mul_comm]; exact s2
    rw [e1, e2, min_div_div_right hn0.le, min_div_div_right hσ.le, min_comm]
  obtain ⟨t1, t2⟩ := hsin w.arg hmem.1 hmem.2
  rw [hmin, show π / angle ρ = p from rfl] at t1 t2
  have hpow : ‖w‖ ^ (-p - 1) = ‖w‖ ^ (-p) / ‖w‖ := by rw [Real.rpow_sub hn0, Real.rpow_one]
  have low : (b * (x + y)) ^ (-p - 1) ≤ ‖w‖ ^ (-p - 1) := Real.rpow_le_rpow_of_nonpos hn0 n2 (by linarith)
  have up : ‖w‖ ^ (-p - 1) ≤ (a * (x + y)) ^ (-p - 1) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos ha hxy) n1 (by linarith)
  rw [Real.mul_rpow hb.le hxy.le] at low
  rw [Real.mul_rpow ha.le hxy.le] at up
  have hm : 0 ≤ min x y := le_min hx.le hy.le
  have hr : 0 ≤ ‖w‖ ^ (-p) := Real.rpow_nonneg (norm_nonneg _) _
  rw [potDens_eq hw0]
  constructor
  · calc 2 / π * c / σ * b ^ (-p - 1) * min x y * (x + y) ^ (-p - 1)
        = 2 / π * c / σ * min x y * (b ^ (-p - 1) * (x + y) ^ (-p - 1)) := by ring
      _ ≤ 2 / π * c / σ * min x y * ‖w‖ ^ (-p - 1) := mul_le_mul_of_nonneg_left low (by positivity)
      _ = 2 / π * (c * (min x y / σ / ‖w‖)) * ‖w‖ ^ (-p) := by rw [hpow]; ring
      _ ≤ 2 / π * Real.sin (p * w.arg) * ‖w‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t1 (by positivity)) hr
  · calc 2 / π * Real.sin (p * w.arg) * ‖w‖ ^ (-p)
        ≤ 2 / π * (d * (min x y / σ / ‖w‖)) * ‖w‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t2 (by positivity)) hr
      _ = 2 / π * d / σ * min x y * ‖w‖ ^ (-p - 1) := by rw [hpow]; ring
      _ ≤ 2 / π * d / σ * min x y * (a ^ (-p - 1) * (x + y) ^ (-p - 1)) :=
          mul_le_mul_of_nonneg_left up (by positivity)
      _ = 2 / π * d / σ * a ^ (-p - 1) * min x y * (x + y) ^ (-p - 1) := by ring

private lemma potDens_smul {p l : ℝ} (hl : 0 < l) {w : ℂ} (hw : w ≠ 0) :
    potDens p ((l : ℂ) * w) = l ^ (-p) * potDens p w := by
  have h : (l : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') hw
  rw [potDens_eq h, potDens_eq hw, Complex.arg_real_mul _ hl, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le,
    Real.mul_rpow hl.le (norm_nonneg _)]
  ring

private lemma whiten_smul (σ ρ l : ℝ) (q : ℝ × ℝ) : whiten σ ρ (l * q.1, l * q.2) = (l : ℂ) * whiten σ ρ q := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, whiten_re, whiten_re]; ring
  · rw [Complex.im_ofReal_mul, whiten_im, whiten_im]; ring

/-- The limit at one side along the line `y = 1`. -/
private lemma tendsto_side {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    Tendsto (fun s : ℝ => potDens (expo ρ) (whiten σ ρ (s, 1)) / s) (𝓝[>] 0)
      (𝓝 (2 / π * (expo ρ * Real.sin (angle ρ)) * (σ * Real.sin (angle ρ)) ^ expo ρ)) := by
  have hθ := angle_mem hρ
  have hs := sin_angle_pos hρ
  have hσs : 0 < σ * Real.sin (angle ρ) := mul_pos hσ hs
  set p := expo ρ with hp
  set w : ℝ → ℂ := fun s => whiten σ ρ (s, 1) with hw
  have him : ∀ s, (w s).im = 1 / σ := fun s => by rw [hw, whiten_im]
  have hw0 : ∀ s, w s ≠ 0 := fun s h => by
    have := him s
    rw [h, Complex.zero_im] at this
    exact (one_div_pos.2 hσ).ne this
  have hcont : Continuous w := by
    have : w = fun s : ℝ => (((s + 1 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) : ℝ) : ℂ) +
        (((1 : ℝ) / σ : ℝ) : ℂ) * Complex.I := rfl
    rw [this]
    fun_prop
  have hn0 : ‖w 0‖ = (σ * Real.sin (angle ρ))⁻¹ := by
    refine (pow_left_inj₀ (norm_nonneg _) (inv_nonneg.2 hσs.le) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hw, whiten_re, whiten_im]
    have h1 := Real.sin_sq_add_cos_sq (angle ρ)
    have hs' := hs.ne'
    have hσ' := hσ.ne'
    field_simp
    linear_combination h1
  have harg0 : (w 0).arg = angle ρ := by
    have h0 : (((σ * Real.sin (angle ρ))⁻¹ : ℝ) : ℂ) * (Complex.cos (angle ρ) + Complex.sin (angle ρ) * Complex.I) = w 0 := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, hw, whiten_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
          mul_zero, add_zero, zero_add, one_mul, inv_mul_eq_div]
      · rw [Complex.im_ofReal_mul, hw, whiten_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
          mul_one, zero_add]
        have hs' := hs.ne'
        have hσ' := hσ.ne'
        field_simp
    rw [← h0, Complex.arg_mul_cos_add_sin_mul_I (inv_pos.2 hσs) ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩]
  set d : ℝ → ℝ := fun s => angle ρ - (w s).arg with hd
  have hdlim : Tendsto d (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s => (w s).arg) 0 :=
        (Complex.continuousAt_arg (Or.inr (by rw [him]; exact (one_div_pos.2 hσ).ne'))).comp hcont.continuousAt
      have : Tendsto d (𝓝 0) (𝓝 (angle ρ - (w 0).arg)) := tendsto_const_nhds.sub hc.tendsto
      rw [harg0, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs0
      have hm : w s ∈ sector (angle ρ) := (whiten_mem_sector hσ hρ (s, 1)).2 ⟨hs0, one_pos⟩
      exact sub_pos.2 hm.2
  have hslope : ∀ k : ℝ, Tendsto (fun t => Real.sin (k * t) / t) (𝓝[>] 0) (𝓝 k) := by
    intro k
    have h : HasDerivAt (fun t => Real.sin (k * t)) k 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul k).sin
      simpa using h
    refine (h.tendsto_slope_zero_right).congr fun t => ?_
    simp [div_eq_inv_mul]
  have h1 := (hslope p).comp hdlim
  have h2 : Tendsto (fun s => Real.sin (d s) / d s) (𝓝[>] 0) (𝓝 1) := by
    refine ((hslope 1).comp hdlim).congr fun s => ?_
    simp only [Function.comp_apply, one_mul]
  have hnorm : Tendsto (fun s => ‖w s‖) (𝓝[>] 0) (𝓝 (σ * Real.sin (angle ρ))⁻¹) := by
    rw [← hn0]
    exact (hcont.norm.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s => (σ * ‖w s‖)⁻¹) (𝓝[>] 0) (𝓝 (Real.sin (angle ρ))) := by
    have := (hnorm.const_mul σ).inv₀ (mul_ne_zero hσ.ne' (inv_ne_zero hσs.ne'))
    have e : (σ * (σ * Real.sin (angle ρ))⁻¹)⁻¹ = Real.sin (angle ρ) := by
      have hs' := hs.ne'
      have hσ' := hσ.ne'
      field_simp
    rwa [e] at this
  have h4 : Tendsto (fun s => ‖w s‖ ^ (-p)) (𝓝[>] 0) (𝓝 ((σ * Real.sin (angle ρ)) ^ p)) := by
    have := hnorm.rpow_const (p := -p) (Or.inl (inv_ne_zero hσs.ne'))
    rwa [Real.inv_rpow hσs.le, Real.rpow_neg hσs.le, inv_inv] at this
  have hlim := (((h1.div h2 one_ne_zero).mul h3).const_mul (2 / π)).mul h4
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hdlim.eventually self_mem_nhdsWithin] with s hs0 hd0
  have hs0' : (0 : ℝ) < s := hs0
  have hd0' : 0 < d s := hd0
  have hn : 0 < ‖w s‖ := norm_pos_iff.2 (hw0 s)
  have hsin : ‖w s‖ * Real.sin (d s) = s / σ := (norm_mul_sin hσ hρ (s, 1)).2
  have hsind : Real.sin (d s) = s / σ / ‖w s‖ := by rw [eq_div_iff hn.ne', mul_comm]; exact hsin
  have hper : Real.sin (p * (w s).arg) = Real.sin (p * d s) := by
    rw [← Real.sin_pi_sub]
    congr 1
    have : p * angle ρ = π := by rw [hp, expo]; field_simp [hθ.1.ne']
    rw [hd]
    linear_combination (-1 : ℝ) * this
  change 2 / π * (Real.sin (p * d s) / d s / (Real.sin (d s) / d s) * (σ * ‖w s‖)⁻¹) * ‖w s‖ ^ (-p) =
    potDens p (w s) / s
  rw [potDens_eq (hw0 s), hper, hsind]
  have := hs0'.ne'
  have := hd0'.ne'
  have := hn.ne'
  have := hσ.ne'
  field_simp

/-- (a), second part: `y^{p+1} U(A(x,y)) / x → κ₀` as `y → ∞`, uniformly for bounded `x`. -/
theorem potDens_whiten_side {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℝ, TendstoUniformlyOn
      (fun y x : ℝ => y ^ (expo ρ + 1) * potDens (expo ρ) (whiten σ ρ (x, y)) / x) (fun _ => κ) atTop (Ioc 0 M) := by
  have hθ := angle_mem hρ
  have hs := sin_angle_pos hρ
  have hp : 0 < expo ρ := div_pos Real.pi_pos hθ.1
  have hκ : 0 < 2 / π * (expo ρ * Real.sin (angle ρ)) * (σ * Real.sin (angle ρ)) ^ expo ρ :=
    mul_pos (mul_pos (by positivity) (mul_pos hp hs)) (Real.rpow_pos_of_pos (mul_pos hσ hs) _)
  refine ⟨_, hκ, fun M => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 (tendsto_side hσ hρ) ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (M / δ)] with y hy hyM x hx
  have hxy : 0 < x / y := div_pos hx.1 hy
  have hlt : x / y < δ := by
    rw [div_lt_iff₀ hy]
    rw [div_lt_iff₀ hδ, mul_comm] at hyM
    exact lt_of_le_of_lt hx.2 hyM
  have hw : whiten σ ρ (x / y, 1) ≠ 0 := by
    intro h0
    have := whiten_im σ ρ (x / y, 1)
    rw [h0, Complex.zero_im] at this
    exact (one_div_pos.2 hσ).ne this
  have e : y ^ (expo ρ + 1) * potDens (expo ρ) (whiten σ ρ (x, y)) / x =
      potDens (expo ρ) (whiten σ ρ (x / y, 1)) / (x / y) := by
    have e1 : whiten σ ρ (x, y) = (y : ℂ) * whiten σ ρ (x / y, 1) := by
      rw [← whiten_smul]
      congr 1
      exact Prod.ext (by field_simp) (by ring)
    rw [e1, potDens_smul hy hw, Real.rpow_add hy, Real.rpow_one, Real.rpow_neg hy.le]
    have := (Real.rpow_pos_of_pos hy (expo ρ)).ne'
    have := hx.1.ne'
    have := hy.ne'
    field_simp
  rw [e, dist_comm]
  refine h hxy ?_
  rwa [Real.dist_0_eq_abs, abs_of_pos hxy]

end MoT.Sec24N4
