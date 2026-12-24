import MoT.S24N15AC

/-!
# 24.N15a, part E: the bias and the moments

* `law_T`, `norm_prod`: the law of the sample under the bias `x₀^{-λ_*}`, normalized.
* `mom_exp`: all exponential moments of `D + u` under the bias.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15A

open MoT.Anc MoT.For MoT.Sk24t

theorem law_T {Ω G : Type} [MeasurableSpace Ω] [MeasurableSpace G] {Q₀ : Measure Ω} [SFinite Q₀] {e : Measure ℝ} [SFinite e] {μ : Measure G} [SFinite μ]
    {g : Measure ℝ} [SFinite g] {T : Ω × ℝ → G × ℝ} (hT : Measurable T) (hl : (Q₀.prod e).map T = μ.prod g) {J : Ω → ℝ≥0∞} (mJ : Measurable J)
    {h : G → ℝ≥0∞} (mh : Measurable h) (he : ∀ᵐ q ∂Q₀.prod e, J q.1 = h (T q).1) :
    ((Q₀.withDensity J).prod e).map T = (μ.withDensity h).prod g := by
  have mh' : Measurable fun q : G × ℝ => h q.1 := mh.comp measurable_fst
  rw [prod_withDensity_left mJ, prod_withDensity_left mh, ← hl, withDensity_congr_ae he]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have h1 : Measurable fun q => h (T q).1 := mh'.comp hT
  have h2 : Measurable fun q => F (T q) := hF.comp hT
  rw [lintegral_map hF hT, lintegral_withDensity_eq_lintegral_mul _ h1 h2, lintegral_withDensity_eq_lintegral_mul _ mh' hF,
    lintegral_map (mh'.mul hF) hT]
  rfl

/-- The normalized product of a biased law and a finite measure. -/
theorem norm_prod {G : Type} [MeasurableSpace G] {μ : Measure G} [SFinite μ] {h : G → ℝ≥0∞} (mh : Measurable h) {g : Measure ℝ} [SFinite g]
    (h0 : 0 < ((μ.withDensity h).prod g) univ) (h1 : ((μ.withDensity h).prod g) univ < ⊤) :
    (0 < ∫⁻ x, h x ∂μ ∧ ∫⁻ x, h x ∂μ < ⊤) ∧ (0 < g univ ∧ g univ < ⊤) ∧
      IGBlueprint.normalize ((μ.withDensity h).prod g) = (μ.withDensity fun x => h x * (∫⁻ x, h x ∂μ)⁻¹).prod (IGBlueprint.normalize g) := by
  have e : ((μ.withDensity h).prod g) univ = (∫⁻ x, h x ∂μ) * g univ := by
    rw [← univ_prod_univ, Measure.prod_prod, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set Z := ∫⁻ x, h x ∂μ
  rw [e] at h0 h1
  have z0 : Z ≠ 0 := fun h => by simp [h] at h0
  have g0 : g univ ≠ 0 := fun h => by simp [h] at h0
  have zt : Z ≠ ⊤ := fun h => by rw [h, ENNReal.top_mul g0] at h1; exact lt_irrefl _ h1
  have gt : g univ ≠ ⊤ := fun h => by rw [h, ENNReal.mul_top z0] at h1; exact lt_irrefl _ h1
  refine ⟨⟨pos_iff_ne_zero.2 z0, zt.lt_top⟩, ⟨pos_iff_ne_zero.2 g0, gt.lt_top⟩, ?_⟩
  have e2 : (μ.withDensity fun x => h x * Z⁻¹) = Z⁻¹ • μ.withDensity h := by
    rw [← withDensity_smul _ mh]
    congr 1; funext x; simp [mul_comm]
  unfold IGBlueprint.normalize
  rw [e, e2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ENNReal.mul_inv (Or.inl z0) (Or.inl zt)]

variable {γ : ℝ}

/-- The law of `W`, not normalized. -/
def gW (γ : ℝ) : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun w => ENNReal.ofReal (w ^ (lamS γ - 1) * Real.exp (-w))

instance : SFinite (gW γ) := by unfold gW; infer_instance

theorem gW_pos : ∀ᵐ w ∂gW γ, 0 < w := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem gW_mom (hl : 0 < lamS γ) {r : ℝ} (hr : 0 ≤ r) : ∫⁻ w, ENNReal.ofReal (w ^ r) ∂gW γ < ⊤ := by
  have m1 : Measurable fun w : ℝ => ENNReal.ofReal (w ^ (lamS γ - 1) * Real.exp (-w)) := by fun_prop
  have m2 : Measurable fun w : ℝ => ENNReal.ofReal (w ^ r) := by fun_prop
  unfold gW
  rw [lintegral_withDensity_eq_lintegral_mul _ m1 m2]
  have h1 := Real.GammaIntegral_convergent (show 0 < lamS γ + r by linarith)
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_) h1.lintegral_lt_top
  have hw : 0 < w := hw
  show ENNReal.ofReal _ * ENNReal.ofReal _ = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show lamS γ + r - 1 = (lamS γ - 1) + r by ring, Real.rpow_add hw]; ring

/-- One value: the bias times `e^{s(D+u)}`. -/
theorem point_mom (hγ : 0 < γ) {s l : ℝ} (hs : 0 ≤ s) (hl : 0 < l) {x : ℝ≥0∞} (hx : x ≠ 0) (D : ℝ) {w : ℝ} (hw : 0 < w) :
    x ^ (-l) * ENNReal.ofReal (Real.exp (s * (D + uu γ x w))) ≤
      (x ^ (-(2 * (l + 2 * s / γ))) + ENNReal.ofReal (Real.exp (2 * s * D))) * ENNReal.ofReal (w ^ (2 * s / γ)) := by
  by_cases hxt : x = ⊤
  · rw [hxt, ENNReal.top_rpow_of_neg (by linarith), zero_mul]; exact zero_le
  set r := 2 * s / γ with hr
  lift x to ℝ≥0 using hxt
  have hx0 : (0 : ℝ) < x := by exact_mod_cast pos_iff_ne_zero.2 (by exact_mod_cast hx : x ≠ 0)
  have e1 : Real.exp (s * (D + uu γ x w)) = Real.exp (s * D) * (w ^ r * (x : ℝ) ^ (-r)) := by
    have e2 : s * (D + uu γ x w) = s * D + (Real.log w * r + Real.log x * (-r)) := by
      unfold uu
      rw [ENNReal.coe_toReal, Real.log_div hw.ne' hx0.ne', hr]
      field_simp; ring
    rw [e2, Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hw, Real.rpow_def_of_pos hx0]
  have cx (q : ℝ) : (x : ℝ≥0∞) ^ q = ENNReal.ofReal ((x : ℝ) ^ q) := by
    rw [← ENNReal.ofReal_rpow_of_pos hx0, ENNReal.ofReal_coe_nnreal]
  have hwr : 0 ≤ w ^ r := Real.rpow_nonneg hw.le _
  rw [cx, cx, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _), ← ENNReal.ofReal_add (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (add_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e1]
  have a1 : (x : ℝ) ^ (-(2 * (l + r))) = ((x : ℝ) ^ (-l) * (x : ℝ) ^ (-r)) ^ 2 := by
    rw [← Real.rpow_add hx0, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have a2 : Real.exp (2 * s * D) = Real.exp (s * D) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : (x : ℝ) ^ (-l) * (Real.exp (s * D) * (w ^ r * (x : ℝ) ^ (-r))) = (x : ℝ) ^ (-l) * (x : ℝ) ^ (-r) * Real.exp (s * D) * w ^ r := by ring
  rw [a1, a2, e3]
  have h3 : 0 ≤ (x : ℝ) ^ (-l) * (x : ℝ) ^ (-r) := by positivity
  have h4 := (Real.exp_pos (s * D)).le
  generalize (x : ℝ) ^ (-l) * (x : ℝ) ^ (-r) = a at h3 ⊢
  generalize Real.exp (s * D) = c at h4 ⊢
  have h5 : a * c ≤ a ^ 2 + c ^ 2 := by nlinarith [sq_nonneg (a - c), mul_nonneg h3 h4]
  exact mul_le_mul_of_nonneg_right h5 hwr

theorem mom_exp (hγ : 0 < γ) (hl : 0 < lamS γ) {μ : Measure HField} [SFinite μ] {x : HField → ℝ≥0∞} (mx : Measurable x) {D : HField → ℝ} (mD : Measurable D)
    (hx : ∀ q : ℝ, 0 < q → ∫⁻ G, x G ^ (-q) ∂μ < ⊤) (hD : ∀ s : ℝ, ∫⁻ G, ENNReal.ofReal (Real.exp (s * D G)) ∂μ < ⊤) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ q, x q.1 ^ (-lamS γ) * ENNReal.ofReal (Real.exp (s * (D q.1 + uu γ (x q.1) q.2))) ∂μ.prod (gW γ) < ⊤ := by
  have h0 : ∀ᵐ G ∂μ, x G ≠ 0 := by
    filter_upwards [ae_lt_top (mx.pow_const _) (hx 1 one_pos).ne] with G hG h
    rw [h, ENNReal.zero_rpow_of_neg (by norm_num)] at hG
    exact lt_irrefl _ hG
  set r := 2 * s / γ
  have hr : 0 ≤ r := by positivity
  have hle : ∀ᵐ q ∂μ.prod (gW γ), x q.1 ^ (-lamS γ) * ENNReal.ofReal (Real.exp (s * (D q.1 + uu γ (x q.1) q.2))) ≤
      (x q.1 ^ (-(2 * (lamS γ + r))) + ENNReal.ofReal (Real.exp (2 * s * D q.1))) * ENNReal.ofReal (q.2 ^ r) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0, Measure.quasiMeasurePreserving_snd.ae gW_pos] with q a b
    exact point_mom hγ hs hl a _ b
  refine (lintegral_mono_ae hle).trans_lt ?_
  have m1 : Measurable fun G => x G ^ (-(2 * (lamS γ + r))) + ENNReal.ofReal (Real.exp (2 * s * D G)) :=
    (mx.pow_const _).add (by fun_prop)
  have m2 : Measurable fun w : ℝ => ENNReal.ofReal (w ^ r) := by fun_prop
  rw [lintegral_prod_mul m1.aemeasurable m2.aemeasurable, lintegral_add_left (mx.pow_const _)]
  exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨hx _ (by positivity), hD _⟩) (gW_mom hl hr)

end MoT.S24N15A
