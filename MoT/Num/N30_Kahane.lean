import MoT.S03A5
import MoT.S03A9BA

/-!
# The concave comparison with one Gaussian variable: the function `G`

`G x = x/(1+x)` stands for the function `J(v) = 1 ∧ v` of the text. `comp_wick`: Kahane's inequality for a field and one Gaussian variable, in the form for `G`.
`G_Ph`, `int_G`: elementary bounds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.Anc MoT.S03F1 MoT.S03A1B MoT.S03A2 MoT.S03A5 MoT.S03A9B

/-- `x/(1+x)`, in place of `min(1,x)`. -/
def G (x : ℝ≥0∞) : ℝ≥0∞ := 1 - (x + 1)⁻¹

theorem G_mono : Monotone G := fun _ _ h => tsub_le_tsub_left (ENNReal.inv_le_inv.2 (add_le_add_left h 1)) 1

theorem G_cont : Continuous G := (ENNReal.continuous_sub_left ENNReal.one_ne_top).comp (continuous_inv.comp (continuous_id.add continuous_const))

theorem G_le_one (x : ℝ≥0∞) : G x ≤ 1 := tsub_le_self

theorem G_top : G ⊤ = 1 := by simp [G]

theorem G_real {x : ℝ} (hx : 0 ≤ x) : G (ENNReal.ofReal x) = ENNReal.ofReal (x / (x + 1)) := by
  unfold G
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hx zero_le_one, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; field_simp; ring

/-- Reduction to real numbers. -/
theorem G_cases {p : ℝ≥0∞ → Prop} (h1 : p ⊤) (h2 : ∀ x : ℝ, 0 ≤ x → p (ENNReal.ofReal x)) (x : ℝ≥0∞) : p x := by
  rcases eq_or_ne x ⊤ with rfl | h
  · exact h1
  · rw [← ENNReal.ofReal_toReal h]; exact h2 _ ENNReal.toReal_nonneg

theorem G_le (x : ℝ≥0∞) : G x ≤ x := by
  induction x using G_cases with
  | h1 => exact le_top
  | h2 x hx =>
    rw [G_real hx]; refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith

theorem min_le_G (x : ℝ≥0∞) : min 1 x ≤ 2 * G x := by
  induction x using G_cases with
  | h1 => rw [G_top]; simp
  | h2 x hx =>
    rw [G_real hx, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    rcases le_total 1 x with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; nlinarith

theorem G_add (x y : ℝ≥0∞) : G (x + y) ≤ G x + y := by
  induction x using G_cases with
  | h1 => rw [G_top]; exact (G_le_one _).trans le_self_add
  | h2 x hx =>
    induction y using G_cases with
    | h1 => simp
    | h2 y hy =>
      rw [← ENNReal.ofReal_add hx hy, G_real (by positivity), G_real hx, ← ENNReal.ofReal_add (by positivity) hy]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg hx hy) hx, mul_nonneg (mul_nonneg hx hy) hy, mul_nonneg hy hy]

theorem G_mul (u x : ℝ≥0∞) (hu : u ≠ ⊤) : min 1 u * G x ≤ G (u * x) := by
  rcases le_total 1 u with h | h
  · rw [min_eq_left h, one_mul]; exact G_mono (le_mul_of_one_le_left' h)
  · rw [min_eq_right h]
    induction x using G_cases with
    | h1 =>
      rcases eq_or_ne u 0 with rfl | h0
      · simp
      · rw [ENNReal.mul_top h0, G_top, mul_one]; exact h
    | h2 x hx =>
      obtain ⟨u, rfl⟩ : ∃ u' : ℝ, u = ENNReal.ofReal u' := ⟨u.toReal, (ENNReal.ofReal_toReal hu).symm⟩
      rcases le_total u 0 with h0 | h0
      · rw [ENNReal.ofReal_of_nonpos h0]; simp
      have h1 : u ≤ 1 := by simpa using h
      rw [← ENNReal.ofReal_mul h0, G_real hx, G_real (by positivity), ← ENNReal.ofReal_mul h0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg h0 hx, mul_nonneg (mul_nonneg h0 hx) (mul_nonneg hx (sub_nonneg.2 h1))]

/-- `G` by the convex function of `S03A9B`. -/
theorem G_Ph {δ : ℝ} (hδ : 0 < δ) (y : ℝ≥0∞) : G (ENNReal.ofReal δ⁻¹ * y) = 1 - ENNReal.ofReal δ * Ph 1 δ y := by
  unfold G Ph
  congr 1
  rw [ENNReal.rpow_neg, ENNReal.rpow_one]
  have h1 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have h2 : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
  have h3 : y + ENNReal.ofReal δ = ENNReal.ofReal δ * (ENNReal.ofReal δ⁻¹ * y + 1) := by
    rw [ENNReal.ofReal_inv_of_pos hδ, mul_add, ← mul_assoc, ENNReal.mul_inv_cancel h1 h2, one_mul, mul_one]
  rw [h3, ENNReal.mul_inv (Or.inl h1) (Or.inl h2), ← mul_assoc, ENNReal.mul_inv_cancel h1 h2, one_mul]

theorem int_G {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P) :
    ∫⁻ ω, G (ENNReal.ofReal δ⁻¹ * F ω) ∂P = 1 - ENNReal.ofReal δ * ∫⁻ ω, Ph 1 δ (F ω) ∂P := by
  have hm : AEMeasurable (fun ω => Ph 1 δ (F ω)) P := (Ph_cont 1 δ).measurable.comp_aemeasurable hF
  have h1 : ∀ ω, ENNReal.ofReal δ * Ph 1 δ (F ω) ≤ 1 := fun ω => by
    refine (mul_le_mul' le_rfl (Ph_le one_pos _)).trans ?_
    rw [ENNReal.rpow_neg, ENNReal.rpow_one, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top]
  simp only [G_Ph hδ]
  have h2 : ∫⁻ ω, ENNReal.ofReal δ * Ph 1 δ (F ω) ∂P ≤ 1 := by
    refine (lintegral_mono h1).trans ?_; rw [lintegral_one, measure_univ]
  rw [lintegral_sub' (hm.const_mul _) (h2.trans_lt ENNReal.one_lt_top).ne (ae_of_all _ h1), lintegral_one, measure_univ,
    lintegral_const_mul'' _ hm]

/-- One Gaussian variable as a process. -/
theorem const_gauss (V : ℝ≥0) (I : Type) : IsGaussianProcess (fun (_ : I) (x : ℝ) => x) (gaussianReal 0 V) ∧
    (∀ _ : I, ∫ x : ℝ, x ∂gaussianReal 0 V = 0) ∧ ∀ i j : I, covK (fun (_ : I) (x : ℝ) => x) (gaussianReal 0 V) i j = V := by
  refine ⟨⟨fun J => ?_⟩, fun _ => integral_id_gaussianReal, fun i j => ?_⟩
  · have h : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 V) := ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩
    exact h.map (ContinuousLinearMap.pi fun _ : J => ContinuousLinearMap.id ℝ ℝ)
  · show cov[fun x => x, fun x => x; gaussianReal 0 V] = V
    rw [covariance_self aemeasurable_id']; exact variance_id_gaussianReal

/-- The constant. -/
def kc (c : ℝ≥0) : ℝ≥0∞ := ∫⁻ x, min 1 (ex (x - c / 2)) ∂gaussianReal 0 c

theorem kc_pos (c : ℝ≥0) : kc c ≠ 0 := by
  have hm : Measurable fun x : ℝ => min 1 (ex (x - c / 2)) := measurable_const.min (measurable_ex.comp (measurable_id.sub_const _))
  intro h
  replace h := (lintegral_eq_zero_iff hm).1 h
  have h2 : ∀ᵐ x ∂gaussianReal 0 c, False := h.mono fun x hx => by
    have : (0 : ℝ≥0∞) < min 1 (ex (x - c / 2)) := lt_min one_pos (pos_iff_ne_zero.2 (ex_ne_zero _))
    exact this.ne' hx
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at h2
  exact IsProbabilityMeasure.ne_zero (gaussianReal 0 c) h2

theorem kc_top (c : ℝ≥0) : kc c ≠ ⊤ := by
  refine ((lintegral_mono fun x => min_le_left _ _).trans_lt ?_).ne
  rw [lintegral_one, measure_univ]; exact ENNReal.one_lt_top

/-- **The comparison for Wick exponentials.** -/
theorem comp_wick {I : Type} [MeasurableSpace I] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : I → Ω → ℝ} {m : Measure I}
    [IsProbabilityMeasure m] (hY : IsGaussianProcess Y P) (hY0 : ∀ i, P[Y i] = 0) (mY : Measurable fun q : I × Ω => wk Y P q.1 q.2)
    (c V : ℝ≥0) {S : Set I} (hS : ∀ᵐ i ∂m, i ∈ S) (hc : ∀ i ∈ S, ∀ j ∈ S, (V : ℝ) ≤ covK Y P i j + c) {t : ℝ} (ht : 0 < t) :
    kc c * ∫⁻ ω, G (ENNReal.ofReal t * ∫⁻ i, wk Y P i ω ∂m) ∂P ≤ ∫⁻ x, G (ENNReal.ofReal t * ex (x - V / 2)) ∂gaussianReal 0 V := by
  have hP := hY.isProbabilityMeasure
  obtain ⟨g1, g2, g3⟩ := const_gauss V I
  have hδ : 0 < t⁻¹ := inv_pos.2 ht
  have e0 : ∀ i x, wk (fun (_ : I) (x : ℝ) => x) (gaussianReal 0 V) i x = ex (x - V / 2) := fun i x => by unfold wk; rw [g3]
  have mX : Measurable fun q : I × ℝ => wk (fun (_ : I) (x : ℝ) => x) (gaussianReal 0 V) q.1 q.2 := by
    simp only [e0]; exact measurable_ex.comp (measurable_snd.sub_const _)
  have mF : Measurable fun ω => ∫⁻ i, wk Y P i ω ∂m := (mY.comp measurable_swap).lintegral_prod_right'
  have k := kahane_int (p := 1) one_pos hδ (m := m) g1 hY g2 hY0 mX mY c hS fun i hi j hj => by rw [g3]; exact hc i hi j hj
  simp only [e0, lintegral_const, measure_univ, mul_one] at k
  have e1 := int_G (P := gaussianReal 0 V) hδ (F := fun x => ex (x - V / 2)) (measurable_ex.comp (measurable_id.sub_const _)).aemeasurable
  have mE : Measurable fun z : Ω × ℝ => ex (z.2 - c / 2) * ∫⁻ i, wk Y P i z.1 ∂m :=
    (measurable_ex.comp (measurable_snd.sub_const _)).mul (mF.comp measurable_fst)
  have e2 := int_G (P := P.prod (gaussianReal 0 c)) hδ (F := fun z => ex (z.2 - c / 2) * ∫⁻ i, wk Y P i z.1 ∂m) mE.aemeasurable
  rw [inv_inv] at e1 e2
  rw [e1]
  refine le_trans ?_ ((le_of_eq e2).trans (tsub_le_tsub_left (mul_le_mul' le_rfl k) 1))
  have mG : Measurable fun ω => G (ENNReal.ofReal t * ∫⁻ i, wk Y P i ω ∂m) := G_cont.measurable.comp (mF.const_mul _)
  have mK : Measurable fun x : ℝ => min 1 (ex (x - c / 2)) := measurable_const.min (measurable_ex.comp (measurable_id.sub_const _))
  have e3 : kc c * ∫⁻ ω, G (ENNReal.ofReal t * ∫⁻ i, wk Y P i ω ∂m) ∂P =
      ∫⁻ z : Ω × ℝ, G (ENNReal.ofReal t * ∫⁻ i, wk Y P i z.1 ∂m) * min 1 (ex (z.2 - c / 2)) ∂(P.prod (gaussianReal 0 c)) := by
    rw [lintegral_prod_mul mG.aemeasurable mK.aemeasurable, mul_comm]; rfl
  rw [e3]
  refine lintegral_mono fun z => ?_
  rw [mul_comm, mul_left_comm]
  exact G_mul _ _ (ex_ne_top _)

end MoT.N30
