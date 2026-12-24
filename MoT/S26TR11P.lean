import MoT.S26TR11O
import MoT.S26B
import MoT.S26TR11B
import MoT.S26TR11LA
import MoT.S26TR7F

/-!
# 26.Tr11, part P: the limit of the fields of one sample
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Pf.S24_N10 MoT.Sk24t
open MoT.Anc MoT.For MoT.S03A1B

variable {γ : ℝ}

/-- **The fields of one sample.** -/
theorem fields_lim (hγ : γ ∈ Ioo 0 2) {φ : ℕ → C(Sph, ℝ)} (hφ : DenseRange φ) {H : HField → ℝ} {g : ℕ → HField} {x R c t : ℕ → ℝ}
    (hg : ∀ n, Tame γ (g n)) (hx : ∀ n, 0 < x n) (hR : ∀ n, 0 < R n) (hc : ∀ n, 0 < c n) {k₀ : HField} (h0 : Tame γ k₀)
    (hlim : Tendsto (fun n => tagObs γ φ H (R n) (atTag γ 1 (g n, x n))) atTop (𝓝 (diskObs γ φ k₀))) {p : ℕ → HField}
    (hp : ∀ n, p n = chg γ hWin (chart (c n) (t n)) (IGBlueprint.shift (g n) (2 / γ * Real.log (R n)⁻¹))) (hb : ∀ n, IsBalanced (qArea γ (p n))) :
    (∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun n => ∫ z, f z ∂qArea γ (p n)) atTop (𝓝 (∫ z, f z ∂qArea γ (S26TR7.cen γ k₀)))) ∧
    (∀ f : C(Sph, ℝ), Tendsto (fun n => ∫ y, f (realPt y) ∂rootLen γ (p n)) atTop (𝓝 (∫ y, f (realPt y) ∂rootLen γ (S26TR7.cen γ k₀)))) ∧
    Tendsto (fun n => (R n)⁻¹ * (bankTotal γ (g n) .right).toReal) atTop (𝓝 (perimeter γ k₀)) ∧
    rootLen γ (S26TR7.cen γ k₀) univ = ENNReal.ofReal (perimeter γ k₀) ∧ qArea γ (S26TR7.cen γ k₀) = (qArea γ k₀).map (medianChart (qArea γ k₀)) := by
  have hγ0 := hγ.1
  set α : ℕ → ℝ := fun n => x n * Real.exp (-1) with hα
  have hα0 : ∀ n, 0 < α n := fun n => mul_pos (hx n) (Real.exp_pos _)
  set k : ℕ → HField := fun n => atTag γ 1 (g n, x n) with hk
  set E : ℕ → ℝ := fun n => Real.exp (H (k n)) with hE
  have hE0 : ∀ n, 0 < E n := fun n => Real.exp_pos _
  have hk1 : ∀ n, k n = chg γ hWin (mulChart ((α n : ℝ) : ℂ)) (g n) := fun n => rfl
  have hk2 : ∀ n, k n = chg γ hWin (chart (α n) 0) (g n) := fun n => by rw [chart_aff, S33P1.aff_zero]; exact hk1 n
  have kA : ∀ n, qArea γ (k n) = (qArea γ (g n)).map (chart (α n)⁻¹ 0) := fun n => by
    rw [hk2, S26B.area_aff hγ (hg n).good 0 (hα0 n), neg_zero, zero_div]
  have kL : ∀ n, qLen γ (k n) = (qLen γ (g n)).map (fun y => y / α n) := fun n => (tame_dil hγ (hg n) (hα0 n)).1
  have mc : ∀ a t : ℝ, Measurable (chart a t) := fun a t => (continuous_chart_map a t).measurable
  -- the areas and the lengths at the tag
  set B : ℕ → ℝ := fun n => E n / α n with hB
  have hB0 : ∀ n, 0 < B n := fun n => div_pos (hE0 n) (hα0 n)
  set S : ℕ → ℝ := fun n => E n * Real.exp 1 with hS
  set μ : ℕ → Measure ℂ := fun n => ENNReal.ofReal ((R n ^ 2)⁻¹) • (qArea γ (g n)).map (chart (B n) (-S n)) with hμ
  set ν : ℕ → Measure ℝ := fun n => ENNReal.ofReal ((R n)⁻¹) • (qLen γ (g n)).map (fun y => B n * y + -S n) with hν
  have hr2 : ∀ n, 0 < (R n ^ 2)⁻¹ := fun n => inv_pos.2 (pow_pos (hR n) 2)
  have hr1 : ∀ n, 0 < (R n)⁻¹ := fun n => inv_pos.2 (hR n)
  have hμh : ∀ n, IsHalfArea (μ n) := fun n =>
    S26B.half_smul (isHalfArea_map (hg n).half (hB0 n)) (ENNReal.ofReal_pos.2 (hr2 n)).ne' ENNReal.ofReal_ne_top
  have hνf : ∀ n, IsFiniteMeasure (ν n) := fun n => by
    have : IsFiniteMeasure (qLen γ (g n)) := ⟨(hg n).fin⟩
    have : IsFiniteMeasure ((qLen γ (g n)).map (fun y => B n * y + -S n)) := Measure.isFiniteMeasure_map _ _
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hq0 : IsFiniteMeasure (qLen γ k₀) := ⟨h0.fin⟩
  have oA : ∀ n i, (tagObs γ φ H (R n) (k n)).1 i = ∫ z, φ i (pt z) ∂μ n := fun n i => by
    have hf : Measurable fun z : ℂ => φ i (pt z) := (φ i).continuous.measurable.comp Lim.measurable_pt
    rw [hμ]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal (hr2 n).le, smul_eq_mul]
    rw [integral_map (mc _ _).aemeasurable hf.aestronglyMeasurable]
    show (R n ^ 2)⁻¹ * ∫ z, φ i (pt (E n * (z - Real.exp 1))) ∂qArea γ (k n) = _
    have hf' : Measurable fun z : ℂ => φ i (pt (E n * (z - Real.exp 1))) :=
      hf.comp (g := fun z : ℂ => φ i (pt z)) (f := fun z : ℂ => E n * (z - Real.exp 1)) (by fun_prop)
    rw [kA, integral_map (mc _ _).aemeasurable hf'.aestronglyMeasurable]
    congr 2; funext z; congr 2
    simp only [chart, hB, hS]; push_cast; ring
  have oL : ∀ n i, (tagObs γ φ H (R n) (k n)).2.1 i = ∫ y, φ i (realPt y) ∂ν n := fun n i => by
    have hf : Measurable fun y : ℝ => φ i (realPt y) := (φ i).continuous.measurable.comp Lim.measurable_realPt
    rw [hν]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal (hr1 n).le, smul_eq_mul]
    rw [integral_map (Measurable.aemeasurable (by fun_prop)) hf.aestronglyMeasurable]
    show (R n)⁻¹ * ∫ y, φ i (realPt (E n * (y - Real.exp 1))) ∂qLen γ (k n) = _
    have hf' : Measurable fun y : ℝ => φ i (realPt (E n * (y - Real.exp 1))) :=
      hf.comp (g := fun y : ℝ => φ i (realPt y)) (f := fun y : ℝ => E n * (y - Real.exp 1)) (by fun_prop)
    rw [kL, integral_map (Measurable.aemeasurable (by fun_prop)) hf'.aestronglyMeasurable]
    congr 2; funext y; congr 2
    simp only [hB, hS]; ring
  have l1 : ∀ i, Tendsto (fun n => ∫ z, φ i (pt z) ∂μ n) atTop (𝓝 (∫ z, φ i (pt z) ∂qArea γ k₀)) := fun i => by
    have := ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hlim
    exact this.congr fun n => oA n i
  have l2 : ∀ i, Tendsto (fun n => ∫ y, φ i (realPt y) ∂ν n) atTop (𝓝 (∫ y, φ i (realPt y) ∂qLen γ k₀)) := fun i => by
    have := ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hlim
    exact this.congr fun n => oL n i
  have l3 : Tendsto (fun n => (R n)⁻¹ * (bankTotal γ (g n) .right).toReal) atTop (𝓝 (perimeter γ k₀)) := by
    have := (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hlim
    refine this.congr fun n => ?_
    show (R n)⁻¹ * (bankTotal γ (k n) .right).toReal = _
    rw [hk1, (tame_dil hγ (hg n) (hα0 n)).2]
  have w1 : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun n => ∫ z, f z ∂μ n) atTop (𝓝 (∫ z, f z ∂qArea γ k₀)) :=
    weak_all (e := pt) Lim.measurable_pt hφ (fun n => (hμh n).1) h0.half.1 l1
  have w2 : ∀ f : C(Sph, ℝ), Tendsto (fun n => ∫ y, f (realPt y) ∂ν n) atTop (𝓝 (∫ y, f (realPt y) ∂qLen γ k₀)) :=
    weak_all Lim.measurable_realPt hφ hνf hq0 l2
  -- the centred charts
  set a : ℕ → ℝ := fun n => (c n)⁻¹ / B n with ha
  set b : ℕ → ℝ := fun n => -t n / c n + a n * S n with hbd
  have ha0 : ∀ n, 0 < a n := fun n => div_pos (inv_pos.2 (hc n)) (hB0 n)
  have haB : ∀ n, a n * B n = (c n)⁻¹ := fun n => div_mul_cancel₀ _ (hB0 n).ne'
  have ex1 : ∀ n, Real.exp (γ * (2 / γ * Real.log (R n)⁻¹)) = (R n ^ 2)⁻¹ := fun n => by
    rw [show γ * (2 / γ * Real.log (R n)⁻¹) = Real.log (R n)⁻¹ + Real.log (R n)⁻¹ by field_simp; ring, Real.exp_add, Real.exp_log (hr1 n)]
    rw [← mul_inv, pow_two]
  have ex2 : ∀ n, Real.exp (γ / 2 * (2 / γ * Real.log (R n)⁻¹)) = (R n)⁻¹ := fun n => by
    rw [show γ / 2 * (2 / γ * Real.log (R n)⁻¹) = Real.log (R n)⁻¹ by field_simp, Real.exp_log (hr1 n)]
  have pA : ∀ n, qArea γ (p n) = (μ n).map (chart (a n) (b n)) := fun n => by
    rw [hp, tame_area hγ (hg n) _ _ (hc n), ex1, show μ n = ENNReal.ofReal ((R n ^ 2)⁻¹) • (qArea γ (g n)).map (chart (B n) (-S n)) from rfl, Measure.map_smul _ (mc _ _).aemeasurable, Measure.map_map (mc _ _) (mc _ _), chart_comp, haB]
    congr 3; simp only [hbd]; ring
  have pL : ∀ n, rootLen γ (p n) = (ν n).map (fun y => a n * y + b n) := fun n => by
    rw [hp, tame_len hγ (hg n) _ _ (hc n), ex2, show ν n = ENNReal.ofReal ((R n)⁻¹) • (qLen γ (g n)).map (fun y => B n * y + -S n) from rfl, Measure.map_smul _ (Measurable.aemeasurable (by fun_prop)), Measure.map_map (by fun_prop) (by fun_prop), (hg n).len]
    congr 2; funext y
    simp only [Function.comp, hbd]
    rw [show a n * (B n * y + -S n) + (-t n / c n + a n * S n) = (a n * B n) * y - t n / c n by ring, haB]
    field_simp
  have hab : ∀ n, a n = (medIm (μ n))⁻¹ ∧ b n = -(medRe (μ n)) / medIm (μ n) := fun n =>
    (existsUnique_chart _ (hμh n)).2.2 _ _ (ha0 n) (by rw [← pA]; exact hb n)
  have hd := medIm_pos h0.half
  obtain ⟨m1, m2⟩ := continuous_chart _ h0.half μ (fun n => (hμh n).1) w1
  have a1 : Tendsto a atTop (𝓝 (medIm (qArea γ k₀))⁻¹) := (m2.inv₀ hd.ne').congr fun n => (hab n).1.symm
  have b1 : Tendsto b atTop (𝓝 (-(medRe (qArea γ k₀)) / medIm (qArea γ k₀))) := (m1.neg.div m2 hd.ne').congr fun n => (hab n).2.symm
  -- the limit field
  have hs : S26TR7.scl (qArea γ k₀) = medIm (qArea γ k₀) := Real.exp_log hd
  have c1 : qArea γ (S26TR7.cen γ k₀) = (qArea γ k₀).map (medianChart (qArea γ k₀)) := by
    rw [S26TR7.cen, hs, S26B.area_aff hγ h0.good _ hd]; rfl
  have c2 : rootLen γ (S26TR7.cen γ k₀) = (qLen γ k₀).map (fun y => (medIm (qArea γ k₀))⁻¹ * y + -(medRe (qArea γ k₀)) / medIm (qArea γ k₀)) := by
    rw [S26TR7.cen, hs, chart_aff, (S33P1.root_aff hγ h0.ev _ hd).2, h0.len]
    congr 1; funext y; field_simp; ring
  refine ⟨fun f => ?_, fun f => ?_, l3, ?_, c1⟩
  · rw [c1]
    refine (balanced_lim hμh h0.half w1 f).congr fun n => ?_
    rw [pA, medianChart, (hab n).1, (hab n).2]
  · have hf : Measurable fun y : ℝ => f (realPt y) := f.continuous.measurable.comp Lim.measurable_realPt
    set a₀ := (medIm (qArea γ k₀))⁻¹
    set b₀ := -(medRe (qArea γ k₀)) / medIm (qArea γ k₀)
    have e1 : ∀ (a b : ℝ) (m : Measure ℝ), ∫ y, f (realPt y) ∂m.map (fun y => a * y + b) = ∫ y, f (realPt (a * y + b)) ∂m := fun a b m =>
      integral_map (Measurable.aemeasurable (by fun_prop)) hf.aestronglyMeasurable
    have w3 : Tendsto (fun n => ∫ y, f (realPt (a₀ * y + b₀)) ∂ν n) atTop (𝓝 (∫ y, f (realPt (a₀ * y + b₀)) ∂qLen γ k₀)) := by
      have := w2 (f.comp ⟨_, continuous_affSph b₀ (inv_pos.2 hd)⟩)
      simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, aff_pt] using this
    have hmass : Tendsto (fun n => (ν n).real univ) atTop (𝓝 ((qLen γ k₀).real univ)) := by
      have := w2 1
      simpa using this
    have e2 : ∀ n, ∫ y, f (realPt y) ∂rootLen γ (p n) = ∫ y, f (realPt (a n * y + b n)) ∂ν n := fun n => by rw [pL, e1]
    rw [c2, e1]
    simp only [e2]
    refine tendsto_of_tendsto_of_dist w3 ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := (qLen γ k₀).real univ + 1 with hM
    have hM0 : 0 < M := by have := measureReal_nonneg (μ := qLen γ k₀) (s := univ); linarith
    filter_upwards [hmass.eventually_le_const (show (qLen γ k₀).real univ < M by linarith),
      aff_uniform f (inv_pos.2 hd) a1 b1 (ε / (2 * M)) (by positivity)] with n h1 h2
    have hi : ∀ a b : ℝ, Integrable (fun y => f (realPt (a * y + b))) (ν n) := fun a b =>
      Integrable.of_bound (hf.comp (g := fun y : ℝ => f (realPt y)) (f := fun y : ℝ => a * y + b) (by fun_prop)).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun y => f.norm_coe_le_norm _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, ← integral_sub (hi _ _) (hi _ _)]
    calc _ ≤ ε / (2 * M) * (ν n).real univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun y => h2 y)
      _ ≤ ε / (2 * M) * M := by gcongr
      _ < ε := by field_simp; linarith
  · rw [c2, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, perimeter, S24N15C.len_univ, ENNReal.ofReal_toReal h0.fin.ne]

end MoT.S26TR11
