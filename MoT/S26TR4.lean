import MoT.S26TR4A
import MoT.S26TR4B

/-!
# 26.Tr4, centred data (prefix S26TR4)

Text `39-transfer.tex` 293-304. `N(μ,x)`, the area in the median chart of the half-plane with the root at `∞`, is Borel in the data, invariant
under the automorphisms of the disk, and continuous for weak convergence on the closed disk together with convergence of the roots.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace MoT.S26TR4

open MoT.Pf.S24_N10 (IsHalfArea chart medianChart medRe medIm)
open MoT.Pf.S24_L3 (mob)
open MoT.Sk26 (rootAt centredArea)

theorem measurable_mob (a c : ℂ) : Measurable (mob a c) := by
  unfold mob
  fun_prop

theorem invariant_centred (μ : Measure ℂ) (x a c : ℂ) (hx : ‖x‖ = 1) (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (h : IsHalfArea (μ.map (rootAt x))) :
    IsHalfArea ((μ.map (mob a c)).map (rootAt (mob a c x))) ∧ centredArea (μ.map (mob a c)) (mob a c x) = centredArea μ x := by
  set A : ℝ := Complex.normSq (x - a) / (1 - Complex.normSq a) with hA
  set T : ℝ := -2 * (starRingEnd ℂ a * x).im / (1 - Complex.normSq a) with hT
  have hApos : 0 < A := by
    refine div_pos (Complex.normSq_pos.2 (sub_ne_zero.2 fun e => ?_)) ?_
    · rw [e] at hx; exact ha.ne hx
    · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hm := Pf.S24_N10.equivariant_chart _ h A T hApos
  have e : (μ.map (mob a c)).map (rootAt (mob a c x)) = (μ.map (rootAt x)).map (chart A T) := by
    rw [Measure.map_map (measurable_rootAt _) (measurable_mob a c),
      Measure.map_map (Pf.S24_N10.continuous_chart_map A T).measurable (measurable_rootAt x)]
    exact Measure.map_congr ((ae_ball hx h).mono fun w hw => rootAt_mob hx ha hc hw)
  refine ⟨e ▸ hm.1, ?_⟩
  unfold centredArea
  have hmc : ∀ m, Measurable (medianChart m) := fun m => (Pf.S24_N10.continuous_chart_map _ _).measurable
  rw [e, Measure.map_map (hmc _) (Pf.S24_N10.continuous_chart_map A T).measurable]
  congr 1
  funext z
  exact hm.2 z

theorem integral_centred (μ : Measure ℂ) (x : ℂ) (f : C(OnePoint ℂ, ℝ)) :
    ∫ z, f z ∂centredArea μ x = ∫ w, f (chart (medIm (μ.map (rootAt x)))⁻¹
      (-(medRe (μ.map (rootAt x))) / medIm (μ.map (rootAt x))) (rootAt x w) : ℂ) ∂μ := by
  have hf : Continuous fun z : ℂ => f z := f.continuous.comp OnePoint.continuous_coe
  have hc := Pf.S24_N10.continuous_chart_map (medIm (μ.map (rootAt x)))⁻¹ (-(medRe (μ.map (rootAt x))) / medIm (μ.map (rootAt x)))
  unfold centredArea medianChart
  rw [integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_map (measurable_rootAt x).aemeasurable (hf.comp hc).aestronglyMeasurable

theorem continuous_centred (μ : Measure ℂ) (μn : ℕ → Measure ℂ) (x : ℂ) (xn : ℕ → ℂ) (hx : ‖x‖ = 1) (hxl : Tendsto xn atTop (𝓝 x))
    (hm : IsHalfArea (μ.map (rootAt x))) (hfin : ∀ n, IsFiniteMeasure (μn n)) (hcar : ∀ n, μn n (closedBall 0 1)ᶜ = 0)
    (h : ∀ g : C(ℂ, ℝ), Tendsto (fun n => ∫ z in closedBall 0 1, g z ∂μn n) atTop (𝓝 (∫ z in closedBall 0 1, g z ∂μ)))
    (f : C(OnePoint ℂ, ℝ)) : Tendsto (fun n => ∫ z, f z ∂centredArea (μn n) (xn n)) atTop (𝓝 (∫ z, f z ∂centredArea μ x)) := by
  have := finite_of_half hm
  have hball := ae_ball hx hm
  have e : μ.restrict (closedBall 0 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (hball.mono fun w hw => mem_closedBall_zero_iff.2 hw.le)
  have en : ∀ n, (μn n).restrict (closedBall 0 1) = μn n := fun n => Measure.restrict_eq_self_of_ae_mem (hcar n)
  simp only [e, en] at h
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hx ▸ one_pos)
  have h0 : μ {x} = 0 := measure_eq_zero_iff_ae_notMem.2 (hball.mono fun w hw (hwx : w = x) => by rw [hwx, hx] at hw; exact lt_irrefl _ hw)
  -- first the root charts, so the medians
  have hroot : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun n => ∫ z, f z ∂(μn n).map (rootAt (xn n))) atTop
      (𝓝 (∫ z, f z ∂μ.map (rootAt x))) := fun f => by
    have hf : Continuous fun z : ℂ => f z := f.continuous.comp OnePoint.continuous_coe
    have h1 := tendsto_chart hfin hcar h (p := (1, 0, x)) (pn := fun n => (1, 0, xn n))
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hxl)) one_pos hx0 h0 f
    have hid : ∀ z, chart 1 0 z = z := fun z => by simp [chart]
    simp only [hid] at h1
    rw [integral_map (measurable_rootAt x).aemeasurable hf.aestronglyMeasurable]
    refine h1.congr fun n => ?_
    rw [integral_map (measurable_rootAt _).aemeasurable hf.aestronglyMeasurable]
  obtain ⟨hre, him⟩ := Pf.S24_N10.continuous_chart _ hm _ (fun n => have := hfin n; Measure.isFiniteMeasure_map _ _) hroot
  have hpos := Pf.S24_N10.medIm_pos hm
  -- then the centred charts
  simp only [integral_centred]
  exact tendsto_chart hfin hcar h
    (p := ((medIm (μ.map (rootAt x)))⁻¹, -(medRe (μ.map (rootAt x))) / medIm (μ.map (rootAt x)), x))
    (pn := fun n => ((medIm ((μn n).map (rootAt (xn n))))⁻¹,
      -(medRe ((μn n).map (rootAt (xn n)))) / medIm ((μn n).map (rootAt (xn n))), xn n))
    ((him.inv₀ hpos.ne').prodMk_nhds ((hre.neg.div him hpos.ne').prodMk_nhds hxl)) (inv_pos.2 hpos) hx0 h0 f

/-- **26.Tr4, centred data** (`39-transfer` 293-304). `N(μ,x)` is Borel in the data; it does not change under automorphisms of the disk; it is
continuous for weak convergence on the closed disk together with convergence of the roots, if the limit is an area in the sense of 24.N10. -/
theorem n26_Tr4 :
    (∀ (E : Type) [MeasurableSpace E] (μ : E → Measure ℂ) (x : E → ℂ), Measurable μ → (∀ e, IsFiniteMeasure (μ e)) → Measurable x →
      Measurable fun e => centredArea (μ e) (x e)) ∧
    (∀ (μ : Measure ℂ) (x a c : ℂ), ‖x‖ = 1 → ‖a‖ < 1 → ‖c‖ = 1 → Pf.S24_N10.IsHalfArea (μ.map (rootAt x)) →
      Pf.S24_N10.IsHalfArea ((μ.map (Pf.S24_L3.mob a c)).map (rootAt (Pf.S24_L3.mob a c x))) ∧
        centredArea (μ.map (Pf.S24_L3.mob a c)) (Pf.S24_L3.mob a c x) = centredArea μ x) ∧
    ∀ (μ : Measure ℂ) (μn : ℕ → Measure ℂ) (x : ℂ) (xn : ℕ → ℂ), ‖x‖ = 1 → (∀ n, ‖xn n‖ = 1) → Tendsto xn atTop (𝓝 x) →
      Pf.S24_N10.IsHalfArea (μ.map (rootAt x)) → (∀ n, IsFiniteMeasure (μn n)) → (∀ n, μn n (closedBall 0 1)ᶜ = 0) →
      (∀ g : C(ℂ, ℝ), Tendsto (fun n => ∫ z in closedBall 0 1, g z ∂μn n) atTop (𝓝 (∫ z in closedBall 0 1, g z ∂μ))) →
      ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun n => ∫ z, f z ∂centredArea (μn n) (xn n)) atTop (𝓝 (∫ z, f z ∂centredArea μ x)) :=
  ⟨measurable_centred, invariant_centred, fun μ μn x xn hx _ hxl hm hfin hcar h f => continuous_centred μ μn x xn hx hxl hm hfin hcar h f⟩

end MoT.S26TR4
