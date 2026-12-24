import MoT.S26TR11A

/-!
# 26.Tr11, part B: weak convergence on the closed half-plane passes to the balanced charts

`weak_all`: convergence of the integrals of a dense sequence of test functions is enough. `balanced_lim`: 24.N10 for areas in the half-plane, from 26.Tr4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal

namespace MoT.S26TR11

open MoT.Sfc MoT.Sk26 MoT.Lev
open MoT.Pf.S24_N10

/-- A dense sequence of test functions decides, also for measures given by maps into the sphere. -/
theorem weak_all {X : Type} [MeasurableSpace X] {e : X → Sph} (he : Measurable e) {φ : ℕ → C(Sph, ℝ)} (hφ : DenseRange φ)
    {m : ℕ → Measure X} {m₀ : Measure X} (hm : ∀ n, IsFiniteMeasure (m n)) (h0 : IsFiniteMeasure m₀)
    (h : ∀ i, Tendsto (fun n => ∫ x, φ i (e x) ∂m n) atTop (𝓝 (∫ x, φ i (e x) ∂m₀))) (f : C(Sph, ℝ)) :
    Tendsto (fun n => ∫ x, f (e x) ∂m n) atTop (𝓝 (∫ x, f (e x) ∂m₀)) := by
  have hint : ∀ (μ : Measure X), IsFiniteMeasure μ → ∀ f : C(Sph, ℝ), Integrable (fun x => f (e x)) μ := fun μ _ f =>
    Integrable.of_bound (f.continuous.measurable.comp he).aestronglyMeasurable ‖f‖ (ae_of_all _ fun x => f.norm_coe_le_norm _)
  have hdiff : ∀ (μ : Measure X), IsFiniteMeasure μ → ∀ f g : C(Sph, ℝ), |∫ x, f (e x) ∂μ - ∫ x, g (e x) ∂μ| ≤ ‖f - g‖ * μ.real univ := fun μ _ f g => by
    rw [← integral_sub (hint μ inferInstance f) (hint μ inferInstance g), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => (f - g).norm_coe_le_norm (e x))
  -- the masses are bounded
  obtain ⟨i₁, hi₁⟩ := hφ.exists_dist_lt (1 : C(Sph, ℝ)) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hmass : ∀ (μ : Measure X), IsFiniteMeasure μ → μ.real univ ≤ 2 * ∫ x, φ i₁ (e x) ∂μ := fun μ _ => by
    have h1 := hdiff μ inferInstance 1 (φ i₁)
    have h2 : ∫ x, (1 : C(Sph, ℝ)) (e x) ∂μ = μ.real univ := by simp
    rw [h2] at h1
    have h3 : ‖(1 : C(Sph, ℝ)) - φ i₁‖ ≤ 1 / 2 := by rw [← dist_eq_norm]; exact hi₁.le
    have h4 := (abs_le.1 h1).2
    nlinarith [measureReal_nonneg (μ := μ) (s := univ)]
  set K := 2 * ∫ x, φ i₁ (e x) ∂m₀ + 1 with hK
  have hK0 : m₀.real univ ≤ K := (hmass m₀ h0).trans (by linarith)
  have hKp : 0 < K := by have := hmass m₀ h0; have := measureReal_nonneg (μ := m₀) (s := univ); linarith
  have hKn : ∀ᶠ n in atTop, (m n).real univ ≤ K := by
    filter_upwards [((h i₁).const_mul 2).eventually_lt_const (show 2 * ∫ x, φ i₁ (e x) ∂m₀ < K by linarith)] with n hn
    exact (hmass _ (hm n)).trans hn.le
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨i, hi⟩ := hφ.exists_dist_lt f (show 0 < ε / (4 * K) by positivity)
  rw [dist_eq_norm] at hi
  have h5 := (Metric.tendsto_nhds.1 (h i)) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h5.and hKn)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h6, h7⟩ := hN n hn.le
  have hb : ∀ (μ : Measure X), IsFiniteMeasure μ → μ.real univ ≤ K → |∫ x, f (e x) ∂μ - ∫ x, φ i (e x) ∂μ| ≤ ε / 4 := fun μ hμ hle => by
    refine (hdiff μ hμ f (φ i)).trans ((mul_le_mul hi.le hle measureReal_nonneg (by positivity)).trans (le_of_eq ?_))
    field_simp
  have h8 := abs_le.1 (hb _ (hm n) h7)
  have h9 := abs_le.1 (hb _ h0 hK0)
  rw [Real.dist_eq] at h6 ⊢
  have h10 := abs_lt.1 h6
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem centred_cay {m : Measure ℂ} (hm : IsHalfArea m) : (m.map cay).map (rootAt 1) = m ∧ centredArea (m.map cay) 1 = m.map (medianChart m) := by
  have h : (m.map cay).map (rootAt 1) = m := by
    rw [Measure.map_map (S26TR4.measurable_rootAt 1) measurable_cay]
    have h3 : m.map (rootAt 1 ∘ cay) = m.map id := Measure.map_congr ((ae_pos hm).mono fun z hz => rootAt_cay hz)
    rw [h3, Measure.map_id]
  exact ⟨h, by rw [centredArea, h]⟩

/-- **24.N10 for areas in the half-plane**: the balanced areas converge with the areas. -/
theorem balanced_lim {m : ℕ → Measure ℂ} {m₀ : Measure ℂ} (hm : ∀ n, IsHalfArea (m n)) (h0 : IsHalfArea m₀)
    (h : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun n => ∫ z, f z ∂m n) atTop (𝓝 (∫ z, f z ∂m₀))) (f : C(OnePoint ℂ, ℝ)) :
    Tendsto (fun n => ∫ z, f z ∂(m n).map (medianChart (m n))) atTop (𝓝 (∫ z, f z ∂m₀.map (medianChart m₀))) := by
  have hcar : ∀ m : Measure ℂ, IsHalfArea m → (m.map cay) (closedBall 0 1)ᶜ = 0 := fun m hm => by
    rw [Measure.map_apply measurable_cay isClosed_closedBall.measurableSet.compl]
    refine measure_mono_null (fun z hz => ?_) hm.2.1
    exact fun h' => hz (mem_closedBall_zero_iff.2 (norm_cay h').le)
  have hres : ∀ m : Measure ℂ, IsHalfArea m → (m.map cay).restrict (closedBall 0 1) = m.map cay := fun m hm =>
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (hcar m hm))
  have key := S26TR4.continuous_centred (m₀.map cay) (fun n => (m n).map cay) 1 (fun _ => 1) (by simp) tendsto_const_nhds
    (by rw [(centred_cay h0).1]; exact h0) (fun n => have := (hm n).1; Measure.isFiniteMeasure_map _ _) (fun n => hcar _ (hm n)) (fun g => ?_) f
  · simpa only [(centred_cay h0).2, (centred_cay (hm _)).2] using key
  · obtain ⟨f, hf⟩ := exists_test g.continuous
    have h1 : ∀ m : Measure ℂ, IsHalfArea m → ∫ w in closedBall 0 1, g w ∂m.map cay = ∫ z : ℂ, f z ∂m := fun m hm => by
      rw [hres m hm, integral_map measurable_cay.aemeasurable g.continuous.aestronglyMeasurable]
      exact integral_congr_ae ((ae_pos hm).mono fun z hz => (hf z hz).symm)
    simp only [h1 _ (hm _), h1 _ h0]
    exact h f

/-- The balanced image under an affine chart is the image under the median chart. -/
theorem median_of_aff {m : Measure ℂ} (hm : IsHalfArea m) {a t : ℝ} (ha : 0 < a) (hb : IsBalanced (m.map (chart a t))) :
    m.map (chart a t) = m.map (medianChart m) := by
  obtain ⟨-, -, h⟩ := existsUnique_chart m hm
  obtain ⟨h1, h2⟩ := h a t ha hb
  rw [medianChart, h1, h2]

theorem chart_comp (a t b s : ℝ) : chart a t ∘ chart b s = chart (a * b) (a * s + t) := by
  funext z; simp only [Function.comp, chart]; push_cast; ring

end MoT.S26TR11
