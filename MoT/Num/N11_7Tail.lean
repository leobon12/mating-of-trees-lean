import Mathlib.MeasureTheory.Measure.Portmanteau
/-! # Convergence in law from approximations with a uniformly small error

For statement 11.7: the approximations are the chord stopped at a finite time, and the error is what the chord does
after that time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
namespace MoT.Num.N11_7

variable {α E ι : Type*} [MeasurableSpace α] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The error of one approximation in the integral of a Lipschitz function. -/
theorem dist_integral_approx_le {μ : Measure α} [IsProbabilityMeasure μ] {X : α → E} (hX : AEMeasurable X μ)
    {g : E → E} (hg : Continuous g) {F : E → ℝ} {C : ℝ} (hF : ∀ x y, dist (F x) (F y) ≤ C) {L : ℝ≥0}
    (hL : LipschitzWith L F) {δ ε : ℝ} (hδ : 0 ≤ δ) (h : μ.real {a | δ < dist (X a) (g (X a))} ≤ ε)
    {x₀ : E} :
    dist (∫ a, F (X a) ∂μ) (∫ a, F (g (X a)) ∂μ) ≤ L * δ + C * ε := by
  have hC : 0 ≤ C := dist_nonneg.trans (hF x₀ x₀)
  have hFm : Measurable F := hL.continuous.measurable
  have hb : ∀ x, ‖F x‖ ≤ ‖F x₀‖ + C := fun x => by
    have h1 := hF x x₀
    rw [dist_eq_norm] at h1
    have h2 := norm_le_insert' (F x) (F x₀)
    linarith
  have h1 : AEMeasurable (fun a => F (X a)) μ := hFm.comp_aemeasurable hX
  have h2 : AEMeasurable (fun a => F (g (X a))) μ := (hFm.comp hg.measurable).comp_aemeasurable hX
  have i1 : Integrable (fun a => F (X a)) μ :=
    (integrable_const (‖F x₀‖ + C)).mono' h1.aestronglyMeasurable (Eventually.of_forall fun a => hb _)
  have i2 : Integrable (fun a => F (g (X a))) μ :=
    (integrable_const (‖F x₀‖ + C)).mono' h2.aestronglyMeasurable (Eventually.of_forall fun a => hb _)
  set S := toMeasurable μ {a | δ < dist (X a) (g (X a))} with hS
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hSr : μ.real S ≤ ε := by
    rw [measureReal_def, hS, measure_toMeasurable]; exact h
  have hpt : ∀ a, ‖F (X a) - F (g (X a))‖ ≤ L * δ + S.indicator (fun _ => C) a := by
    intro a
    by_cases ha : a ∈ S
    · rw [indicator_of_mem ha, ← dist_eq_norm]
      have : (0 : ℝ) ≤ L * δ := mul_nonneg L.2 hδ
      linarith [hF (X a) (g (X a))]
    · rw [indicator_of_notMem ha, add_zero, ← dist_eq_norm]
      have : dist (X a) (g (X a)) ≤ δ := not_lt.1 fun hlt => ha (subset_toMeasurable _ _ hlt)
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left this L.2)
  have i3 : Integrable (S.indicator fun _ => C) μ := (integrable_const C).indicator hSm
  rw [dist_eq_norm, ← integral_sub i1 i2]
  refine (norm_integral_le_of_norm_le ((integrable_const _).add i3) (Eventually.of_forall hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) i3, integral_const, probReal_univ, one_smul, integral_indicator_const _ hSm,
    smul_eq_mul, mul_comm (μ.real S)]
  gcongr

/-- If each approximation `g n ∘ X` converges in law along `l` and the error of `g n` is small in probability,
uniformly along `l` and for the limit, then `X` converges in law. -/
theorem tendsto_integral_of_approx {l : Filter ι} [l.IsCountablyGenerated] {μ : ι → Measure α} {ν : Measure α} [IsProbabilityMeasure ν]
    (hμ : ∀ᶠ i in l, IsProbabilityMeasure (μ i)) {X : α → E} (hXμ : ∀ᶠ i in l, AEMeasurable X (μ i))
    (hXν : AEMeasurable X ν) {g : ℕ → E → E} (hg : ∀ n, Continuous (g n))
    (hfin : ∀ n (F : E →ᵇ ℝ), Tendsto (fun i => ∫ a, F (g n (X a)) ∂μ i) l (𝓝 (∫ a, F (g n (X a)) ∂ν)))
    (htail : ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (∀ᶠ i in l, (μ i).real {a | δ < dist (X a) (g n (X a))} ≤ ε) ∧
        ν.real {a | δ < dist (X a) (g n (X a))} ≤ ε) (F : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ a, F (X a) ∂μ i) l (𝓝 (∫ a, F (X a) ∂ν)) := by
  classical
  have : IsProbabilityMeasure (ν.map X) := (Measure.isProbabilityMeasure_map_iff hXν).2 inferInstance
  obtain ⟨x₀⟩ : Nonempty E := by
    obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure ν
    exact ⟨X a⟩
  let P : ι → ProbabilityMeasure E := fun i =>
    if h : IsProbabilityMeasure (μ i) ∧ AEMeasurable X (μ i) then
      ⟨(μ i).map X, (Measure.isProbabilityMeasure_map_iff h.2).2 h.1⟩
    else ⟨ν.map X, this⟩
  let Q : ProbabilityMeasure E := ⟨ν.map X, this⟩
  have hP : ∀ᶠ i in l, (P i : Measure E) = (μ i).map X := by
    filter_upwards [hμ, hXμ] with i h1 h2
    have h : IsProbabilityMeasure (μ i) ∧ AEMeasurable X (μ i) := ⟨h1, h2⟩
    have e : P i = ⟨(μ i).map X, (Measure.isProbabilityMeasure_map_iff h2).2 h1⟩ := dite_eq_left h
    exact congrArg Subtype.val e
  have hmain : Tendsto P l (𝓝 Q) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun G hb hlip => ?_
    obtain ⟨C, hC⟩ := hb
    obtain ⟨L, hL⟩ := hlip
    have hGm : Measurable G := hL.continuous.measurable
    have hmap : ∀ m : Measure α, AEMeasurable X m → ∫ x, G x ∂m.map X = ∫ a, G (X a) ∂m := fun m hm =>
      integral_map hm hGm.aestronglyMeasurable
    have key : Tendsto (fun i => ∫ a, G (X a) ∂μ i) l (𝓝 (∫ a, G (X a) ∂ν)) := by
      refine Metric.tendsto_nhds.2 fun r hr => ?_
      have hC0 : 0 ≤ C := dist_nonneg.trans (hC x₀ x₀)
      set δ := r / (8 * (L + 1)) with hδ
      set ε := r / (8 * (C + 1)) with hε
      have hδ0 : 0 < δ := by positivity
      have hε0 : 0 < ε := by positivity
      have hsmall : L * δ + C * ε ≤ r / 4 := by
        have h1 : (L : ℝ) * δ ≤ r / 8 := by
          rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [L.2]
        have h2 : C * ε ≤ r / 8 := by
          rw [hε, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      obtain ⟨n, hn1, hn2⟩ := (htail δ hδ0 ε hε0).exists
      let H : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨G, hL.continuous⟩ C hC
      have hn := Metric.tendsto_nhds.1 (hfin n H) (r / 4) (by positivity)
      filter_upwards [hn, hn1, hμ, hXμ] with i hi hti hpi hxi
      have := hpi
      have e1 := dist_integral_approx_le hxi (hg n) hC hL hδ0.le hti (x₀ := x₀)
      have e2 := dist_integral_approx_le hXν (hg n) hC hL hδ0.le hn2 (x₀ := x₀)
      rw [dist_comm] at e2
      have hi' : dist (∫ a, G (g n (X a)) ∂μ i) (∫ a, G (g n (X a)) ∂ν) < r / 4 := hi
      have t := dist_triangle4 (∫ a, G (X a) ∂μ i) (∫ a, G (g n (X a)) ∂μ i) (∫ a, G (g n (X a)) ∂ν)
        (∫ a, G (X a) ∂ν)
      linarith
    change Tendsto (fun i => ∫ x, G x ∂(P i : Measure E)) l (𝓝 (∫ x, G x ∂ν.map X))
    rw [hmap ν hXν]
    refine key.congr' ?_
    filter_upwards [hP, hXμ] with i h1 h2
    rw [h1, hmap _ h2]
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hmain F
  have h' : Tendsto (fun i => ∫ x, F x ∂(P i : Measure E)) l (𝓝 (∫ x, F x ∂ν.map X)) := h
  rw [integral_map hXν F.continuous.aestronglyMeasurable] at h'
  refine h'.congr' ?_
  filter_upwards [hP, hXμ] with i h1 h2
  rw [h1, integral_map h2 F.continuous.aestronglyMeasurable]

end MoT.Num.N11_7
