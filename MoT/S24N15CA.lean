import Mathlib

/-!
# 24.N15c, part A: convergence in probability to a sequence with a fixed law

`slutsky`: `X n` has the fixed law `μ`, and `(X n, Y n)` tends to the diagonal in probability; then `Y n` tends to `μ` in law. The space is only a uniform
space with a tight `μ`. `diag`: the entourages for which this holds are a filter, so it is enough to look at the coordinates.
`est`: two finite measures which are close on a set `B` and small off it. `exists_level`: a finite random variable is bounded with high probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction Uniformity

namespace MoT.S24N15C

variable {Ω : Type} [MeasurableSpace Ω]

/-- The sets of pairs in which `(X n, Y n)` lies with probability tending to one. -/
def diag {E : Type} (Q : Measure Ω) (X Y : ℕ → Ω → E) : Filter (E × E) where
  sets := {U | Tendsto (fun n => Q {ω | (X n ω, Y n ω) ∉ U}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := fun {U V} hU h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le)
    fun n => measure_mono fun ω hω hx => hω (h hx)
  inter_sets := fun {U V} hU hV => by
    have h := Tendsto.add hU hV
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
    exact hω ⟨hc.1, hc.2⟩

theorem mem_diag {E : Type} {Q : Measure Ω} {X Y : ℕ → Ω → E} {U : Set (E × E)} :
    U ∈ diag Q X Y ↔ Tendsto (fun n => Q {ω | (X n ω, Y n ω) ∉ U}) atTop (𝓝 0) := Iff.rfl

theorem diag_real {Q : Measure Ω} {X Y : ℕ → Ω → ℝ} (h : ∀ ε > 0, Tendsto (fun n => Q {ω | ε ≤ |Y n ω - X n ω|}) atTop (𝓝 0)) :
    diag Q X Y ≤ 𝓤 ℝ := by
  intro U hU
  obtain ⟨ε, hε, hs⟩ := Metric.mem_uniformity_dist.1 hU
  refine mem_diag.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le) fun n =>
    measure_mono fun ω hω => ?_)
  by_contra hc
  refine hω (hs ?_)
  rw [Real.dist_eq, abs_sub_comm]
  exact not_le.1 hc

theorem slutsky {E : Type} [UniformSpace E] [MeasurableSpace E] [BorelSpace E] {Q : Measure Ω} [IsProbabilityMeasure Q] {μ : Measure E}
    (ht : IsTightMeasureSet {μ}) {X Y : ℕ → Ω → E}
    (hX : ∀ᶠ n in atTop, AEMeasurable (X n) Q ∧ Q.map (X n) = μ) (hY : ∀ᶠ n in atTop, AEMeasurable (Y n) Q) (h : diag Q X Y ≤ 𝓤 E) (Φ : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, Φ (Y n ω) ∂Q) atTop (𝓝 (∫ x, Φ x ∂μ)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  set c : ℝ := 2 * ‖Φ‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  have he : 0 < ε / (8 * c) := by positivity
  obtain ⟨K, hK, hKμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht (ENNReal.ofReal (ε / (8 * c))) (ENNReal.ofReal_pos.2 he)
  have hU : {x : E × E | x.1 ∈ K → (Φ x.1, Φ x.2) ∈ {p : ℝ × ℝ | dist p.1 p.2 < ε / 4}} ∈ 𝓤 E :=
    hK.uniformContinuousAt_of_continuousAt Φ (fun x _ => Φ.continuous.continuousAt) (Metric.dist_mem_uniformity (by positivity))
  have h1 := (ENNReal.tendsto_nhds_zero.1 (mem_diag.1 (h hU))) (ENNReal.ofReal (ε / (8 * c))) (ENNReal.ofReal_pos.2 he)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (hX.and hY))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := hN n hn.le
  have iX : Integrable (fun ω => Φ (X n ω)) Q := (integrable_const ‖Φ‖).mono' (Φ.continuous.measurable.comp_aemeasurable a2).aestronglyMeasurable
    (Eventually.of_forall fun ω => Φ.norm_coe_le_norm _)
  have iY : Integrable (fun ω => Φ (Y n ω)) Q := (integrable_const ‖Φ‖).mono' (Φ.continuous.measurable.comp_aemeasurable a4).aestronglyMeasurable
    (Eventually.of_forall fun ω => Φ.norm_coe_le_norm _)
  have e1 : ∫ x, Φ x ∂μ = ∫ ω, Φ (X n ω) ∂Q := by
    rw [← a3, integral_map a2 Φ.continuous.aestronglyMeasurable]
  set B : Set Ω := toMeasurable Q ({ω | X n ω ∈ Kᶜ} ∪ {ω | (X n ω, Y n ω) ∉ {x : E × E | x.1 ∈ K → (Φ x.1, Φ x.2) ∈ {p : ℝ × ℝ | dist p.1 p.2 < ε / 4}}}) with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBQ : Q.real B ≤ ε / (4 * c) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [hB, measure_toMeasurable]
    refine (measure_union_le _ _).trans ?_
    rw [show ε / (4 * c) = ε / (8 * c) + ε / (8 * c) by field_simp; ring, ENNReal.ofReal_add he.le he.le]
    refine add_le_add ?_ a1
    refine le_trans ?_ (hKμ μ rfl)
    rw [← a3]
    exact Measure.le_map_apply a2 _
  have hb : ∀ ω, ‖Φ (Y n ω) - Φ (X n ω)‖ ≤ ε / 4 + B.indicator (fun _ => 2 * ‖Φ‖) ω := fun ω => by
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]
      have := norm_sub_le (Φ (Y n ω)) (Φ (X n ω))
      have h3 := Φ.norm_coe_le_norm (Y n ω)
      have h4 := Φ.norm_coe_le_norm (X n ω)
      linarith
    · rw [indicator_of_notMem hω, add_zero]
      have hn : ω ∉ {ω | X n ω ∈ Kᶜ} ∪ {ω | (X n ω, Y n ω) ∉ {x : E × E | x.1 ∈ K → (Φ x.1, Φ x.2) ∈ {p : ℝ × ℝ | dist p.1 p.2 < ε / 4}}} :=
        fun h => hω (subset_toMeasurable _ _ h)
      simp only [mem_union, mem_ofPred_eq, not_or, not_not, mem_compl_iff] at hn
      have h3 : dist (Φ (X n ω)) (Φ (Y n ω)) < ε / 4 := hn.2 hn.1
      rw [dist_comm, dist_eq_norm] at h3
      exact h3.le
  rw [e1, dist_eq_norm, ← integral_sub iY iX]
  have h5 : ‖∫ ω, (Φ (Y n ω) - Φ (X n ω)) ∂Q‖ ≤ ∫ ω, (ε / 4 + B.indicator (fun _ => 2 * ‖Φ‖) ω) ∂Q :=
    norm_integral_le_of_norm_le ((integrable_const _).add ((integrable_const _).indicator hBm)) (Eventually.of_forall hb)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hBm), integral_const, integral_indicator hBm, setIntegral_const] at h5
  simp only [probReal_univ, smul_eq_mul] at h5
  have h6 : Q.real B * (2 * ‖Φ‖) ≤ ε / 4 := by
    calc Q.real B * (2 * ‖Φ‖) ≤ ε / (4 * c) * c := mul_le_mul hBQ (by linarith) (by positivity) (by positivity)
      _ = ε / 4 := by field_simp
  linarith

/-- Two finite measures which are close on `B`. -/
theorem est {E : Type} [MeasurableSpace E] {P A : Measure E} [IsFiniteMeasure P] [IsFiniteMeasure A] {B : Set E} (hB : MeasurableSet B) {h : E → ℝ}
    (hm : AEMeasurable h (A.restrict B)) (h0 : ∀ x, 0 ≤ h x) (hP : P.restrict B = (A.restrict B).withDensity fun x => ENNReal.ofReal (h x)) {η c : ℝ}
    (hη : 0 ≤ η) (hh : ∀ᵐ x ∂A.restrict B, |h x - 1| ≤ η) {f f' : E → ℝ} (hf : Measurable f) (hf' : Measurable f') (hc : ∀ x, |f x| ≤ c)
    (hc' : ∀ x, |f' x| ≤ c) (he : ∀ x ∈ B, f' x = f x) :
    |∫ x, f' x ∂P - ∫ x, f x ∂A| ≤ c * (η * A.real univ + P.real Bᶜ + A.real Bᶜ) := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨x₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty]
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc x₀)
  have i1 : Integrable f A := (integrable_const c).mono' hf.aestronglyMeasurable (Eventually.of_forall hc)
  have i2 : Integrable f' P := (integrable_const c).mono' hf'.aestronglyMeasurable (Eventually.of_forall hc')
  have e1 : ∫ x in B, f' x ∂P = ∫ x in B, h x * f x ∂A := by
    rw [setIntegral_congr_fun hB he, hP, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  have i3 : Integrable (fun x => (h x - 1) * f x) (A.restrict B) := by
    refine (integrable_const (η * c)).mono' ((hm.sub_const 1).mul hf.aemeasurable).aestronglyMeasurable (hh.mono fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul hx (hc x) (norm_nonneg _) hη
  have e2 : ∫ x in B, h x * f x ∂A = ∫ x in B, (h x - 1) * f x ∂A + ∫ x in B, f x ∂A := by
    rw [← integral_add i3 i1.integrableOn]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have b1 : |∫ x in B, (h x - 1) * f x ∂A| ≤ η * c * A.real univ := by
    have : ‖∫ x in B, (h x - 1) * f x ∂A‖ ≤ η * c * (A.restrict B).real univ := norm_integral_le_of_norm_le_const (hh.mono fun x hx => by
      rw [norm_mul]; exact mul_le_mul hx (hc x) (norm_nonneg _) hη)
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ _)
  have b2 : ∀ (g : E → ℝ) (M : Measure E) [IsFiniteMeasure M], (∀ x, |g x| ≤ c) → |∫ x in Bᶜ, g x ∂M| ≤ c * M.real Bᶜ := fun g M _ hg => by
    have : ‖∫ x in Bᶜ, g x ∂M‖ ≤ c * (M.restrict Bᶜ).real univ := norm_integral_le_of_norm_le_const (Eventually.of_forall hg)
    rwa [measureReal_restrict_apply_univ] at this
  rw [← integral_add_compl hB i2, ← integral_add_compl hB i1, e1, e2]
  have b3 := b2 f' P hc'
  have b4 := b2 f A hc
  have : ∀ a b x y : ℝ, |a + b + x - (b + y)| ≤ |a| + |x| + |y| := fun a b x y => by
    have := abs_add_le (a + x) (-y)
    have h2 := abs_add_le a x
    rw [abs_neg] at this
    calc _ = |a + x + -y| := by congr 1; ring
      _ ≤ _ := by linarith
  refine (this _ _ _ _).trans ?_
  linarith

/-- Sets which almost surely are left at last have small probability. -/
theorem null_lim {P : Measure Ω} [IsFiniteMeasure P] {S : ℕ → Set Ω} (hS : ∀ᶠ n in atTop, NullMeasurableSet (S n) P)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ S n) : Tendsto (fun n => P (S n)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hS
  have h1 : ∀ n, ∃ T, MeasurableSet T ∧ P T = P (S (n + N)) ∧ T =ᵐ[P] S (n + N) := fun n => by
    obtain ⟨T, -, a, b⟩ := (hN (n + N) (by omega)).exists_measurable_superset_ae_eq
    exact ⟨T, a, measure_congr b, b⟩
  choose T a b c using h1
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  simp only [← b]
  have : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ T n ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [h, ae_all_iff.2 fun n => (c n).mem_iff] with ω h1 h2
    refine ((tendsto_add_atTop_nat N).eventually h1).mono fun n hn => ?_
    rw [h2 n]
    simpa using hn
  simpa using tendsto_measure_of_ae_tendsto_indicator atTop (A := ∅) MeasurableSet.empty a MeasurableSet.univ (measure_ne_top _ _)
    (Eventually.of_forall fun _ => subset_univ _) this

theorem exists_level {P : Measure Ω} [IsFiniteMeasure P] {F : ℕ → Ω → ℝ≥0∞} (hF : ∀ n, AEMeasurable (F n) P) (h : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 0))
    {ε κ : ℝ≥0∞} (hε : 0 < ε) (hκ : 0 < κ) : ∃ N : ℕ, ∀ n ≥ N, P {ω | ε < F n ω} ≤ κ :=
  eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 (null_lim (Eventually.of_forall fun n => nullMeasurableSet_lt aemeasurable_const (hF n))
    (h.mono fun _ hω => ((ENNReal.tendsto_nhds_zero.1 hω) ε hε).mono fun _ hn => not_lt.2 hn))) κ hκ)

/-- A finite random variable is bounded with high probability. -/
theorem exists_bound {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P) (h : ∀ᵐ ω ∂P, F ω < ⊤) {κ : ℝ≥0∞} (hκ : 0 < κ) :
    ∃ a : ℕ, P {ω | (a : ℝ≥0∞) < F ω} ≤ κ := by
  have h1 : Tendsto (fun a : ℕ => P {ω | (a : ℝ≥0∞) < F ω}) atTop (𝓝 0) :=
    null_lim (Eventually.of_forall fun n => nullMeasurableSet_lt aemeasurable_const hF) (h.mono fun ω hω => by
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω.ne
      exact eventually_atTop.2 ⟨n, fun m hm => not_lt.2 (hn.le.trans (by exact_mod_cast hm))⟩)
  exact ((ENNReal.tendsto_nhds_zero.1 h1) κ hκ).exists

theorem ac_unif {Q₀ Q : Measure Ω} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q] (h : Q ≪ Q₀) {κ : ℝ≥0∞} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ S, Q₀ S < δ → Q S ≤ κ := by
  have h1 : ∫⁻ ω, Q.rnDeriv Q₀ ω ∂Q₀ ≠ ⊤ := (Measure.lintegral_rnDeriv_lt_top Q Q₀).ne
  obtain ⟨δ, hδ, h2⟩ := exists_pos_setLIntegral_lt_of_measure_lt h1 hκ.ne'
  refine ⟨δ, hδ, fun S hS => ?_⟩
  rw [← Measure.withDensity_rnDeriv_eq Q Q₀ h, withDensity_apply' _ S]
  exact (h2 S hS).le

theorem subseq {Q : Measure Ω} [IsProbabilityMeasure Q] {u : ℕ → Ω → ℝ} (h : ∀ K : ℝ, Tendsto (fun n => Q {ω | u n ω ≤ K}) atTop (𝓝 0)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂Q, Tendsto (fun k => u (ms k) ω) atTop atTop := by
  have h1 : TendstoInMeasure Q (fun n ω => Real.exp (-u n ω)) atTop fun _ => 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine (h (-Real.log ε)).congr fun n => ?_
    congr 1; ext ω
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← Real.log_le_iff_le_exp hε]
    exact le_neg
  obtain ⟨ms, h2, h3⟩ := h1.exists_seq_tendsto_ae
  refine ⟨ms, h2, h3.mono fun ω hω => ?_⟩
  exact tendsto_neg_atBot_iff.1 (Real.tendsto_exp_comp_nhds_zero.1 hω)

end MoT.S24N15C
