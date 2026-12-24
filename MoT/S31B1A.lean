import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Piece 31.B1, part A: a limit lemma

`X_n → X` almost surely in a metric space, all with the same law. Then for every Borel function `g` into a countably separated space: almost
surely, if `g (X_n)` is finally constant, `g X` is this constant. (`g` need not be continuous anywhere.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MoT.S31B1

variable {Ω E Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] {W : Measure E} {X : Ω → E} {Xn : ℕ → Ω → E}

/-- The events `{X ∈ A, X_n ∉ A}` have probability tending to zero, for every Borel set `A`. -/
theorem leave_small [IsProbabilityMeasure W] (hX : Measurable X) (hXn : ∀ n, Measurable (Xn n)) (ln : ∀ n, P.map (Xn n) = W)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω))) {A : Set E} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, P {ω | X ω ∈ A ∧ Xn n ω ∉ A} ≤ ε := by
  have h3 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨U, hAU, hU, -, hUε⟩ := hA.exists_isOpen_sdiff_lt (μ := W) (measure_ne_top _ _) h3
  have hm : ∀ n, MeasurableSet {ω | X ω ∈ U ∧ Xn n ω ∉ U} := fun n => (hX hU.measurableSet).inter ((hXn n) hU.measurableSet.compl)
  -- the points of `U` are not left in the limit
  have h4 : Tendsto (fun n => P {ω | X ω ∈ U ∧ Xn n ω ∉ U}) atTop (𝓝 0) := by
    have h5 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ := P) (A := ∅) (As := fun n => {ω | X ω ∈ U ∧ Xn n ω ∉ U})
      MeasurableSet.empty hm (by
        filter_upwards [hlim] with ω hω
        by_cases h : X ω ∈ U
        · filter_upwards [hω (hU.mem_nhds h)] with n hn
          simp only [mem_empty_iff_false, iff_false, not_and, not_not]
          exact fun _ => hn
        · exact Eventually.of_forall fun n => by simp [h])
    simpa using h5
  filter_upwards [h4.eventually_le_const (pos_iff_ne_zero.2 h3)] with n hn
  have h6 : {ω | X ω ∈ A ∧ Xn n ω ∉ A} ⊆ {ω | X ω ∈ U ∧ Xn n ω ∉ U} ∪ Xn n ⁻¹' (U \ A) := fun ω hω => by
    by_cases h : Xn n ω ∈ U
    · exact .inr ⟨h, hω.2⟩
    · exact .inl ⟨hAU hω.1, h⟩
  calc P _ ≤ P {ω | X ω ∈ U ∧ Xn n ω ∉ U} + P (Xn n ⁻¹' (U \ A)) := (measure_mono h6).trans (measure_union_le _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add hn (by
        rw [← Measure.map_apply (hXn n) (hU.measurableSet.diff hA), ln n]; exact hUε.le)
    _ = ε := ENNReal.add_halves ε

/-- **The limit lemma.** -/
theorem finally_const [IsProbabilityMeasure W] [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] (hX : Measurable X)
    (hXn : ∀ n, Measurable (Xn n)) (ln : ∀ n, P.map (Xn n) = W) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω)))
    {g : E → Y} (hg : Measurable g) : ∀ᵐ ω ∂P, ∀ κ, (∀ᶠ n in atTop, g (Xn n ω) = κ) → g (X ω) = κ := by
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating Y (p := MeasurableSet) MeasurableSet.empty univ
  have key : ∀ A : Set Y, MeasurableSet A → ∀ N : ℕ, ∀ᵐ ω ∂P, ¬ ∀ n ≥ N, X ω ∈ g ⁻¹' A ∧ Xn n ω ∉ g ⁻¹' A := fun A hA N => by
    rw [ae_iff]; simp only [not_not]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
    obtain ⟨n, hn, hN⟩ := ((leave_small hX hXn ln hlim (hg hA) hε).and (eventually_ge_atTop N)).exists
    rw [zero_add]
    exact (measure_mono (t := {ω | X ω ∈ g ⁻¹' A ∧ Xn n ω ∉ g ⁻¹' A}) fun ω (hω : ∀ n ≥ N, X ω ∈ g ⁻¹' A ∧ Xn n ω ∉ g ⁻¹' A) => hω n hN).trans hn
  have h1 : ∀ᵐ ω ∂P, ∀ j N : ℕ, (¬ ∀ n ≥ N, X ω ∈ g ⁻¹' S j ∧ Xn n ω ∉ g ⁻¹' S j) ∧ ¬ ∀ n ≥ N, X ω ∈ g ⁻¹' (S j)ᶜ ∧ Xn n ω ∉ g ⁻¹' (S j)ᶜ :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun N => (key _ (hS j) N).and (key _ (hS j).compl N)
  filter_upwards [h1] with ω hω κ hκ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hκ
  refine hsep _ (mem_univ _) _ (mem_univ _) fun j => ?_
  by_cases h : g (X ω) ∈ S j
  · refine iff_of_true h ?_
    by_contra hc
    exact (hω j N).1 fun n hn => ⟨h, by rw [mem_preimage, hN n hn]; exact hc⟩
  · refine iff_of_false h fun hc => ?_
    exact (hω j N).2 fun n hn => ⟨h, by rw [mem_preimage, hN n hn]; exact fun h' => h' hc⟩

end MoT.S31B1
