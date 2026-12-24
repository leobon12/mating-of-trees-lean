import MoT.S22G8P
import MoT.S04L4F

/-!
# 22.G8, part I: events on the sample space give Borel events of fields

The statement of 22.G8 is about all charts at once, an uncountable family; the good fields are found on the space of the radial path and the
lateral field. The image of a Borel set is analytic, so it contains a Borel set of the same measure (Lusin).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S22G8
open S03F3 S04L4

/-- A Borel set inside the image of `S`, of measure at least that of `S`. -/
theorem borel_inner {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → X} (hf : Measurable f) {S : Set Ω} (hS : MeasurableSet S) : ∃ E, MeasurableSet E ∧ E ⊆ f '' S ∧ μ S ≤ μ.map f E := by
  let := upgradeStandardBorel X
  have h1 : NullMeasurableSet (f '' S) (μ.map f) := InteractingSLE.analyticSet_nullMeasurableSet (hS.analyticSet_image hf) _
  obtain ⟨E, hE, hEm, hae⟩ := h1.exists_measurable_subset_ae_eq
  refine ⟨E, hEm, hE, ?_⟩
  rw [measure_congr hae]
  exact (measure_mono (subset_preimage_image f S)).trans (Measure.le_map_apply hf.aemeasurable _)

/-- An almost sure property of `f x`, measurable or not, holds almost surely for the law of `f`. -/
theorem ae_map_of_ae {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → X} (hf : Measurable f) {p : X → Prop} (h : ∀ᵐ x ∂μ, p (f x)) : ∀ᵐ y ∂μ.map f, p y := by
  obtain ⟨S, hS, hSm, hS1⟩ := ae_iff_exists_measurableSet_conull h
  obtain ⟨E, hEm, hE, hle⟩ := borel_inner (μ := μ) hf hSm
  have h1 : μ.map f E = 1 := le_antisymm prob_le_one ((prob_compl_eq_zero_iff hSm).1 (ae_iff.1 hS1) ▸ hle)
  have h2 : ∀ᵐ y ∂μ.map f, y ∈ E := (prob_compl_eq_zero_iff hEm).2 h1
  refine h2.mono fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := hE hy
  exact hS x hx

instance stdH : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin

/-- The law of the thick wedge from the radial path and the lateral field. -/
theorem thick_eq (γ W : ℝ) : thickField γ W = ((radF 2 (wedgeDrift γ W)).prod (gaussField hWin latH)).map (fieldOf γ) :=
  (firstHit_law γ Anc.Lat.strip (wedgeDrift γ W)).2

/-- Bounds of the modes on all bounded bands. -/
def Bounded (a : ℕ → C(ℝ, ℝ)) : Prop := ∀ R : ℕ, ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ (Summable fun n => A n / ((n : ℝ) + 1)) ∧
  ∀ n, ∀ x ∈ Icc (-(R : ℝ)) R, |a n x| ≤ A n

theorem notOver {b T R : ℝ} {X : C(ℝ, ℝ)} (h : X ∉ ovr b T R) {x : ℝ} (hx : x ∈ Icc (T - R) (T + R)) : |X x| ≤ b :=
  not_lt.1 fun h' => h ⟨x, hx, h'⟩

theorem ae_bounded : ∀ᵐ a ∂Measure.infinitePi (fun n : ℕ => modeLaw 2 (n + 1)), Bounded a := by
  refine ae_all_iff.2 fun R => ?_
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨A, hA0, hs, h⟩ := modes_tight R (ε := ε) (NNReal.coe_pos.2 hε)
  rw [zero_add]
  refine ((measure_mono fun a ha => ?_).trans (h 0)).trans (le_of_eq ENNReal.ofReal_coe_nnreal)
  by_contra hn
  refine ha ⟨A, hA0, hs, fun n x hx => notOver (T := 0) (fun h' => hn (mem_iUnion.2 ⟨n, h'⟩)) ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- `μ S ≥ 1 - ε` from the bound of the complement. -/
theorem prob_ge {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) {ε : ℝ} (hε : 0 ≤ ε)
    (h : μ Sᶜ ≤ ENNReal.ofReal ε) : ENNReal.ofReal (1 - ε) ≤ μ S := by
  rw [ENNReal.ofReal_sub _ hε, ENNReal.ofReal_one, ← compl_compl S, prob_compl_eq_one_sub hS.compl]
  exact tsub_le_tsub_left h _

end MoT.S22G8
