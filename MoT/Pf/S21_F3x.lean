import MoT.Pf.S21_F1
import MoT.Pf.S21_F2
import MoT.Pf.S21_F3
import MoT.JNHC

/-!
# 21.F3: the graph of cells at a point, joined

The three statements of node F3 from `MoT.Pf.S21_F1.n21_F1` and
`MoT.Pf.S21_F2.n21_F2` through `MoT.Pf.S21_F3`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- **21.F3.** Almost surely, for every finite partition of time by typical times. -/
theorem n21_F3 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
      (∀ j, t j ∈ markTimes (η x) z ∪ range T ∪ range s) →
      ∀ p : ℂ, (∀ j, p ≠ (η x).η (t j)) → ∀ G : Set (Fin (m + 1)),
        (∃ a ∈ G, p ∈ cell (η x) t a) → (∃ b ∉ G, p ∈ cell (η x) t b) →
        ∃ a ∈ G, ∃ b ∉ G, ∃ u ∈ cellTimes t a, ∃ v ∈ cellTimes t b,
          (∃ i : Side, (u, v) ∈ treeRel (fun r => coord i (lengthPair γ (h x) (η x) r))) ∧
          (η x).η u = p ∧ (η x).η v = p := by
  obtain ⟨σ, r, hσ, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  have h20 := MoT.JNH.thm20_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) (TopologicalSpace.denseRange_denseSeq ℂ)
  exact MoT.Pf.S21_F3.n21_F3_of γ P h ξ z T n (MoT.Pf.S21_F1.n21_F1 γ hγ P h ξ hC z T n)
    (MoT.Pf.S21_F2.n21_F2 γ hγ P h ξ hC z T n) ((MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC).mono fun _ hx => hx.2.1)
    ⟨σ, r, hσ, (H P h ξ hC).1⟩ (h20.mono fun _ hx i => (hx.1 i).glue) (h20.mono fun _ hx => hx.2)

end MoT.Sfc
