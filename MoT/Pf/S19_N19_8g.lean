import MoT.Pf.S19_N1c
import MoT.JNHB
import MoT.Pf.S19_N19_8d

/-!
# 19.N19.8, the clauses (N) and (E), from the earlier rows
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_8

open MoT MoT.Sfc MoT.Pf.S19_N1
open MoT.S19 (rootWalls halfWalls IsHalfCut)
variable {Ω : Type} [MeasurableSpace Ω]

/-- 19.N19.1, `PieceCharts`, gives `PiecesOfBlocks`. -/
lemma pieces_of_charts {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hA : PieceCharts γ P h ξ) : PiecesOfBlocks γ P h ξ := by
  filter_upwards [hA] with x hx
  intro η e V hV
  have hw : halfWalls e (rootWalls γ (h x) η).2 = fun s => walk (γ ^ 2) η 0 (e.select s.opp s) := by
    funext s; cases e <;> cases s <;> rfl
  have := (hx e V).1 hV
  rwa [hw] at this

/-- 19.N19.1: each half has a list of its pieces. -/
def HalfCuts (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, ∀ e : Side, ∃ d, IsHalfCut γ (rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))) e d

/-- 19.N19.3 gives that the curve stays in the closed block between two visits. -/
lemma block_stays (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, BlockStays (quantumCurve γ (h x) (ξ x)) := by
  filter_upwards [MoT.JNH.n19_3_blocks γ hγ P h ξ hC 0] with x hx
  intro e U hU s₁ s₂ s h1 h1U h2 h2U hs
  have h3 := ((hx e).1 U hU).2.1 s₁ ⟨h1, by rwa [zero_add]⟩ s₂ ⟨h2, by rwa [zero_add]⟩ s hs
  rwa [zero_add] at h3

end MoT.Pf.S19_N19_8
