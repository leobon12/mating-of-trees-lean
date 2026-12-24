import MoT.Sec18N8
import MoT.Pf.S18_N8

/-!
# 21.F2: the input on local arcs

`walk_local_arc` is the statement `MoT.Sfc.n18_8` (18.N18.8), under the name used by `MoT.Pf.S21_F2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT

/-- **18.N18.8**: each walk is injective near each interior parameter. -/
theorem walk_local_arc {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ t ∈ markTimes (η x) z ∪ range T ∪ range s, ∀ i,
      ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn (walk (γ ^ 2) (η x) t i).run (Icc (a - d) (a + d)) :=
  MoT.Pf.S18_N8.n18_8 γ hγ P h ξ hC z T n

end MoT
