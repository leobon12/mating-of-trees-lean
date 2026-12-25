import MoT.Num.N23_Root

/-! # Proposition 23.6

Text: "There is a continuous pair `H` which determines `ξ` modulo rotation about zero. For each deterministic `t` almost
surely, in arbitrary increasing ray parametrizations starting at zero,
`H_i(t) = lim [Cont_d(ℓ^i_{ξ(t)}((e,∞)) \ ℓ^i_0) - Cont_d(ℓ^i_0((e,∞)) \ ℓ^i_{ξ(t)})]` ... It makes no assertion of equality
with raw content on arbitrary Borel subsets." The only raw contents which are claimed are those of the truncated differences
and of compact intervals of traversal times away from the seed. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint

namespace MoT.N23

/-- **Proposition 23.6.** There is a pair of Minkowski lengths, and it determines the curve up to rotation. -/
theorem n23_6 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H ∧
      ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (H c)) :=
  n23_6_root γ hγ

end MoT.N23
