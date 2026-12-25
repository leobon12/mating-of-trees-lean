import MoT.Num.N23_4MixingFinal
import MoT.Num.N23_4Stat
import MoT.Num.N23_4_Rotate

/-! # Proposition 23.4 (e): mixing under dyadic scaling -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open IGBlueprint

namespace MoT.N23.Erg

/-- Mixing under dyadic scaling; what is left is that a rotation keeps the law of the filling. -/
theorem mixing_of_rotation {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hrot : ∀ θ : ℝ, (Sfc.curveLaw γ).map (Sfc.rotate θ) = Sfc.curveLaw γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ, Tendsto (fun n : ℕ => eLpNorm (fun c : Contour =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ⟪v, (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹⟫ ^ 2 - κ * ‖v‖ ^ 2) 1
      (Sfc.curveLaw γ)) atTop (𝓝 0) :=
  mixing_of_invariances hγ hrot (map_scale_curveLaw γ hγ)

/-- **The rooted curve is mixing under dyadic scaling.** -/
theorem mixing {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ, Tendsto (fun n : ℕ => eLpNorm (fun c : Contour =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ⟪v, (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹⟫ ^ 2 - κ * ‖v‖ ^ 2) 1
      (Sfc.curveLaw γ)) atTop (𝓝 0) :=
  mixing_of_rotation hγ (MoT.N23.Turn.n23_4_rotate_law hγ)

end MoT.N23.Erg
