import MoT.Num.N23_RayDef
import MoT.Anc3Def

/-! # The length of a piece of a curve, read from the field near the piece

The common length of a curve is a property of a field on the plane and of all shore charts of the curve. The length of a
piece `C (T)` is a function of the field on a neighbourhood `U` of the piece: every part of a shore chart which maps the
half-plane into `U` reads it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23

/-- `ν` is the length of `C` on the times `T`, for the field `k` on `U`: it lives on `T`, on the times seen from each side,
and every part `φ` of a shore chart which maps the half-plane into `U` and whose edge reads times of `T` reads `ν` there. -/
def IsPieceLen (γ : ℝ) {U : Window} (k : Fld U) (C : Curve) (T : Set ℝ) (ν : Measure ℝ) : Prop :=
  ν Tᶜ = 0 ∧ (∀ i : Side, ν (T \ seen C i) = 0) ∧
  ∀ (i : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart C i F J u →
    ∀ (φ : ℂ → ℂ) (I : Set ℝ) (g : ℝ → ℝ), EdgeChart φ hWin hWin I J g →
      MapsTo (localCoord F ∘ φ) (points hWin) (points U) → MapsTo (u ∘ g) I T →
      ν.restrict ((u ∘ g) '' I) = ((qLenOn γ I (chg γ hWin (localCoord F ∘ φ) k)).restrict I).map (u ∘ g)

end MoT.N23
