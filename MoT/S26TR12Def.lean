import MoT.S26TR11LC
import MoT.Sk26b

/-!
# 26.Tr12: the words of the proof
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped NNReal Classical

namespace MoT.S26TR12

open MoT.Sk24t MoT.For MoT.Pf.S24_N10 MoT.S26TR11 MoT.Sfc MoT.Lev MoT.Sk26

/-- The integrals of countably many continuous functions of the closed half-plane (with `∞`) against an area. -/
def tests (φ : ℕ → C(Sph, ℝ)) (m : Measure ℂ) (i : ℕ) : ℝ := ∫ z, φ i (pt z) ∂m

/-- The area in its median chart (24.N10). -/
def centred (m : Measure ℂ) : Measure ℂ := m.map (Pf.S24_N10.medianChart m)

/-- The disk field with perimeter larger than one. -/
abbrev bigDisk (γ : ℝ) : Measure HField := cond (diskField γ 2) {h | 1 < perimeter γ h}

/-- The observations of areas with a median chart. -/
def areaObs (φ : ℕ → C(Sph, ℝ)) : Set Obs := {o | ∃ m, IsHalfArea m ∧ o.1 = tests φ m}

/-- The tests of the centred area, and the length. -/
def toCentred (φ : ℕ → C(Sph, ℝ)) (o : Obs) : (ℕ → ℝ) × ℝ := (if h : o ∈ areaObs φ then tests φ (centred h.choose) else 0, Lim.sideOf o)

/-- Size and mark of the selected gap. -/
def szMark {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (ℓ : ℝ≥0 → Ω → ℝ≥0) (j : Side) (q : Ω × ℝ≥0) : ℝ × MoT.S02C9.Mk :=
  (jumpSize (path ℓ q.1) (path (futZ γ h ξ) q.1) j q.2, gapMark (path ℓ q.1) (path (futZ γ h ξ) q.1) q.2)

end MoT.S26TR12
