import MoT.SfcInverse

/-!
# Border pieces of Sections 17 and 19: re-rooting, typical times, the half read by the curve, the pair

Not repeated here because they are proved: 17.N17.1 (`Pf.S17_N1`), 17.N17.2 (`Pf.S17_N17_2`), 17.N17.3 (`Pf.S17_N17_3`), 19.N19.2
(`Pf.S19_N19_2`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.SkB

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## 17.N17.6, 17.N17.7: re-rooting -/

/-- **17.N17.7, the scaling behind "typical times".** Adding the number `b x`, independent of field and curve, to the field multiplies the
quantum clock by `e^{γ b}`, and gives a similarity of the pair of a new coupling, independent of `b`. With a random `b` which has a density,
the fixed time `t ≠ 0` becomes the time `e^{γ b} t`, whose law has a density: a property which does not see similarities and constants, and
holds at almost every time, holds at each fixed `t ≠ 0`; see `SkB.at_fixed_time`. Text: 24-ray 550–600. -/
theorem n17_7 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (b : Ω → ℝ) (hb : AEMeasurable b P) (hi : IndepFun b (fun x => (h x, ξ x)) P) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (s : Ω → ℝ), Coupled γ P h' ξ' ∧ AEMeasurable s P ∧ (∀ x, 0 < s x) ∧
      IndepFun b (fun x => (h' x, ξ' x)) P ∧
      ∀ᵐ x ∂P, quantumCurve γ (shift (h x) (b x)) (ξ x) =
          retime (quantumCurve γ (h x) (ξ x)) (fun t => Real.exp (-(γ * b x)) * t) ∧
        (shift (h x) (b x), quantumCurve γ (shift (h x) (b x)) (ξ x)) =
          similar γ (s x : ℂ) (h' x, quantumCurve γ (h' x) (ξ' x)) := by
  sorry

end MoT.SkB
