import MoT.Pf.S19_N19_2k

/-!
# Node 19.N19.2: the fillings

Text: Section 19, proof of Proposition 19.1, the decoration details. Given both walls, the contour in the components of the two
halves, outward and in charts of the components, are independent, each of law `chordFill γ`, and independent of `h`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc

namespace MoT.Pf.S19_N19_2

/-- **The fillings.** There are measurable lists `r` of the two halves at time `0` such that the joint law of the field, the two
walls and the two chains of decorated beads is the one obtained by forgetting the fillings and giving the beads new independent
fillings of law `fillLaw γ`. So, jointly over all components of both halves, the fillings in the charts are independent, of law
`chordFill γ`, and independent of the field, of the walls and of the fields in the charts.

The labels of `r` are read from the curve, so their values may depend on the fillings; only their order enters `beads`. -/
def Fillings (γ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (ξ x) 0 e (r e x)) ∧
      P.map (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) =
        ((P.map fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x))).prod
            (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
          fun q => (q.1.1, fun e => beads γ (attach (q.1.2 e, fun n => q.2 (e, n))))

theorem fillings (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : Fillings γ :=
  fun P h ξ C => fillings_body γ hγ P h ξ C

end MoT.Pf.S19_N19_2
