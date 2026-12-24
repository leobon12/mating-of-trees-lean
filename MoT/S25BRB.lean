import MoT.S25BRBB
import MoT.S25BRAB
import MoT.S25BRAA

/-!
# 25.Fl2, bridge: the transfer to the actual half, and the chord read from the half

`S25BRB.n25_Fl2_transfer`, `S25BRB.n25_Fl2_read`: `S25BRB.n25_Fl2_read`. The proofs are `transfer_of`, `read_of`
(`S25BRBB`) with `S25BRA.n25_Fl2_chord`, `S25BRA.n25_Fl2_law`.
-/

set_option autoImplicit false

namespace MoT.S25BRB

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **25.Fl2, transfer.** What holds for almost every auxiliary field holds in all beads of the actual half at the time `a`, in all charts. -/
theorem n25_Fl2_transfer : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Set.Ioo (√2) 2) (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour) (hC : MoT.Sfc.Coupled γ P h ξ) (a : ℝ)
    (Q : IGBlueprint.HField → Prop) (hQ : ∀ᵐ g ∂MoT.Sk25.noise γ, Q g),
    ∀ᵐ x ∂P, let η := MoT.Sfc.quantumCurve γ (h x) (ξ x)
      ∀ D p, IGBlueprint.IsComp (MoT.Sk25.openHalf η a) D → Sfc.IsBlock γ (h x) (MoT.Sfc.outward η a .right) D p →
        ∃ c : ℝ, 0 < c ∧ ∃ g, Q g ∧ MoT.Sk25.readIn p = (IGBlueprint.pairedFill (MoT.Sk25.bigK γ) g).map (IGBlueprint.dilation c) :=
  transfer_of @MoT.S25BRA.n25_Fl2_chord @MoT.S25BRA.n25_Fl2_law

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **25.Fl2, the chord is read from the half**, by one Borel map of ordered chains, in the model and in the actual half at every time. -/
theorem n25_Fl2_read : ∀ {γ : ℝ} (hγ : γ ∈ Set.Ioo (√2) 2),
    ∃ C : Chain (DBead γ 1) → Chain (DBead γ 1), Measurable C ∧ (MoT.Sfc.halfLaw γ).map C = (MoT.For.critWedge γ).map (beads γ) ∧
      (∀ᵐ q ∂MoT.Sk25.modelLaw γ, C (beads γ (MoT.Sk25.modelHalf γ q)) = beads γ (MoT.Sk25.chorded (MoT.Sk25.modelHalf γ q))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour), MoT.Sfc.Coupled γ P h ξ → ∀ a : ℝ,
        ∀ᵐ x ∂P, ∀ r, MoT.Sfc.IsHalf γ (h x) (MoT.Sfc.quantumCurve γ (h x) (ξ x)) a .right r → C (beads γ r) = beads γ (MoT.Sk25.chorded r) :=
  read_of @MoT.S25BRA.n25_Fl2_chord @MoT.S25BRA.n25_Fl2_law

end MoT.S25BRB
