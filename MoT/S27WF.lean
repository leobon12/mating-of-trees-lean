import MoT.S27ODK
import MoT.S27WFDef

/-!
# 27.O1b and 27.O2b for the repaired words

`wf_iff`: the well-formed records of `ForSurf` are the records `S27OD.Wf` of the proofs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27WF

open MoT.For MoT.Lev

variable {γ : ℝ} {s : Side}

/-- **27.O1b.** -/
theorem n27_O1b : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) (s : Side),
    ∃ f : MoT.For.Rec γ → Forest γ s, Measurable f ∧ (∀ R R', SameSurf γ R R' → f R = f R') ∧
      ∀ᵐ F ∂forestLaw γ s, WellFormed (Inhabited.default, only s F) ∧ f (Inhabited.default, only s F) = F := by
  intro γ hγ s
  obtain ⟨f, h1, h2, h3⟩ := S27OD.n27_O1b hγ s
  exact ⟨f, h1, fun R R' h => h2 R R' (wf_iff.1 h.1) (wf_iff.1 h.2.1) h.2.2, h3.mono fun F hF => ⟨wf_iff.2 hF.1, hF.2⟩⟩

/-- **27.O2b.** -/
theorem n27_O2b : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 < W),
    (∀ s, ∃ f : MoT.For.Rec γ → Chain (Bead γ) × Forest γ s, Measurable f ∧ (∀ R R', SameSurf γ R R' → f R = f R') ∧
      ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), WellFormed (q.1, only s q.2) ∧ f (q.1, only s q.2) = q) ∧
    ∃ f : MoT.For.Rec γ → Chain (Bead γ) × Forest γ .left × Forest γ .right, Measurable f ∧ (∀ R R', SameSurf γ R R' → f R = f R') ∧
      ∀ᵐ q ∂(wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right)),
        WellFormed (q.1, both fun | .left => q.2.1 | .right => q.2.2) ∧ f (q.1, both fun | .left => q.2.1 | .right => q.2.2) = q := by
  intro γ hγ W hW
  obtain ⟨h, f, h1, h2, h3⟩ := S27OD.n27_O2b hγ hW
  refine ⟨fun s => ?_, f, h1, fun R R' h => h2 R R' (wf_iff.1 h.1) (wf_iff.1 h.2.1) h.2.2, h3.mono fun F hF => ⟨wf_iff.2 hF.1, hF.2⟩⟩
  obtain ⟨f, h1, h2, h3⟩ := h s
  exact ⟨f, h1, fun R R' h => h2 R R' (wf_iff.1 h.1) (wf_iff.1 h.2.1) h.2.2, h3.mono fun F hF => ⟨wf_iff.2 hF.1, hF.2⟩⟩

end MoT.S27WF
