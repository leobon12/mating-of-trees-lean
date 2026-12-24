import MoT.S28C4I
import MoT.S28C4J

/-!
# Piece 28.C4: Theorem 28.1, first half, with the traversals

Text: `paper/parts/42-general.tex`, lines 148 to 166.

Shorter than the plan: the two walls together have the law of a finite fan of weights `(W₁, w, W₂)` (parts A, B), so the finite form of 15.4
(`anc_15_text_fan`) gives independence and matching at once, without a second cut in chosen charts. A side of weight zero is left out of the fan.
Given the walls the crossings are independent critical chords (28.C1); parts C to F read them as Borel functions and put them into the list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1 MoT.Sk28

/-- **28.C4.** 1. Left exterior, middle with its traversals, right exterior are independent. 2. The lists exist, the surfaces do not depend on them.
3. Lengths match along both walls. 4. Outer banks have the ambient length; walls of positive weight meet the real line in length zero. -/
theorem n28_C4 (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    let P := counterWedge γ ρ₁ ρ₂
    HasLawOn P (fun r => (exterior γ .left r, beads γ (mid γ r), exterior γ .right r))
      ((wedge₀ γ (sideW γ ρ₁)).prod (((critOut γ).map (beads γ)).prod (wedge₀ γ (sideW γ ρ₂)))) ∧
    (∀ᵐ r ∂P, (∃ m, IsMiddle γ half midWalls r m) ∧ between γ r = plainBeads γ (forget (mid γ r)) ∧
      ∀ s, (∃ d : CutData, d.Of γ half (extWalls s) r) ∧
        ∀ d : CutData, d.Of γ half (extWalls s) r → exterior γ s r = plainBeads γ d.out) ∧
    (∀ᵐ r ∂P, ∀ (d : Side → CutData) (e : CutData), (∀ s, (d s).Of γ half (extWalls s) r) →
      e.Of γ half midWalls r → ∀ s, Matched γ (d s) s.opp e s) ∧
    ∀ᵐ r ∂P, ∀ i l h c, r i = some (l, h, c) → QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) ∧
      (∀ s, 0 < s.select (sideW γ ρ₁) (sideW γ ρ₂) → qLen γ h (wall (c 0) s).realTrace = 0) ∧
      ∀ (s : Side) (d : CutData), d.Of γ half (extWalls s) r → ∀ m l' g, d.out m = some (l', g) → d.idx m = i →
        ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → bankLen γ g s B = qLen γ h (Anc.outerImage (d.piece m).F s B) := by
  obtain ⟨n, v, f, i, j, Fr⟩ := exists_frame hγ h₁ h₂
  exact ⟨joint hγ h₁ h₂, (ae_chain hγ h₁ h₂ Fr).mono fun _ H => H.lists, ae_matched hγ h₁ h₂, ae_outer hγ h₁ h₂⟩

end MoT.S28C4
