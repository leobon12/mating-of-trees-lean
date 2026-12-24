import MoT.Anc3Def

/-!
# Lemma 3.3 of the text (`l:recover`, `05-field.tex` lines 457 to 470): the field is read from its area
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Lemma 3.3** (recovery with a freely chosen normalization). One Borel rule `Rec`, which depends on `γ` and the domain only, not on the law
of the field, gives back the field from its area, almost surely in ALL charts of the group at once; so the chart may be chosen from
the field.

(1) Fields on `ℍ`, on the disk or on the strip which are locally a GFF plus a continuous function; all conformal automorphisms of the domain.
These contain the dilations of `ℍ` and the translations of the strip (text), and the Möbius maps of the disk (used in Section 24,
`35-tagfield.tex` lines 204 to 235, with "the last step of that lemma" for disk automorphisms).

(2) Fields on the plane with `n` marked points `p` (`MarkedGFF`: through the marks there is a GFF, and the addition is locally integrable
and continuous off the marks), for all similarities `ψ(z) = a z + b` at once. The input is the area off the marks together with the marks,
in the new chart. `n = 1` is the text; `n = 0` is the plane without a mark; `n = 2` is used in the proof of 17.1 ("extend across both").
The rule is the same for all positions of the marks, so they may also be random (disintegrate).

Repair G4 of report docs/reading/sections-03-06.md: "every similarity chart of a given type", "a single Borel rule" and the marked input are made into this formula. No
finiteness of the area at a mark is claimed or needed. -/
theorem anc_3_3 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ U : Window, U = hWin ∨ U = dWin ∨ U = stripWin →
      ∃ Rec : Measure ℂ → Fld U, Measurable Rec ∧ ∀ μ : Measure (Fld U), LocGFF U μ →
        ∀ᵐ h ∂μ, ∀ ψ : ℂ → ℂ, ConfOnto ψ U U → Rec (qArea γ (chg γ U ψ h)) = chg γ U ψ h) ∧
    ∀ n : ℕ, ∃ Rec : (Fin n → ℂ) × Measure ℂ → PlaneField, Measurable Rec ∧
      ∀ (p : Fin n → ℂ) (μ : Measure PlaneField), MarkedGFF p μ → ∀ᵐ h ∂μ, ∀ a b : ℂ, a ≠ 0 →
        let h' := chg γ ⊤ (fun z => a * z + b) h
        let p' := fun i => (p i - b) / a
        Rec (p', qArea γ (restrictField (offMarks p') h')) = h' := by
  sorry

end MoT.Anc
