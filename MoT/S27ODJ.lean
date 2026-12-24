import MoT.S27ODI
import MoT.S27OBEDef
import MoT.S27ODJDef

/-!
# Piece 27.O2b, the corrected form, part J: typical records are a Borel set of records

`Mark A Φ`: the background lies in `A`, and every disk hangs off an inner point of the bank of a bead of `Φ R.1`; the disks run over the enumeration of the
jumps of 27.F1. `mark_iff`: on well-formed records this is `Typ`, if `A` consists of good chains and `Φ` chooses the list of their fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OD

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B MoT.S27OC MoT.S33P5A MoT.Pf.S27_F1 MoT.S32L4
open MoT.S27OB (fo Fam)

variable {γ : ℝ} {s t : Side} {α : Type} [MeasurableSpace α]

/-! ## The forests of a record -/

theorem mark_iff {A : Set (Chain (Bead γ))} {Φ : Chain (Bead γ) → RawChain HField} (h : ∀ x ∈ A, plainBeads γ (Φ x) = x ∧ Good γ (Φ x))
    {R : Rec γ} (W : Wf R) : R ∈ Mark A Φ ↔ R.1 ∈ A ∧ Typ R := by
  have hreg : ∀ s, Reg (fo R.2 s) := S27OB.reg_fo fun s G hG => (W.forest s G hG).reg
  have hcut : ∀ s, cut R s = (fo R.2 s).path := fun s => ite_eq_left (hreg s).path.cadlag
  have hfo : ∀ s G, R.2 s = some G → fo R.2 s = G := fun s G hG => by unfold fo; rw [hG]; rfl
  refine and_congr_right fun hx => ?_
  obtain ⟨h1, h2⟩ := h _ hx
  simp only [mem_iInter, mem_ofPred_eq, hcut]
  constructor
  · refine fun H => ⟨Φ R.1, h1, h2, fun s G hG v hv => ?_⟩
    have hc := (W.forest s G hG).reg.path.cadlag
    obtain ⟨p, ⟨h3, rfl⟩, -⟩ := idx_bij hc hv
    have := H s p
    rw [hfo s G hG] at this
    exact this h3
  · rintro ⟨r, a1, a2, a3⟩ s p hp
    have hj := idx_mem (hreg s).path.cadlag hp
    cases hG : R.2 s with
    | none =>
      have e : fo R.2 s = default := by unfold fo; rw [hG]; rfl
      rw [e] at hj
      exact absurd hj (S27OB.no_jumps s _)
    | some G =>
      rw [hfo s G hG] at hj ⊢
      exact (Rooted.same a2 (a1.trans h1.symm) ⟨(W.forest s G hG).reg, (W.forest s G hG).dense, a3 s G hG⟩).root _ hj

end MoT.S27OD
