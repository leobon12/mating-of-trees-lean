import MoT.S33J1K

/-!
# Pieces 29.N3c and 33.J1: a disk has one side; the disks of the chord and the records

* `one_side` (piece 29.N3c): almost surely a disk which the chord surrounds has one side.
* `matched` (piece 33.J1): almost surely the disk, the perimeter, the kind and the open length of a bubble do not depend on
  the chart, two bubbles on one side are not closed at the same natural time, and every list of exterior pieces of a side
  is matched with the forest of the side.
-/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint MoT.For MoT.Zip
open scoped Topology ENNReal NNReal

namespace MoT.S33J1

open scoped Real Classical in
/-- **Piece 33.J1: the disks of the chord and the records.** Almost surely, for each side: the rooted disk, the perimeter, the
kind and the open length of a bubble do not depend on its chart; bubbles closed at the same natural time are the same; the
circle bubbles are the disks of the forest and the exterior bubbles are the pieces of the wall, in the order of the line. -/
theorem matched : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Range γ) (H : Setting γ P h c),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e, (∀ U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
          For.RDisk.mk γ (bubbleField γ x.1 b) = For.RDisk.mk γ (bubbleField γ x.1 b') ∧
          perim γ (bubbleField γ x.1 b) = perim γ (bubbleField γ x.1 b') ∧ (b.op = ⊥ ↔ b'.op = ⊥) ∧
          openLen γ e x.1 b = openLen γ e x.1 b') ∧
        (∀ U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U') ∧
        ∀ d, IsExtList γ x e d → MoT.Sk33.Matches γ x e d.out (forestOf γ x e) := chord_match

end MoT.S33J1
