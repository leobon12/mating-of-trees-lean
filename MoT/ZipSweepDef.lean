import MoT.ZipDisk

/-! # Definitions and lemmas for `ZipSweep` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-! ## Section 29 -/

/-- The point `z` of the plane is interior and is visited just once, at the capacity time `t`. -/
def OnceAt (a : Stage) (t : ℝ≥0) : Prop := a.η t ∈ H ∧ ∀ s, a.η s = a.η t → s = t

/-- **Lemma 29.1, circle disks**, for one side of one sample. `v` runs through the jumps of the forest path `X`.
The disk of `v` is a circle disk of this side with the same field and root, it is disconnected at the contour time `τ_v(0)`, and for
length almost every access, at height `h'`, the point is interior and is visited once, at `τ_v(h')`; here `h' = l - z`. -/
def CircleSweep (γ : ℝ) (x : HField × Curve) (e : Side) : Prop :=
  let X := (forestOf γ x e).path
  (∀ v ∈ Lev.jumps X, ∃ U b, IsBubble (capOf x.2) e U b ∧ b.op = ⊥ ∧ closeNat γ x U = Lev.circleTime X v 0 ∧
    For.RDisk.mk γ (bubbleField γ x.1 b) = (forestOf γ x e).disk v ∧ perim γ (bubbleField γ x.1 b) = Lev.jump X v ∧
    ∀ᵐ y ∂For.rootLen γ (bubbleField γ x.1 b), OnceAt (capOf x.2) (b.T y) ∧
      natClock γ x (b.T y) = Lev.circleTime X v (Lev.jump X v - zCoord γ e (bubbleField γ x.1 b) y)) ∧
  ∀ U b, IsBubble (capOf x.2) e U b → b.op = ⊥ → ∃! v, v ∈ Lev.jumps X ∧ closeNat γ x U = Lev.circleTime X v 0

/-- **Lemma 29.1, exterior beads.** `A₋` is the sum of the glued lengths of the beads before, `A = A₋ + a`. The bead is disconnected at
`τ_A`. For almost every access of the glued bank, at the glued length `y' = A₋ + (z - d)`, the visit is unique, interior, at `τ_{y'}`. -/
def ExteriorSweep (γ : ℝ) (x : HField × Curve) (e : Side) : Prop :=
  let X := (forestOf γ x e).path
  ∀ U b, IsBubble (capOf x.2) e U b → b.op ≠ ⊥ → 0 < openLen γ e x.1 b ∧ 0 < gluedLen γ e x.1 b ∧
    ∃ A : ℝ, HasSum (fun q : {V : Set ℂ // (∃ b', IsBubble (capOf x.2) e V b' ∧ b'.op ≠ ⊥) ∧ closeNat γ x V < closeNat γ x U} =>
        gluedLen γ e x.1 q.2.1.choose) A ∧
      closeNat γ x U = Lev.lineTime X (A + gluedLen γ e x.1 b) ∧
      ∀ᵐ y ∂For.rootLen γ (bubbleField γ x.1 b), b.op < (along e y : ℝ) → OnceAt (capOf x.2) (b.T y) ∧
        natClock γ x (b.T y) = Lev.lineTime X (A + (zCoord γ e (bubbleField γ x.1 b) y - openLen γ e x.1 b))

end MoT.Zip
