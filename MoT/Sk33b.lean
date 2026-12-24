import MoT.Sk33Def

/-!
# Section 33, the statements of the pieces, part 2: the chord

`(h, c)` is the setting of Section 29. The disks are `Zip.IsBubble`, the times are quantum natural time (`natClock`, `closeNat`, `qnt`), which by
29.N4 is the contour time of the two forests. These two pieces come after 29.N4; 29.N4 itself uses `n33_P3` (join), which is in contour time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk33

open MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- The disks of side `e` of the chord are the circle disks of its forest `F` and the beads of its exterior chain `ch`. -/
structure Matches (γ : ℝ) (x : HField × Curve) (e : Side) (ch : RawChain HField) (F : For.Forest γ e) : Prop where
  circle : ∀ v ∈ Lev.jumps F.path, ∃ U b, IsBubble (capOf x.2) e U b ∧ b.op = ⊥ ∧ closeNat γ x U = Lev.circleTime F.path v 0 ∧
    For.RDisk.mk γ (bubbleField γ x.1 b) = F.disk v ∧ perim γ (bubbleField γ x.1 b) = Lev.jump F.path v
  bead : ∀ i, (ch i).isSome → ∃ U b, IsBubble (capOf x.2) e U b ∧ b.op ≠ ⊥ ∧
    closeNat γ x U = Lev.lineTime F.path (gluedEnd γ e ch i) ∧
    For.RDisk.mk γ (bubbleField γ x.1 b) = For.RDisk.mk γ (fieldAt ch i) ∧ perim γ (bubbleField γ x.1 b) = perim γ (fieldAt ch i) ∧
    openLen γ e x.1 b = bankD γ e (fieldAt ch i)
  all : ∀ U b, IsBubble (capOf x.2) e U b →
    (b.op = ⊥ → ∃ v ∈ Lev.jumps F.path, closeNat γ x U = Lev.circleTime F.path v 0) ∧
    (b.op ≠ ⊥ → ∃ i, (ch i).isSome ∧ closeNat γ x U = Lev.lineTime F.path (gluedEnd γ e ch i))

end MoT.Sk33
