import MoT.S27OBD
import MoT.S27OBEDef

/-!
# Piece 27.O1b, part E: from the equality of beaded surfaces to the equivalence of the disks (deterministic)

`intrinsic`: if two records on the bare line, with one or two forests each, have the same surface, then a bijection of the disks keeps the rooted disk, the
size and the order `Bf s`. A record without forest has no disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.Sec27

variable {γ : ℝ} {A B : Forests γ} {q : Dsk}

/-- **The disks, their sizes and their order are intrinsic**, for one or two forests on the bare line. -/
theorem intrinsic (HA : ∀ s G, A s = some G → Reg G) (HB : ∀ s G, B s = some G → Reg G)
    (h : SameBeaded γ (glued γ bare A) (glued γ bare B)) : ∃ T, BijOn T (Jm (pa (fo A))) (Jm (pa (fo B))) ∧
      (∀ q ∈ Jm (pa (fo A)), (fo A q.1).disk q.2 = (fo B (T q).1).disk (T q).2 ∧ siz (pa (fo A)) q = siz (pa (fo B)) (T q)) ∧
      ∀ s, ∀ q ∈ Jm (pa (fo A)), ∀ q' ∈ Jm (pa (fo A)), Bf s (pa (fo A)) q q' ↔ Bf s (pa (fo B)) (T q) (T q') := by
  by_cases hh : (∃ s, (A s).isSome) ∧ ∃ s, (B s).isSome
  · obtain ⟨Φ, T, I⟩ := iso_of HA HB hh.1 hh.2 h
    exact ⟨T, I.bij, fun q hq => ⟨I.eq_disk (reg_fo HA) (reg_fo HB) hq, I.eq_siz (reg_fo HA) (reg_fo HB) hq⟩,
      fun s q hq q' hq' => I.bf (reg_fo HA) (reg_fo HB) s hq hq'⟩
  obtain ⟨-, e, -, -⟩ := h
  let E : Jm (pa (fo A)) ≃ Jm (pa (fo B)) := (ixE A).trans (e.trans (ixE B).symm)
  have h0 : Jm (pa (fo A)) = ∅ ∧ Jm (pa (fo B)) = ∅ := by
    rcases not_and_or.1 hh with h | h
    · have h1 := Jm_none h
      refine ⟨h1, eq_empty_of_forall_notMem fun q hq => ?_⟩
      exact notMem_empty _ (h1.subset (E.symm ⟨q, hq⟩).2)
    · have h1 := Jm_none h
      refine ⟨eq_empty_of_forall_notMem fun q hq => ?_, h1⟩
      exact notMem_empty _ (h1.subset (E ⟨q, hq⟩).2)
  rw [h0.1, h0.2]
  exact ⟨id, bijOn_empty _, fun q hq => absurd hq (notMem_empty _), fun s q hq => absurd hq (notMem_empty _)⟩

end MoT.S27OB
