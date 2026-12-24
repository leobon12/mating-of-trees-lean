import MoT.S27OBF
import MoT.S05M5C
import MoT.S33P3AB

/-! # Definitions and lemmas for `S27OB` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.S33P3A

variable {γ : ℝ} {s : Side}

theorem fit_default (R : RDisk γ → ℝ≥0∞) (e : Side) : Fit R (default : Forest γ e) := ⟨isGoodPath_neg.cadlag, fun v hv => absurd hv (no_jumps e v)⟩

theorem measurable_fo (e : Side) : Measurable fun A : Forests γ => fo A e := by
  have h : (fun A : Forests γ => fo A e) = fun A => (A e).elim (default : Forest γ e) id := funext fun A => by
    unfold fo; cases A e <;> rfl
  rw [h]
  exact (S04J0.measurable_elim (default : Forest γ e) measurable_id).comp (measurable_pi_apply e)

/-- The records without beads. -/
theorem measurableSet_bare : MeasurableSet {c : Chain (Bead γ) | c = default} := by
  have h1 : MeasurableSet {r : RawChain (Bead γ) | ∀ n, ¬ (r n).isSome} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => (S05M5.measurableSet_occ n).compl
  refine measurableSet_quotient.2 (Eq.mpr (congrArg MeasurableSet (Set.ext fun r => ?_)) h1)
  constructor
  · intro h n hn
    obtain ⟨e, -, -⟩ : SameChain r (fun _ => none) := Quotient.exact h
    have := (e ⟨n, hn⟩).2
    simp at this
  · intro h
    refine congrArg (Quotient.mk _) (funext fun n => ?_)
    exact Option.not_isSome_iff_eq_none.1 (h n)

/-- `Fit` is a property of the disks. -/
theorem fit_iff {F F' : (s : Side) → Forest γ s} (H : ∀ e, Reg (F e)) (H' : ∀ e, Reg (F' e)) {R : RDisk γ → ℝ≥0∞} {T : Dsk → Dsk}
    (hT : BijOn T (Jm (pa F)) (Jm (pa F')))
    (h1 : ∀ q ∈ Jm (pa F), (F q.1).disk q.2 = (F' (T q).1).disk (T q).2 ∧ siz (pa F) q = siz (pa F') (T q)) :
    (∀ e, Fit R (F e)) ↔ ∀ e, Fit R (F' e) := by
  have key : ∀ {G : (s : Side) → Forest γ s}, (∀ e, Reg (G e)) →
      ((∀ e, Fit R (G e)) ↔ ∀ q ∈ Jm (pa G), siz (pa G) q = (R ((G q.1).disk q.2)).toReal) := fun {G} K =>
    ⟨fun h q hq => (h q.1).2 q.2 hq, fun h e => ⟨(K e).path.cadlag, fun v hv => h (e, v) hv⟩⟩
  rw [key H, key H']
  constructor
  · intro h q' hq'
    obtain ⟨q, hq, rfl⟩ := hT.surjOn hq'
    rw [← (h1 q hq).1, ← (h1 q hq).2, h q hq]
  · intro h q hq
    rw [(h1 q hq).1, (h1 q hq).2, h _ (hT.mapsTo hq)]

/-- A well-formed record with beads does not have the surface of a record without beads. -/
theorem no_chain {r r' : RawChain HField} {R R' : Rec γ} (h : WF R) (h' : WF R') (hr : plainBeads γ r = R.1) (hr' : plainBeads γ r' = R'.1)
    (hs : SameBeaded γ (glued γ r R.2) (glued γ r' R'.2)) (h0 : R.1 = default) : R'.1 = default := by
  obtain rfl := S27OA.bare_of (hr.trans h0)
  by_contra hn
  obtain ⟨i, hi⟩ : ∃ i, (r' i).isSome := by
    by_contra hi
    push Not at hi
    refine hn (hr'.symm.trans (congrArg (Quotient.mk _) (funext fun n => ?_)))
    have h1 : r' n = none := Option.not_isSome_iff_eq_none.1 (by simpa using hi n)
    show r'.map (Bead.of γ) n = none
    unfold RawChain.map
    rw [h1]; rfl
  by_cases hB : ∃ e, (R.2 e).isSome
  · exact chain_thread (h'.2 r' hr') h'.1 hi ((line_thread h.1 hB).congr hs.symm)
  · obtain ⟨-, e, -, -⟩ := hs
    have h1 := ((ixE R.2).symm (e.symm (.inl ⟨i, hi⟩))).2
    exact notMem_empty _ ((Jm_none hB).subset h1)

end MoT.S27OB
