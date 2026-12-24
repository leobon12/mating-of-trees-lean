import MoT.S05M5B
import MoT.S05M5C

/-!
# 22.C1, part C: labels and area sums as Borel functions of a chain of beads

`area b`: the total area of the bead `b`, read in its normal form (`S05M5.nf`), a function on surfaces. `lam K β r n`: the label of the entry `n` read off from
the number of earlier beads of area more than `ε` (4.C2c). `tot K β v r`: the total area of the beads with this label at most `v`. All of them
depend on the ordered collection only, so they are functions of the chain (`totC`, `Tame`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S22C1

open MoT.S05M5

variable {γ : ℝ} {n : ℕ}

/-- The total area of a bead, a Borel function of the surface. -/
def area (γ : ℝ) (b : DBead γ n) : ℝ≥0∞ := qArea γ (nf γ b).1 univ

theorem measurable_area : Measurable (area γ (n := n)) :=
  (measurable_area_set MeasurableSet.univ).comp (measurable_fst.comp measurable_nf)

/-- The scales `1/(j+1)`. -/
def eps (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

/-- One for a bead with area more than `ε`. -/
def big (γ : ℝ) (ε : ℝ) (b : DBead γ n) : ℝ≥0∞ := if ENNReal.ofReal ε < area γ b then 1 else 0

theorem measurable_big (ε : ℝ) : Measurable (big γ ε (n := n)) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_area) measurable_const measurable_const

/-- The label of the entry `i`, read off from the areas. -/
def lam (K β : ℝ) (r : RawChain (DBead γ n)) (i : ℕ) : ℝ≥0∞ :=
  liminf (fun j => pre (big γ (eps j)) r i / ENNReal.ofReal (K * eps j ^ (-β))) atTop

theorem measurable_lam (K β : ℝ) (i : ℕ) : Measurable fun r : RawChain (DBead γ n) => lam K β r i :=
  Measurable.liminf fun j => (measurable_pre (measurable_big (eps j)) i).div_const _

/-- The total area of the entries with label at most `v`. -/
def tot (K β v : ℝ) (r : RawChain (DBead γ n)) : ℝ≥0∞ :=
  ∑' i, if (r i).isSome ∧ lam K β r i ≤ ENNReal.ofReal v then len (area γ) r i else 0

theorem measurable_tot (K β v : ℝ) : Measurable (tot K β v : RawChain (DBead γ n) → ℝ≥0∞) :=
  Measurable.tsum fun i => Measurable.ite ((measurableSet_occ i).inter (measurableSet_le (measurable_lam K β i) measurable_const))
    (measurable_len measurable_area i) measurable_const

theorem tot_occ (K β v : ℝ) (r : RawChain (DBead γ n)) :
    tot K β v r = ∑' j : Occ r, if lam K β r j ≤ ENNReal.ofReal v then area γ (ob r j) else 0 := by
  have h : Function.support (fun j => if (r j).isSome ∧ lam K β r j ≤ ENNReal.ofReal v then len (area γ) r j else 0) ⊆ {j | (r j).isSome} := by
    intro j hj
    by_contra h
    exact hj (ite_eq_right fun h' => h h'.1)
  unfold tot
  rw [← tsum_subtype_eq_of_support_subset h]
  refine tsum_congr fun j => ?_
  rw [← len_occ (area γ) r j]
  have := j.2
  simp only [Set.mem_ofPred_eq] at this
  simp only [this, true_and]

/-- What is used of a chain: normal forms are right, the labels read off are finite and in the order of the chain, and the sums are finite. -/
structure Tame (K β : ℝ) (r : RawChain (DBead γ n)) : Prop where
  fine : ∀ i : Occ r, ob r i ∈ Fine γ
  fin : ∀ i : Occ r, lam K β r i < ⊤
  mono : ∀ i j : Occ r, lab r i < lab r j → lam K β r i < lam K β r j
  sum : ∀ N : ℕ, tot K β N r < ⊤

section Congr
variable {K β : ℝ} {r s : RawChain (DBead γ n)}

theorem lam_iso (e : Occ r ≃ Occ s) (h1 : ∀ j, ob r j = ob s (e j)) (h2 : ∀ i j : Occ r, lab r i < lab r j ↔ lab s (e i) < lab s (e j)) (i : Occ r) :
    lam K β r i = lam K β s (e i) := by
  unfold lam
  congr 1
  funext j
  rw [pre_iso e (fun j => by rw [h1]) h2 i]

theorem tot_congr (h : SameChain r s) (v : ℝ) : tot K β v r = tot K β v s := by
  obtain ⟨e, h1, h2⟩ := exists_iso h
  rw [tot_occ, tot_occ, ← e.tsum_eq]
  exact tsum_congr fun j => by rw [lam_iso e h1 h2 j, h1 j]

theorem Tame.congr (h : SameChain r s) (H : Tame K β r) : Tame K β s := by
  obtain ⟨e, h1, h2⟩ := exists_iso h
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun N => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [← h1]; exact H.fine i
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [← lam_iso e h1 h2]; exact H.fin i
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [← lam_iso e h1 h2, ← lam_iso e h1 h2]
    exact H.mono i j ((h2 i j).2 hij)
  · rw [← tot_congr h]; exact H.sum N

end Congr

/-- The sums, as functions of the chain. -/
def totC (γ : ℝ) (n : ℕ) (K β v : ℝ) : Chain (DBead γ n) → ℝ≥0∞ := Quotient.lift (tot K β v) fun _ _ h => tot_congr h v

theorem measurable_totC (K β v : ℝ) : Measurable (totC γ n K β v) := fun _ hs => measurable_tot K β v hs

/-- The good chains. -/
def TameC (γ : ℝ) (n : ℕ) (K β : ℝ) : Set (Chain (DBead γ n)) :=
  {c | Quotient.lift (Tame K β) (fun _ _ h => propext ⟨Tame.congr h, Tame.congr (SameChain.symm h)⟩) c}

theorem measurableSet_tame (K β : ℝ) : MeasurableSet {r : RawChain (DBead γ n) | Tame K β r} := by
  have e : {r : RawChain (DBead γ n) | Tame K β r} =
      ((⋂ i, {r | (r i).isSome}ᶜ ∪ {r | (r i).elim False fun q => q.2 ∈ Fine γ}) ∩ (⋂ i, {r | (r i).isSome}ᶜ ∪ {r | lam K β r i < ⊤})) ∩
        ((⋂ i, ⋂ j, {r | (r i).isSome}ᶜ ∪ ({r | (r j).isSome}ᶜ ∪ ({r | lab r i < lab r j}ᶜ ∪ {r | lam K β r i < lam K β r j}))) ∩
          ⋂ N : ℕ, {r | tot K β N r < ⊤}) := by
    ext r
    have h0 : ∀ i : Occ r, ob r i ∈ Fine γ ↔ (r i).elim False fun q => q.2 ∈ Fine γ := fun i => by rw [eq_some r i]; rfl
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, Set.mem_ofPred_eq, ← imp_iff_not_or]
    constructor
    · exact fun H => ⟨⟨fun i hi => (h0 ⟨i, hi⟩).1 (H.fine ⟨i, hi⟩), fun i hi => H.fin ⟨i, hi⟩⟩, fun i j hi hj => H.mono ⟨i, hi⟩ ⟨j, hj⟩, H.sum⟩
    · exact fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨fun i => (h0 i).2 (h1 i i.2), fun i => h2 i i.2, fun i j => h3 i j i.2 j.2, h4⟩
  rw [e]
  have h1 : ∀ i, MeasurableSet {r : RawChain (DBead γ n) | (r i).elim False fun q => q.2 ∈ Fine γ} := fun i => by
    have h2 : Measurable fun o : Option (ℝ × DBead γ n) => o.elim False fun q => q.2 ∈ Fine γ :=
      S04J0.measurable_elim False (measurableSet_setOfPred.1 (measurable_snd (measurableSet_fine (γ := γ) (n := n))))
    exact (h2.comp (measurable_pi_apply i)).setOf
  refine ((MeasurableSet.iInter fun i => (measurableSet_occ i).compl.union (h1 i)).inter (MeasurableSet.iInter fun i =>
    (measurableSet_occ i).compl.union (measurableSet_lt (measurable_lam K β i) measurable_const))).inter ((MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => (measurableSet_occ i).compl.union ((measurableSet_occ j).compl.union
        ((measurableSet_lt (measurable_lab i) (measurable_lab j)).compl.union (measurableSet_lt (measurable_lam K β i) (measurable_lam K β j))))).inter
          (MeasurableSet.iInter fun N => measurableSet_lt (measurable_tot K β N) measurable_const))

theorem measurableSet_tameC (K β : ℝ) : MeasurableSet (TameC γ n K β) := measurableSet_tame K β

end MoT.S22C1
