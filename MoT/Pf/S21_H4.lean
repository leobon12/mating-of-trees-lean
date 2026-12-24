import MoT.Pf.S21_H4Def

/-!
# 21.H4: the relations "joined by chains of links" are Borel

For compact `I` the set of `(z, s, t)` with `(s,t)` joined by at most `n` links is closed (projection along the compact set
of the middle time); for closed `I` it is the union over the windows `I ∩ [-m,m]`, hence Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology
open IGBlueprint (Side)
open MoT.Sfc (coord treeRel)

namespace MoT.Pf.S21_H4

variable {z : C(ℝ, ℝ × ℝ)} {I J : Set ℝ}

theorem link_symm {s t : ℝ} (h : (s, t) ∈ link z I) : (t, s) ∈ link z I := by
  obtain ⟨hs, ht, i, he, hle⟩ := h
  refine ⟨ht, hs, i, he.symm, fun u hu => ?_⟩
  rw [uIcc_comm] at hu
  exact he.symm.trans_le (hle u hu)

theorem chain_mem : ∀ {n : ℕ} {s t : ℝ}, (s, t) ∈ chain z I n → s ∈ I ∧ t ∈ I
  | 0, s, t, h => by
    have e : s = t := h.2
    exact ⟨h.1, e ▸ h.1⟩
  | n + 1, s, t, h => by
    rcases h with h | ⟨u, h1, h2⟩
    · exact chain_mem h
    · exact ⟨(chain_mem h1).1, h2.2.1⟩

theorem chain_append {n : ℕ} {a b : ℝ} (h1 : (a, b) ∈ chain z I n) :
    ∀ {m : ℕ} {c : ℝ}, (b, c) ∈ chain z I m → (a, c) ∈ chain z I (n + m)
  | 0, c, h => by
    have e : b = c := h.2
    exact e ▸ h1
  | m + 1, c, h => by
    rcases h with h | ⟨u, h2, h3⟩
    · exact Or.inl (chain_append h1 h)
    · exact Or.inr ⟨u, chain_append h1 h2, h3⟩

theorem chain_one {s t : ℝ} (h : (s, t) ∈ link z I) : (s, t) ∈ chain z I 1 :=
  Or.inr ⟨s, ⟨h.1, rfl⟩, h⟩

theorem chain_symm : ∀ {n : ℕ} {s t : ℝ}, (s, t) ∈ chain z I n → (t, s) ∈ chain z I n
  | 0, s, t, h => by
    have e : s = t := h.2
    exact ⟨e ▸ h.1, e.symm⟩
  | n + 1, s, t, h => by
    rcases h with h | ⟨u, h1, h2⟩
    · exact Or.inl (chain_symm h)
    · have := chain_append (chain_one (link_symm h2)) (chain_symm h1)
      rwa [add_comm] at this

theorem mem_linkRel (z : C(ℝ, ℝ × ℝ)) (I : Set ℝ) (s t : ℝ) :
    (s, t) ∈ linkRel z I ↔ s ∈ I ∧ t ∈ I ∧ Relation.EqvGen (fun x y => (x, y) ∈ link z I) s t := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.1 h
    refine ⟨(chain_mem hn).1, (chain_mem hn).2, ?_⟩
    clear h
    induction n generalizing t with
    | zero =>
      have e : s = t := hn.2
      exact e ▸ Relation.EqvGen.refl s
    | succ n ih =>
      rcases hn with hn | ⟨u, h1, h2⟩
      · exact ih t hn
      · exact Relation.EqvGen.trans _ _ _ (ih u h1) (Relation.EqvGen.rel _ _ h2)
  · rintro ⟨hs, ht, h⟩
    have key : ∀ x y, Relation.EqvGen (fun x y => (x, y) ∈ link z I) x y →
        (x ∈ I → (x, y) ∈ linkRel z I) ∧ (y ∈ I → (y, x) ∈ linkRel z I) := by
      intro x y h
      induction h with
      | rel x y h =>
        exact ⟨fun _ => mem_iUnion.2 ⟨1, chain_one h⟩, fun _ => mem_iUnion.2 ⟨1, chain_one (link_symm h)⟩⟩
      | refl x => exact ⟨fun h => mem_iUnion.2 ⟨0, h, rfl⟩, fun h => mem_iUnion.2 ⟨0, h, rfl⟩⟩
      | symm x y _ ih => exact ⟨ih.2, ih.1⟩
      | trans x y w _ _ ih1 ih2 =>
        have app : ∀ a b c : ℝ, (a, b) ∈ linkRel z I → (b, c) ∈ linkRel z I → (a, c) ∈ linkRel z I := by
          intro a b c h1 h2
          obtain ⟨n, hn⟩ := mem_iUnion.1 h1
          obtain ⟨m, hm⟩ := mem_iUnion.1 h2
          exact mem_iUnion.2 ⟨n + m, chain_append hn hm⟩
        have mem : ∀ a b : ℝ, (a, b) ∈ linkRel z I → b ∈ I := fun a b h => by
          obtain ⟨n, hn⟩ := mem_iUnion.1 h
          exact (chain_mem hn).2
        refine ⟨fun hx => ?_, fun hw => ?_⟩
        · have h1 := ih1.1 hx
          exact app _ _ _ h1 (ih2.1 (mem _ _ h1))
        · have h2 := ih2.2 hw
          exact app _ _ _ h2 (ih1.2 (mem _ _ h2))
    exact (key s t h).1 hs

/-! ## Closed sets -/

theorem continuous_val (i : Side) : Continuous fun p : C(ℝ, ℝ × ℝ) × ℝ => coord i (p.1 p.2) := by
  have h : Continuous fun p : C(ℝ, ℝ × ℝ) × ℝ => p.1 p.2 := continuous_eval
  cases i
  · exact continuous_fst.comp h
  · exact continuous_snd.comp h

theorem isClosed_tree (i : Side) :
    IsClosed {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ treeRel fun u => coord i (q.1 u)} := by
  have c1 : Continuous fun q : C(ℝ, ℝ × ℝ) × ℝ × ℝ => coord i (q.1 q.2.1) :=
    (continuous_val i).comp (continuous_fst.prodMk continuous_snd.fst)
  have c2 : Continuous fun q : C(ℝ, ℝ × ℝ) × ℝ × ℝ => coord i (q.1 q.2.2) :=
    (continuous_val i).comp (continuous_fst.prodMk continuous_snd.snd)
  have e : {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ treeRel fun u => coord i (q.1 u)}
      = {q | coord i (q.1 q.2.1) = coord i (q.1 q.2.2)} ∩
        ⋂ v ∈ Icc (0 : ℝ) 1, {q | coord i (q.1 q.2.1) ≤ coord i (q.1 (q.2.1 + v • (q.2.2 - q.2.1)))} := by
    ext q
    have hu : uIcc q.2.1 q.2.2 = (fun v : ℝ => q.2.1 + v • (q.2.2 - q.2.1)) '' Icc (0 : ℝ) 1 := by
      rw [← segment_eq_uIcc, segment_eq_image']
    simp only [treeRel, mem_setOf_eq, mem_inter_iff, mem_iInter, hu, forall_mem_image]
  rw [e]
  refine (isClosed_eq c1 c2).inter (isClosed_biInter fun v _ => isClosed_le c1 ?_)
  refine (continuous_val i).comp (continuous_fst.prodMk ?_)
  exact continuous_snd.fst.add ((continuous_snd.snd.sub continuous_snd.fst).const_smul v)

theorem isClosed_link (hI : IsClosed I) : IsClosed {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ link q.1 I} := by
  have e : {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ link q.1 I}
      = {q | q.2.1 ∈ I} ∩ ({q | q.2.2 ∈ I} ∩ ({q | q.2 ∈ treeRel fun u => coord Side.left (q.1 u)} ∪
          {q | q.2 ∈ treeRel fun u => coord Side.right (q.1 u)})) := by
    ext q
    have : (∃ i : Side, q.2 ∈ treeRel fun u => coord i (q.1 u)) ↔
        (q.2 ∈ treeRel fun u => coord Side.left (q.1 u)) ∨ (q.2 ∈ treeRel fun u => coord Side.right (q.1 u)) := by
      constructor
      · rintro ⟨i, h⟩
        cases i
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
    exact and_congr Iff.rfl (and_congr Iff.rfl this)
  rw [e]
  exact (hI.preimage continuous_snd.fst).inter ((hI.preimage continuous_snd.snd).inter
    ((isClosed_tree _).union (isClosed_tree _)))

theorem isClosed_chain {I : Set ℝ} (hI : IsCompact I) (n : ℕ) :
    IsClosed {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ chain q.1 I n} := by
  induction n with
  | zero =>
    exact (hI.isClosed.preimage continuous_snd.fst).inter (isClosed_eq continuous_snd.fst continuous_snd.snd)
  | succ n ih =>
    have : CompactSpace I := isCompact_iff_compactSpace.1 hI
    set S : Set (I × (C(ℝ, ℝ × ℝ) × ℝ × ℝ)) :=
      {p | (p.2.2.1, (p.1 : ℝ)) ∈ chain p.2.1 I n ∧ ((p.1 : ℝ), p.2.2.2) ∈ link p.2.1 I} with hS
    have cS : IsClosed S := by
      have m1 : Continuous fun p : I × (C(ℝ, ℝ × ℝ) × ℝ × ℝ) => (p.2.1, p.2.2.1, (p.1 : ℝ)) :=
        continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk (continuous_subtype_val.comp continuous_fst))
      have m2 : Continuous fun p : I × (C(ℝ, ℝ × ℝ) × ℝ × ℝ) => (p.2.1, (p.1 : ℝ), p.2.2.2) :=
        continuous_snd.fst.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd.snd)
      exact (ih.preimage m1).inter ((isClosed_link hI.isClosed).preimage m2)
    have e : {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ chain q.1 I (n + 1)}
        = {q | q.2 ∈ chain q.1 I n} ∪ Prod.snd '' S := by
      ext q
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨t, h1, h2⟩
        exact ⟨(⟨t, h2.1⟩, q), ⟨h1, h2⟩, rfl⟩
      · rintro ⟨⟨t, q'⟩, h, rfl⟩
        exact ⟨t, h.1, h.2⟩
    rw [e]
    exact ih.union (isClosedMap_snd_of_compactSpace S cS)

/-! ## Windows -/

theorem link_mono (h : I ⊆ J) : link z I ⊆ link z J := fun _ hp => ⟨h hp.1, h hp.2.1, hp.2.2⟩

theorem chain_mono (h : I ⊆ J) : ∀ n, chain z I n ⊆ chain z J n
  | 0, _, hp => ⟨h hp.1, hp.2⟩
  | n + 1, p, hp => by
    rcases hp with hp | ⟨t, h1, h2⟩
    · exact Or.inl (chain_mono h n hp)
    · exact Or.inr ⟨t, chain_mono h n h1, link_mono h h2⟩

/-- The window of size `m` of the set of times. -/
def win (I : Set ℝ) (m : ℕ) : Set ℝ := I ∩ Icc (-(m : ℝ)) m

theorem win_mono {m m' : ℕ} (h : m ≤ m') : win I m ⊆ win I m' :=
  inter_subset_inter_right I (Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 h)) (Nat.cast_le.2 h))

theorem eventually_mem_win {t : ℝ} (ht : t ∈ I) : ∀ᶠ m : ℕ in Filter.atTop, t ∈ win I m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|] with m hm
  exact ⟨ht, abs_le.1 hm⟩

theorem eventually_chain : ∀ (n : ℕ) (p : ℝ × ℝ), p ∈ chain z I n → ∀ᶠ m : ℕ in Filter.atTop, p ∈ chain z (win I m) n
  | 0, p, hp => (eventually_mem_win hp.1).mono fun m hm => ⟨hm, hp.2⟩
  | n + 1, p, hp => by
    rcases hp with hp | ⟨t, h1, h2⟩
    · exact (eventually_chain n p hp).mono fun m hm => Or.inl hm
    · filter_upwards [eventually_chain n _ h1, eventually_mem_win h2.1, eventually_mem_win h2.2.1] with m a b c
      exact Or.inr ⟨t, a, b, c, h2.2.2⟩

variable [MeasurableSpace C(ℝ, ℝ × ℝ)] [BorelSpace C(ℝ, ℝ × ℝ)]

theorem measurableSet_chain {I : Set ℝ} (hI : IsClosed I) (n : ℕ) :
    MeasurableSet {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ chain q.1 I n} := by
  have e : {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ chain q.1 I n}
      = ⋃ m : ℕ, {q | q.2 ∈ chain q.1 (win I m) n} := by
    ext q
    simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun h => (eventually_chain n _ h).exists, fun ⟨m, h⟩ => chain_mono inter_subset_left n h⟩
  rw [e]
  refine MeasurableSet.iUnion fun m => (isClosed_chain ?_ n).measurableSet
  exact isCompact_Icc.inter_left hI

theorem measurableSet_linkRel {I : Set ℝ} (hI : IsClosed I) :
    MeasurableSet {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ linkRel q.1 I} := by
  have e : {q : C(ℝ, ℝ × ℝ) × ℝ × ℝ | q.2 ∈ linkRel q.1 I} = ⋃ n, {q | q.2 ∈ chain q.1 I n} := by
    ext q
    simp [linkRel]
  rw [e]
  exact MeasurableSet.iUnion fun n => measurableSet_chain hI n

end MoT.Pf.S21_H4
