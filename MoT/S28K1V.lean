import MoT.S28K1N

/-!
# Piece 28.K1, the statement `Sk28.join_ae_cone_cut` of `ForOpen.lean`

`exists_list`: the pieces of a sector can be listed. `Sk28.join_ae_cone_cut`: the walls, the middle and the rest of the cone exist (same text as
`Sk28.join_ae_cone_cut`), from `banks_and_middle`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28K1

open MoT.For IGBlueprint.Lib

variable {K : Region} {A : Side → Curve}

/-- The pieces of a sector, each region once. -/
theorem exists_list (hK : IsOpen K) (A : Side → Curve) : ∃ P : ℕ → Option Piece, (∀ m p, P m = some p → IsPiece K A p) ∧
    (∀ m m' p p', P m = some p → P m' = some p' → p.U = p'.U → m = m') ∧ ∀ p, IsPiece K A p → ∃ m p', P m = some p' ∧ p'.U = p.U := by
  have hO : IsOpen (K \ ((A .left).trace ∪ (A .right).trace)) := hK.sdiff ((trace_closed _).union (trace_closed _))
  set 𝒰 : Set Region := {U | ∃ p, IsPiece K A p ∧ p.U = U} with h𝒰
  have hc : 𝒰.Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := id) ?_ ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ hne
      obtain ⟨w, hw, e⟩ := hp.1
      obtain ⟨w', hw', e'⟩ := hp'.1
      rw [Function.onFun, id, id, Set.disjoint_left]
      intro z h1 h2
      refine hne ?_
      rw [e] at h1 ⊢
      rw [e'] at h2 ⊢
      exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w, hw, e⟩ := hp.1
      rw [id, e]; exact hO.connectedComponentIn
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w, hw, e⟩ := hp.1
      rw [id, e]; exact ⟨w, mem_connectedComponentIn hw⟩
  have := hc.toEncodable
  have hP : ∀ {m p}, (Encodable.decode₂ 𝒰 m).map (fun U => U.2.choose) = some p → IsPiece K A p ∧ ∃ h : p.U ∈ 𝒰, Encodable.encode (⟨p.U, h⟩ : 𝒰) = m := by
    intro m p h
    obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := U.2.choose_spec
    have h2 : (⟨U.2.choose.U, ⟨_, h1.1, rfl⟩⟩ : 𝒰) = U := Subtype.ext h1.2
    exact ⟨h1.1, ⟨_, h1.1, rfl⟩, by rw [h2]; exact Encodable.mem_decode₂.1 hU⟩
  refine ⟨fun m => (Encodable.decode₂ 𝒰 m).map fun U => U.2.choose, fun m p h => (hP h).1, fun m m' p p' h h' e => ?_, fun p hp => ?_⟩
  · obtain ⟨-, h1, h2⟩ := hP h
    obtain ⟨-, h3, h4⟩ := hP h'
    rw [← h2, ← h4]; congr 1; exact Subtype.ext e
  · have hU : p.U ∈ 𝒰 := ⟨p, hp, rfl⟩
    refine ⟨Encodable.encode (⟨p.U, hU⟩ : 𝒰), _, ?_, (hU.choose_spec).2⟩
    show Option.map _ _ = _
    rw [Encodable.mem_decode₂.2 rfl]; rfl

/-- The list of the pieces of a sector of the slit cone. -/
def listOf (γ : ℝ) (q : Dec ⊤ 1) (P : ℕ → Option Piece) : CutData where
  idx := fun _ => 0
  piece := fun m => (P m).getD default
  out := fun m => (P m).map fun p => (p.a .left, chg γ hWin (localCoord p.F) q.1)

theorem listOf_of (γ : ℝ) (q : Dec ⊤ 1) (B : (Fin 1 → Curve) → Side → Curve) {P : ℕ → Option Piece} (h1 : ∀ m p, P m = some p → IsPiece K (B q.2) p)
    (h2 : ∀ m m' p p', P m = some p → P m' = some p' → p.U = p'.U → m = m')
    (h3 : ∀ p, IsPiece K (B q.2) p → ∃ m p', P m = some p' ∧ p'.U = p.U) : (listOf γ q P).Of γ K B (RawChain.single q) := by
  have hs : ∀ {m}, ((listOf γ q P).out m).isSome → ∃ p, P m = some p := fun {m} h => by
    have h : ((P m).map _).isSome := h
    rw [Option.isSome_map] at h
    exact Option.isSome_iff_exists.1 h
  have hp : ∀ {m p}, P m = some p → (listOf γ q P).piece m = p := fun {m p} h => by show (P m).getD default = p; rw [h]; rfl
  have ho : ∀ {m p}, P m = some p → (listOf γ q P).out m = some (p.a .left, chg γ hWin (localCoord p.F) q.1) := fun {m p} h => by
    show (P m).map _ = _; rw [h]; rfl
  refine ⟨fun m l' g h => ?_, fun m m' h h' _ e => ?_, fun i l h c hi p hq => ?_, fun m m' h h' => ?_⟩
  · obtain ⟨p, e⟩ := hs (by rw [h]; rfl)
    rw [ho e] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨0, q.1, q.2, rfl, by rw [hp e]; exact h1 m p e, by rw [hp e]; exact h.2.symm⟩
  · obtain ⟨p, e1⟩ := hs h
    obtain ⟨p', e2⟩ := hs h'
    rw [hp e1, hp e2] at e
    exact h2 m m' p p' e1 e2 e
  · have hi0 : i = 0 := by
      by_contra h0
      have : RawChain.single q i = none := ite_eq_right h0
      rw [this] at hi; cases hi
    subst hi0
    have hi : some ((0:ℝ), q) = some (l, h, c) := hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨m, p', e, e'⟩ := h3 p (by rw [show q.2 = c by rw [hi.2]]; exact hq)
    exact ⟨m, by rw [ho e]; rfl, rfl, by rw [hp e]; exact e'⟩
  · obtain ⟨p, e1⟩ := hs h
    obtain ⟨p', e2⟩ := hs h'
    rw [hp e1, hp e2, show lab (listOf γ q P).out m = p.a .left by unfold lab; rw [ho e1]; rfl,
      show lab (listOf γ q P).out m' = p'.a .left by unfold lab; rw [ho e2]; rfl]
    exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (lt_irrefl _)) fun h => h.2⟩

theorem open_plane : IsOpen planeRegion := by
  unfold planeRegion; rw [image_univ]; exact OnePoint.isOpen_range_coe

/-- **Walls, middle and rest of the cone exist**, for one curve. -/
theorem ConeCut.exists_cuts {c : Curve} (h : ConeCut c) (γ : ℝ) (q : Dec ⊤ 1) (hq : q.2 0 = c) :
    (∀ s, ∃! w, IsConeWall (q.2 0) s w) ∧ (∃ m, IsMiddle γ planeRegion coneMid (RawChain.single q) m) ∧
      ∃ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) := by
  subst hq
  refine ⟨h.walls, ?_, ?_⟩
  · obtain ⟨P, h1, h2, h3⟩ := exists_list open_plane (coneMid q.2)
    refine ⟨fun m => (P m).map fun p => (p.a .left, chg γ hWin (localCoord p.F) q.1, fun _ => crossing p (q.2 0)), listOf γ q P,
      listOf_of γ q coneMid h1 h2 h3, ?_, fun n l g b l' h' c' hn hr => ?_⟩
    · funext m
      show Option.map _ (Option.map _ (P m)) = Option.map _ (P m)
      rw [Option.map_map]; rfl
    · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 hn
      simp only [Prod.mk.injEq] at e
      have hr : some ((0:ℝ), q) = some (l', h', c') := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      have hc : c' = q.2 := by rw [hr.2]
      have hb : b 0 = crossing p (q.2 0) := by rw [← e.2.2]
      rw [show (listOf γ q P).piece n = p by show (P n).getD default = p; rw [hp]; rfl, hc, hb]
      exact Classical.epsilon_spec (h.cross p (h1 n p hp)).exists
  · obtain ⟨P, h1, h2, h3⟩ := exists_list (open_plane.sdiff (trace_closed (q.2 0))) (coneRestWalls q.2)
    exact ⟨listOf γ q P, listOf_of γ q coneRestWalls h1 h2 h3⟩

end MoT.S28K1
