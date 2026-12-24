import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import MoT.S28C5A
import MoT.S28C4C

/-!
# Piece 28.C5, part B: the walls and the middle determine the curve (deterministic)

* `middle_on`: the middle on a given list of the pieces.
* `join_curve`: a curve is determined by its parts in the pieces between its walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S28C1 MoT.S28C3 MoT.S28C4 MoT.S13C0

variable {γ : ℝ}

/-! ## The middle on a given list -/

theorem middle_on {r : RawChain (Dec hWin 1)} (h : ∀ i l g c, r i = some (l, g, c) → WallShape (c 0)) {d : CutData}
    (hd : d.Of γ half midWalls r) : ∃ m : RawChain (Dec hWin 1), forget m = d.out ∧ ∀ k l g b l' z c, m k = some (l, g, b) → r (d.idx k) = some (l', z, c) →
      IsChord half (pt 0) pole (b 0) ∧ (b 0).map (d.piece k).F = (c 0).inBlock (d.piece k).U := by
  let cu : ℕ → Curve := fun k => ((r (d.idx k)).map fun x => x.2.2 0).getD default
  refine ⟨fun k => (d.out k).map fun q => (q.1, q.2, fun _ => pieceRead (d.piece k) (cu k)), ?_, fun k l g b l' z c hk hr => ?_⟩
  · funext k
    show ((d.out k).map _).map _ = _
    rw [Option.map_map]; exact congrFun Option.map_id _
  · obtain ⟨⟨l1, g1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hk
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    obtain ⟨l2, z2, c2, h3, h4, -⟩ := hd.1 _ _ _ h1
    rw [h3] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    have e : cu k = c2 0 := by simp [cu, h3]
    rw [e]
    exact read_crossing (h _ _ _ _ h3) h4

/-! ## The curve from its traversals -/

/-- The times of a block. -/
theorem block_times {c : Curve} {U : Region} (h : c.firstIn U < c.lastIn U) : 0 ≤ c.firstIn U ∧ c.lastIn U ≤ 1 := by
  have hs : c.inRegion U ⊆ Icc 0 1 := fun t ht => ht.1
  have hne : (c.inRegion U).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    unfold Curve.firstIn Curve.lastIn at h
    rw [h0, Real.sInf_empty, Real.sSup_empty] at h
    exact lt_irrefl _ h
  exact ⟨le_csInf hne fun t ht => (hs ht).1, csSup_le hne fun t ht => (hs ht).2⟩

theorem not_point {c : Curve} (h : WallShape c) : ∃ z ∈ Icc (0 : ℝ) 1, c.run z ≠ c.run 0 := by
  by_contra! H
  have h1 : ∀ x ∈ c.trace, x = c.run 0 := by rintro _ ⟨t, ht, rfl⟩; exact H t ht
  have hw := (h.isWall .left).1
  have h2 := h1 _ (h.inside .left (hw.1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ : pt 0 ∈ (wall c .left).trace))
  have h3 := h1 _ (h.inside .left (hw.2.1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ : pole ∈ (wall c .left).trace))
  exact OnePoint.coe_ne_infty (0 : ℂ) (h2.trans h3.symm)

/-- **The curve `c'` is the image of `c` under a continuous map `M`**, if this holds for their parts in all pieces between their walls and
the pieces of `c'` are the images of the pieces of `c`, in the same order along the walls. -/
theorem join_curve {c c' : Curve} (h : WallShape c) (h' : WallShape c') {M : SphereMap} (hM : Continuous M) {J : Type} {p p' : J → Piece}
    (hp : ∀ j, IsPiece half (wall c) (p j)) (hp' : ∀ j, IsPiece half (wall c') (p' j)) (hi : ∀ i j, i ≠ j → (p i).U ≠ (p j).U)
    (hi' : ∀ i j, i ≠ j → (p' i).U ≠ (p' j).U) (ha : ∀ q, IsPiece half (wall c) q → ∃ j, (p j).U = q.U)
    (ha' : ∀ q, IsPiece half (wall c') q → ∃ j, (p' j).U = q.U) (ho : ∀ i j, (p i).a .left < (p j).a .left ↔ (p' i).a .left < (p' j).a .left)
    (hb : ∀ j, (c.inBlock (p j).U).map M = c'.inBlock (p' j).U) : c.map M = c' := by
  have k := fun j => (h.through _ (hp j)).1
  have k' := fun j => (h'.through _ (hp' j)).1
  have lt : ∀ (A : Side → Curve) (q : Piece), IsPiece half A q → q.a .left < q.b .left := fun A q hq => (hq.2 .left).2.2.1
  refine (join (f := M ∘ c.run) (g := c'.run) (s := fun j => c.firstIn (p j).U) (t := fun j => c.lastIn (p j).U)
    (s' := fun j => c'.firstIn (p' j).U) (t' := fun j => c'.lastIn (p' j).U) (hM.comp (N17_2Window.continuous_run c))
    (N17_2Window.continuous_run c') (fun j => (block_times (k j)).1) k (fun j => (block_times (k j)).2) (fun j => (block_times (k' j)).1) k'
    (fun j => (block_times (k' j)).2) (fun i j hij => ?_) (fun a b h0 h1 h2 => ?_) (fun a b h0 h1 h2 => ?_) (fun a b h0 h1 h2 => ?_)
    fun j => ?_).trans (N62_7Fin.ofFun_run c')
  · have a1 := lt _ _ (hp i); have a2 := lt _ _ (hp j); have a3 := lt _ _ (hp' i); have a4 := lt _ _ (hp' j)
    rcases h.ordered _ _ (hp i) (hp j) (hi i j hij) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases h'.ordered _ _ (hp' i) (hp' j) (hi' i j hij) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h1, h3⟩
    · have h5 := (ho i j).1 (a1.trans_le (h2 .left))
      exact absurd (a4.trans_le (h4 .left)) h5.not_gt
    · have h5 := (ho j i).1 (a2.trans_le (h2 .left))
      exact absurd (a3.trans_le (h4 .left)) h5.not_gt
    · exact Or.inr ⟨h1, h3⟩
  · obtain ⟨q, hq, hn⟩ := h.dense a b h0 h1 h2
    obtain ⟨j, hj⟩ := ha q hq
    exact ⟨j, by simpa only [hj] using hn⟩
  · obtain ⟨q, hq, hn⟩ := h'.dense a b h0 h1 h2
    obtain ⟨j, hj⟩ := ha' q hq
    exact ⟨j, by simpa only [hj] using hn⟩
  · obtain ⟨z, hz, hne⟩ := not_point h'
    exact run_moves hz hne h0 h1 h2
  · have h1 : Continuous fun u : ℝ => c.run (c.firstIn (p j).U + (c.lastIn (p j).U - c.firstIn (p j).U) * u) :=
      (N17_2Window.continuous_run c).comp (by fun_prop)
    exact (N62_7Fin.map_ofFun h1.continuousOn (P := M) (hM.comp h1).continuousOn).symm.trans (hb j)

end MoT.S28C5
