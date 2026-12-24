import IGBlueprint.Lib.N19_4FinLower
import IGBlueprint.Lib.N63_1FinRun
import MoT.S28C1E
import MoT.S28C3B

/-!
# Piece 29.N1, part C: visits of one point by the chord (deterministic)

`visit_block`: a point which the chord visits strictly inside the interval of a piece between the walls is visited in this interval only.
From the statement of the library on order and contacts (`WallShape.order`): a contact of the walls is visited once, and every other point
of the chord is visited in the interval of one gap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace MoT.S29N1

open MoT.For MoT.S28C1 MoT.S28C3
open IGBlueprint.Lib.N17_3Fin (onSide homeo_comp)

variable {c : Curve} {p : Piece}

/-- A piece between the walls is a gap of the library. (The proof is the first part of `S28C3.piece_inj`.) -/
theorem piece_is_gap (h : WallShape c) (hp : IsPiece half (wall c) p) :
    ∃ C : Chamber, C.gap (changeEnds (wall c .right)) (changeEnds (wall c .left)) ∧ p.U = exH '' C.U := by
  obtain ⟨⟨z, hz, hU⟩, -⟩ := id hp
  have key : ∀ s, z ∉ onSide s.ray (wall c s).trace := fun s hn => by
    have h1 : Outer (wall c s) s (connectedComponentIn (half \ (wall c s).trace) z) := outer_iff.2 ⟨z, hn, rfl⟩
    refine not_outer h hp (V := connectedComponentIn (half \ (wall c s).trace) z) ?_ (((h.isWall s).2.2.2 _).1 h1)
    rw [hU]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hn.1) fun r hr => ?_
    exact ⟨(connectedComponentIn_subset _ _ hr).1, fun hw => disjoint_left.1 (h.outside s _ h1) hr (walls_sub h hw)⟩
  have eL : (changeEnds (wall c .right)).trace = exH '' (wall c .right).trace := N6_6Pocket.trace_changeEnds _
  have eR : (changeEnds (wall c .left)).trace = exH '' (wall c .left).trace := N6_6Pocket.trace_changeEnds _
  have hq : exH z ∈ half \ ((changeEnds (wall c .left)).trace ∪ (changeEnds (wall c .right)).trace) := by
    rw [eL, eR, ← image_union, ← exH_diff]; exact mem_image_of_mem _ hz
  have hr : exH z ∉ onSide (Ioi 0) (changeEnds (wall c .left)).trace := fun hn => by
    rw [eR, ← ray_right, side_ex_iff] at hn
    exact key .left (exH.injective.mem_set_image.1 hn)
  have hl : exH z ∉ onSide (Iio 0) (changeEnds (wall c .right)).trace := fun hn => by
    rw [eL, ← ray_left, side_ex_iff] at hn
    exact key .right (exH.injective.mem_set_image.1 hn)
  obtain ⟨C, hC, hCU⟩ := gap_of_mid h.order hq hr hl
  exact ⟨C, hC, by rw [hCU, homeo_comp exH hq, exH_exH, eL, eR, ← image_union, ← exH_diff, exH_image_image, ← hU]⟩

/-- **Visits of one point.** -/
theorem visit_block (h : WallShape c) (hs : NoSimplePiece c) (hne : c.start ≠ c.finish) (hp : IsPiece half (wall c) p) {r r' : ℝ}
    (hr : r ∈ Ioo (c.firstIn p.U) (c.lastIn p.U)) (hr' : r' ∈ unitInterval) (e : c.run r' = c.run r) :
    r' ∈ Icc (c.firstIn p.U) (c.lastIn p.U) := by
  obtain ⟨φ, hφ⟩ := exists_timed hne
  obtain ⟨C, hC, hU⟩ := piece_is_gap h hp
  have ho := h.order
  obtain ⟨s, t, S⟩ := exists_span ho hφ hC
  have e1 : c.firstIn p.U = s := by rw [hU]; exact S.firstIn ho hφ hC hs
  have e2 : c.lastIn p.U = t := by rw [hU]; exact S.lastIn ho hφ hC hs
  rw [e1, e2] at hr ⊢
  have hrI : r ∈ unitInterval := ⟨S.s_mem.1.trans hr.1.le, hr.2.le.trans S.t_mem.2⟩
  have hrun : ∀ q ∈ unitInterval, (c.map exchange).run (φ q) = exH (c.run q) := fun q hq => hφ.clock.run q hq
  set x := (c.map exchange).run (φ r) with hx
  have t1 : φ r ∈ (c.map exchange).times x := ⟨hφ.clock.maps hrI, rfl⟩
  have t2 : φ r' ∈ (c.map exchange).times x := ⟨hφ.clock.maps hr', by rw [hx, hrun _ hr', hrun _ hrI, e]⟩
  by_cases hZ : x ∈ (changeEnds (wall c .right)).trace ∩ (changeEnds (wall c .left)).trace
  · have h1 : ((c.map exchange).times x).encard = 1 := ho.2.2.2.2.2.2.2.2.2.2.2.1 x hZ
    obtain ⟨q, hq⟩ := encard_eq_one.1 h1
    rw [hq] at t1 t2
    have h2 : r' = r := hφ.strict.injOn hr' hrI ((show φ r' = q from t2).trans (show φ r = q from t1).symm)
    rw [h2]; exact ⟨hr.1.le, hr.2.le⟩
  · obtain ⟨D, ⟨hD, -, hDt⟩, -⟩ := ho.2.2.2.2.2.2.2.2.2.2.2.2 x ⟨⟨φ r, t1.1, rfl⟩, hZ⟩
    have d1 : φ r ∈ Icc (D.first (c.map exchange)) (D.last (c.map exchange)) := hDt t1
    have d2 : φ r' ∈ Icc (D.first (c.map exchange)) (D.last (c.map exchange)) := hDt t2
    have k1 := hφ.strict S.s_mem hrI hr.1
    have k2 := hφ.strict hrI S.t_mem hr.2
    rw [S.first] at k1
    rw [S.last] at k2
    have hCD : C = D := by
      by_contra hn
      rcases ho.2.2.2.2.2.2.2.1.2.1 C hC D hD hn with h3 | h3
      · exact absurd (h3.trans d1.1) (not_le.2 k2)
      · exact absurd (d1.2.trans h3) (not_le.2 k1)
    rw [← hCD, ← S.first, ← S.last] at d2
    exact ⟨(hφ.strict.le_iff_le S.s_mem hr').1 d2.1, (hφ.strict.le_iff_le hr' S.t_mem).1 d2.2⟩

end MoT.S29N1
