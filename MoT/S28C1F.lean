import MoT.S28C1E
import MoT.S28C1D

/-!
# Piece 28.C1, F: the shape of a counterflow line with its two walls

`shape_of`: if the reflected curve `c.map exchange` has the frontier facts of the library with the walls `L`, `R`, and `c` runs along no
simple curve, then `c` has the shape `WallShape`, and its walls are `changeEnds R` and `changeEnds L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S28C1

open MoT.For
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N17_1Fin (Front)
open IGBlueprint.Lib.N19_4Fin (wal_of)

variable {L R c : Curve} {C D : Chamber} {p q : Piece}

theorem wall_pair (h : Front L R (c.map exchange)) : wall c = pair (swap L R) := by
  funext s; cases s
  · exact wall_left h
  · exact wall_right h

/-- The common points of the two walls. -/
theorem gap_common (hC : C.gap L R) : C.leave ∈ L.trace ∩ R.trace ∧ C.enter ∈ L.trace ∩ R.trace :=
  ⟨⟨hC.2.2.1.1, hC.2.2.2.1.1⟩, hC.2.2.1.2.1, hC.2.2.2.1.2.1⟩

/-- Gaps which are run through one after the other lie in this order along both walls. -/
theorem prior_walls (h : frontierOrder L R (c.map exchange)) (hC : C.gap L R) (hD : D.gap L R) (hne : C ≠ D)
    (hp : C.prior D (c.map exchange)) (s : Side) :
    (pair (swap L R) s).firstTime {exH C.leave} ≤ (pair (swap L R) s).firstTime {exH D.enter} := by
  have h1 : L.precedes D.enter C.leave := (h.2.2.2.2.2.2.2.2.2.2.1 C hC D hD hne).1 hp
  have h2 : (orig L R s).precedes D.enter C.leave := by
    cases s
    · exact (h.2.2.2.2.1 _ (gap_common hD).2 _ (gap_common hC).1).1 h1
    · exact h1
  rcases eq_or_ne D.enter C.leave with e | e
  · rw [e]
  · rw [pair_swap]; exact (arc_ex (orig_good h s) h2 e).1.2.2

theorem shape_of (h : Front L R (c.map exchange)) (hc : NoSimplePiece c) (hh : halfChord c) : WallShape c := by
  have ho := h.order
  have hw := wall_pair h
  have hpl := isWall_left h
  have hpr := isWall_right h
  have hne : c.start ≠ c.finish := by rw [hh.1, hh.2.1]; exact OnePoint.coe_ne_infty _
  obtain ⟨φ, hφ⟩ := exists_timed hne
  have hwall : ∀ s, IsWall c s (wall c s) := fun s => by
    cases s
    · rw [wall_left h]; exact hpl
    · rw [wall_right h]; exact hpr
  refine ⟨hwall, fun s w hs => isWall_unique hs (hwall s), fun s => ?_, fun s U hU => ?_, ?_, fun U hU => ?_, fun p hp => ?_,
    fun p q hp hq hpq => ?_, fun t u ht htu hu => ?_⟩
  · have key : ∀ W : Curve, W.trace ⊆ (c.map exchange).trace → (changeEnds W).trace ⊆ c.trace := fun W h1 => by
      have h2 := image_mono (f := exH) h1
      rwa [trace_ex, exH_image_image, ← show (changeEnds W).trace = exH '' W.trace from N6_6Pocket.trace_changeEnds W] at h2
    cases s
    · rw [wall_left h]; exact key R (wal_of h).right.sub
    · rw [wall_right h]; exact key L (wal_of h).left.sub
  · obtain ⟨⟨z, -, e⟩, -⟩ := ((hwall s).2.2.2 U).1 hU
    rw [e]
    exact disjoint_left.2 fun r hr => (connectedComponentIn_subset _ _ hr).2
  · rw [wall_left h, wall_right h, N6_5.changeEnds_changeEnds, N6_5.changeEnds_changeEnds]; exact ho
  · rw [hw] at hU ⊢; exact comp_cases h hU
  · rw [hw] at hp
    obtain ⟨C, hC, hU, hF, -⟩ := piece_gap h hp
    obtain ⟨s, t, hS⟩ := exists_span ho hφ hC
    have e1 := hS.firstIn ho hφ hC hc
    have e2 := hS.lastIn ho hφ hC hc
    have e3 : c.inBlock p.U = c.part s t := by rw [hU]; show c.part _ _ = _; rw [e1, e2]
    obtain ⟨k1, k2, k3⟩ := hS.start
    refine ⟨by rw [hU, e1, e2]; exact hS.lt, ?_, ?_, ?_⟩
    · rw [e3, k1]; exact hF.1.2.1.symm
    · rw [e3, k2]; exact hF.1.2.2.symm
    · rw [e3, hU]; exact k3
  · rw [hw] at hp hq
    obtain ⟨C, hC, hU, -, hab⟩ := piece_gap h hp
    obtain ⟨D, hD, hV, -, hab'⟩ := piece_gap h hq
    have hCD : C ≠ D := fun e => hpq (by rw [hU, hV, e])
    obtain ⟨s, t, hS⟩ := exists_span ho hφ hC
    obtain ⟨s', t', hS'⟩ := exists_span ho hφ hD
    rw [hU, hV, hS.firstIn ho hφ hC hc, hS.lastIn ho hφ hC hc, hS'.firstIn ho hφ hD hc, hS'.lastIn ho hφ hD hc]
    rcases ho.2.2.2.2.2.2.2.1.2.1 C hC D hD hCD with h1 | h1
    · refine Or.inl ⟨?_, fun r => ?_⟩
      · refine (hφ.strict.le_iff_le hS.t_mem hS'.s_mem).1 ?_
        rw [hS.last, hS'.first]; exact h1
      · rw [(hab r).2, (hab' r).1]; exact prior_walls ho hC hD hCD h1 r
    · refine Or.inr ⟨?_, fun r => ?_⟩
      · refine (hφ.strict.le_iff_le hS'.t_mem hS.s_mem).1 ?_
        rw [hS'.last, hS.first]; exact h1
      · rw [(hab' r).2, (hab r).1]; exact prior_walls ho hD hC hCD.symm h1 r
  · have htI : t ∈ unitInterval := ⟨ht, htu.le.trans hu⟩
    have huI : u ∈ unitInterval := ⟨ht.trans htu.le, hu⟩
    obtain ⟨C, hC, r', hr1, hr2⟩ := ho.2.2.2.2.2.2.2.1.2.2 (φ t) (φ u) (hφ.clock.maps htI).1 (hφ.strict htI huI htu)
      (hφ.clock.maps huI).2
    obtain ⟨p, hp, hU⟩ := gap_piece ho hC
    obtain ⟨s, s', hS⟩ := exists_span ho hφ hC
    obtain ⟨r, hr, rfl⟩ := hφ.clock.surj (show r' ∈ unitInterval from
      ⟨(hφ.clock.maps htI).1.trans hr1.1.le, hr1.2.le.trans (hφ.clock.maps huI).2⟩)
    have hr2' : φ r ∈ Ioo (C.first (c.map exchange)) (C.last (c.map exchange)) := hr2
    rw [← hS.first, ← hS.last] at hr2'
    refine ⟨p, hw ▸ hp, r, ⟨(hφ.strict.lt_iff_lt htI hr).1 hr1.1, (hφ.strict.lt_iff_lt hr huI).1 hr1.2⟩, ?_⟩
    rw [hU, hS.firstIn ho hφ hC hc, hS.lastIn ho hφ hC hc]
    exact ⟨(hφ.strict.lt_iff_lt hS.s_mem hr).1 hr2'.1, (hφ.strict.lt_iff_lt hr hS.t_mem).1 hr2'.2⟩

/-- `GEN.ae_wall` for one curve. -/
theorem WallShape.exists_unique (h : WallShape c) (s : Side) : ∃! w, IsWall c s w := ⟨wall c s, h.isWall s, fun w hw => h.unique s w hw⟩

end MoT.S28C1
