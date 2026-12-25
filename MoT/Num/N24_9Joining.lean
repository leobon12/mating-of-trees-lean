import MoT.Num.N24_9Wall
import MoT.Num.N24_9Records

/-!
# 24.9: the arcs which join two seeds are in the image

Off the image between two visits the two arms of one colour go on together (`Whole.disk_tails`). So up to its meeting with the other arm each arm is in the image (`upTo_sub`), and the piece of the wall between
two feet is there by `wall`. `join_sub`: the joining arcs of two seeds of a good sample are in the closed image. `arcs_ae`: almost surely this holds for all pairs of a list of seeds; no cap is needed.
`ends_ae`: the arms start at their seeds and end on the bank of their colour, so the words `upTo` and `wallPiece` mean what the text says.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Loaded)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

/-- **An arc up to the meeting is in the image**: off the image the two arms go on together, so they have joined before. -/
theorem upTo_sub {J : Set Sph} {X Y : Curve} (hJ : IsClosed J) (hT : Tails J X Y) (h0 : X.run 0 ∈ J) : upTo X Y ⊆ J := by
  rintro _ ⟨t, ⟨ht, hn⟩, rfl⟩
  rcases ht.1.eq_or_lt with h1 | h1
  · rwa [← h1]
  by_contra h
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run X).continuousAt.eventually (hJ.isOpen_compl.mem_nhds h))
  obtain ⟨r, hr, r', hr', e⟩ := hT (max 0 (t - ε)) t (le_max_left _ _) (max_lt h1 (by linarith)) ht.2 fun r hr => h2 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, le_max_right 0 (t - ε)])
  exact hn r ⟨(le_max_left _ _).trans hr.1.le, hr.2⟩ ⟨r', Ioo_subset_Icc_self hr', e⟩

/-- The end of a curve which does not join before its end is in the arc. -/
theorem finish_upTo {X Y : Curve} (h : ∀ r ∈ Ico (0 : ℝ) 1, ¬ Joined X Y r) : X.finish ∈ upTo X Y := ⟨1, ⟨⟨zero_le_one, le_rfl⟩, h⟩, rfl⟩

variable {K : ℝ} {V V' : Set ℂ} {ζ z : ℕ → ℂ} {E : DiskHost} {C : Set Sample} {g : HField}
  {G : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _ : N62_4.DiskRadii, (ℕ → ℝ) × Curve → Curve} {R : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

/-- The two ends of an arm in the disk. -/
theorem arm_ends (hE : E.Valid) (hζ : denseList dWin ζ) (W : Smp K (fun j => E.back (ζ j)) g) (l : ℕ) (s : Side) :
    (E.arm K s (ζ l) g).start = pt (ζ l) ∧ ∃ x ∈ s.ray, (stoppedArm K .bare (E.back (ζ l)) g s.opp).finish = realPt x ∧ (E.arm K s (ζ l) g).finish = E.f (realPt x) := by
  have v := viewB hE
  have hc := v.ext.2.mono (W.sub l s.opp)
  obtain ⟨x, hx, e⟩ := N68_3Fin.arm_foot (W.law l) s.opp
  refine ⟨?_, x, by cases s <;> exact hx, e, ?_⟩
  · refine (N62_6Fin.start_map' hc).trans ?_
    show E.f (stoppedArm K .bare (E.back (ζ l)) g s.opp).start = _
    rw [W.start l, v.up (hζ.1 (mem_range_self l))]
  · refine (N62_6Fin.finish_map' hc).trans ?_
    exact congrArg E.f e

/-- **The joining arcs are in the image.** -/
theorem join_sub (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q R) (hE : E.Valid) (hζ : denseList dWin ζ) (W : Whole C K (fun j => E.back (ζ j)) g) (i j : ℕ) (s : Side) :
    joinArc E K s (ζ i) (ζ j) g ⊆ pt '' E.image K (ζ i) (ζ j) g := by
  have v := viewB hE
  have hc := v.ext.2
  rw [image_pt hE hζ W.smp]
  have T1 : Tails _ (E.arm K s (ζ i) g) (E.arm K s (ζ j) g) := W.disk_tails (i := i) (j := j) (s := s.opp) hk hL hc v.inj
  have T2 : Tails _ (E.arm K s (ζ j) g) (E.arm K s (ζ i) g) := W.disk_tails (i := j) (j := i) (s := s.opp) hk hL hc v.inj
  rw [uIcc_comm] at T2
  set J := E.f '' ((plainFill K g).run '' uIcc (tm K (E.back (ζ i)) g) (tm K (E.back (ζ j)) g)) with hJ
  have cl : IsClosed J := by
    refine ((isCompact_uIcc.image (N17_2Window.continuous_run _)).image_of_continuousOn (hc.mono ?_)).isClosed
    rw [← W.smp.shape.2.2.2.1]
    exact image_mono (uIcc_subset_Icc (Smp.tm_mem (u := fun j => E.back (ζ j)) i) (Smp.tm_mem (u := fun j => E.back (ζ j)) j))
  have seed : ∀ l, tm K (E.back (ζ l)) g ∈ uIcc (tm K (E.back (ζ i)) g) (tm K (E.back (ζ j)) g) → (E.arm K s (ζ l) g).run 0 ∈ J := fun l hl => by
    rw [show (E.arm K s (ζ l) g).run 0 = pt (ζ l) from (arm_ends hE hζ W.smp l s).1, ← v.up (hζ.1 (mem_range_self l))]
    exact mem_image_of_mem _ ⟨_, hl, W.smp.tm_run l⟩
  have U1 := upTo_sub cl T1 (seed i left_mem_uIcc)
  have U2 := upTo_sub cl T2 (seed j right_mem_uIcc)
  refine union_subset (union_subset U1 U2) ?_
  rintro w ⟨hn, x, y, r, hx, hy, hr, rfl⟩
  obtain ⟨-, x', -, ex, ex'⟩ := arm_ends hE hζ W.smp i s
  obtain ⟨-, y', -, ey, ey'⟩ := arm_ends hE hζ W.smp j s
  have rc : ∀ y : ℝ, realPt y ∈ closure half := fun y => frontier_subset_closure (N56_9Fin.real_front y)
  obtain rfl := N7_3Fin.realPt_inj (v.inj (rc _) (rc _) (hx.trans ex'))
  obtain rfl := N7_3Fin.realPt_inj (v.inj (rc _) (rc _) (hy.trans ey'))
  by_cases hxy : x = y
  · subst hxy
    rw [uIcc_self, mem_singleton_iff] at hr
    rw [hr, hx]; exact U1 (finish_upTo hn)
  · exact mem_image_of_mem _ (wall W ex ey hxy hr)

/-- The joining arcs of all pairs of a list of seeds. -/
theorem arcs_ae (hK : K ∈ Ioo (4 : ℝ) 8) (hE : E.Valid) (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᵐ g ∂Word.bare.field K, ∀ i j, ∀ s : Side, joinArc E K s (z i) (z j) g ⊆ pt '' E.image K (z i) (z j) g := by
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨C, hC, J, Q, R, hL⟩ := N59_1Fin.exists_loaded hk.1
  obtain ⟨ζ, hζ, hi, hζz⟩ := exists_list hz
  choose a ha using hζz
  filter_upwards [whole_ae hC hK hE hζ hi] with g W i j s
  rw [← ha i, ← ha j]; exact join_sub hk hL hE hζ W _ _ s

/-- **The words of the statement**: almost surely all arms start at their seeds and end on the bank of their colour. -/
theorem ends_ae (hK : K ∈ Ioo (4 : ℝ) 8) (hE : E.Valid) (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᵐ g ∂Word.bare.field K, ∀ i, ∀ s : Side, (E.arm K s (z i) g).start = pt (z i) ∧ (E.arm K s (z i) g).finish ∈ E.f '' s.physicalRay := by
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded (N47_2Fin.dual_flowing hK.1).1
  obtain ⟨ζ, hζ, hi, hζz⟩ := exists_list hz
  choose a ha using hζz
  filter_upwards [whole_ae hC hK hE hζ hi] with g W i s
  rw [← ha i]
  obtain ⟨h1, x, hx, -, h2⟩ := arm_ends hE hζ W.smp (a i) s
  exact ⟨h1, _, ⟨x, hx, rfl⟩, h2.symm⟩

end MoT.Num.N24_9
