import IGBlueprint.S48Reverse
import IGBlueprint.S49Fill
import IGBlueprint.S51Boundary
import IGBlueprint.Lib.N7_1

/-! # 25.Fl1: the splice in the half-plane

Node Fl1 of `docs/reading/sections-25-26.md`: `narrow K` and `w = criticalPair K`. All words are those of
`IGBlueprint`; nothing new is defined. (a)-(e) of the node are the five theorems below; they assemble
`n48_5`, `n68_3`, `n51_3`, `n49_4` and `n51_1`.

In (d), `BoundaryTree.product K w z` says: there are sides `s i`, fixed by the tree, such that the cell of
`z i` is a cell of the tree with side `s i`, its unsigned field has the law `(s i).rootLaw K`, and the fields
of any finitely many `z i` in different faces are independent. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter IGBlueprint

namespace MoT.Pf.S25_Fl1

/-- (a) The critical pair has the four profiles which the passages need. -/
theorem profiles (K : ℝ) (hK : narrow K) :
    (criticalPair K).filling K ∧ (criticalPair K).twoEnded K ∧
      (criticalPair K).stoppedProfile K ∧ (criticalPair K).branching K := by
  have h4 : 4 < K := hK.1
  have h8 : K < 8 := hK.2
  have h2 : -2 < crit K := by unfold crit; linarith
  have hleg : (criticalPair K).legal := Lib.N7_1.legal_adj h2 h2
  have hcum : ∀ (s : Side) (r : ℝ), 0 ≤ r → (criticalPair K).cum s r = crit K := by
    intro s r hr
    cases s
    · exact Lib.N7_1.cum_adj_left _ _ hr
    · exact Lib.N7_1.cum_adj_right _ _ hr
  have havoid : crit K < avoid K := by unfold crit avoid; linarith
  have hbr : crit K < K - 4 := by unfold crit; linarith
  refine ⟨⟨hleg, fun s r hr => ?_⟩, ⟨hleg, fun s r hr => ?_⟩, ⟨hleg, fun s r hr => ?_⟩,
    ⟨hleg, fun s r hr => ?_⟩⟩
  · exact (hcum s r hr).le
  · rw [hcum s r hr]; exact havoid
  · rw [hcum s r hr]; exact ⟨h2, havoid⟩
  · rw [hcum s r hr]; exact hbr

/-- (b) The paired filling is the splicing of the critical chord. -/
theorem pairedFill_eq_insertedFill (K : ℝ) (hK : narrow K) :
    pairedFill K =ᵐ[(criticalPair K).field K] insertedFill K (criticalPair K) := by
  obtain ⟨hfill, htwo, hstop, -⟩ := profiles K hK
  have hpaired : pairedFill K =ᵐ[(criticalPair K).field K] treeFill K (criticalPair K) :=
    (n68_3 K (criticalPair K) hK hstop).2.1 _ (n48_5 K hK).2.1
  exact hpaired.trans ((n51_3 K (criticalPair K) hK htwo).2.2 hfill)

/-- (c) The components of the chord are the inserted blocks of the paired filling. -/
theorem chordInsertions_pairedFill (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    ∀ᵐ g ∂(criticalPair K).field K,
      chordInsertions K (criticalPair K) g z (pairedFill K g) := by
  have h := (n49_4 K (criticalPair K) hK (profiles K hK).1).1.2 z hz
  filter_upwards [h, pairedFill_eq_insertedFill K hK] with g hg he
  rw [he]
  exact hg

/-- (d) Given the boundary tree of a good list, the fields of the cells are independent rooted fields. -/
theorem cells_product (K : ℝ) (hK : narrow K) (e : BoundaryList) (he : e.good) (z : SeedList) (hz : inHalf z) :
    Conditional ((criticalPair K).field K) (boundaryTree K (criticalPair K) e) id
      (fun T => T.product K (criticalPair K) z) :=
  ((n51_1 K (criticalPair K) e hK (profiles K hK).2.2.2 he).1.2.2.1 z hz).1

/-- (e) The branch towards a boundary point is the chord up to its first visit. -/
theorem targetBranch_eq_through (K : ℝ) (hK : narrow K) (v : Sph) (hv : v ∈ frontier half) :
    ∀ᵐ g ∂(criticalPair K).field K,
      targetBranch K (criticalPair K) v g = (graphPath K (criticalPair K) g).through {v} :=
  (n49_4 K (criticalPair K) hK (profiles K hK).1).2.2 v hv

end MoT.Pf.S25_Fl1

#print axioms MoT.Pf.S25_Fl1.profiles
#print axioms MoT.Pf.S25_Fl1.pairedFill_eq_insertedFill
#print axioms MoT.Pf.S25_Fl1.chordInsertions_pairedFill
#print axioms MoT.Pf.S25_Fl1.cells_product
#print axioms MoT.Pf.S25_Fl1.targetBranch_eq_through
