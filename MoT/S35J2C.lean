import MoT.S33J1I

/-!
# Piece 35.J2, part C: the lengths of the glued banks of a good exterior chain (deterministic)

`bank_end`: the bank vector at the end `A` of the glued interval of the bead `i` is the closing point of this bead: the beads up to `i` are passed,
the others are ahead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J2

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {e s : Side} {r : RawChain HField} {i j : ℕ}

/-- The banks before the bead `i`. -/
def before (γ : ℝ) (r : RawChain HField) (s : Side) (i : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r i then bankTotal γ (fieldAt r j) s else 0

/-- No point of a bank has the whole bank before it. -/
theorem part_lt {g : HField} (hg : GoodBead γ g) (s : Side) (x : ℝ) : bankLen γ g s (Ioc 0 x) < bankTotal γ g s := by
  have hm : Measurable fun y : ℝ => s.sign * y := measurable_const_mul _
  have h1 : bankLen γ g s (Ioc 0 x) = qLen γ g ((fun y => s.sign * y) ⁻¹' Ioc 0 x) := by
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 fun y hy => hy.1, Measure.map_apply hm measurableSet_Ioc]
  set O : Set ℝ := (fun y => s.sign * y) ⁻¹' Ioi (max x 0) with hO
  have hOo : IsOpen O := isOpen_Ioi.preimage (by fun_prop)
  have hOn : O.Nonempty := by
    refine ⟨s.sign * (max x 0 + 1), ?_⟩
    show max x 0 < s.sign * (s.sign * (max x 0 + 1))
    have : s.sign * (s.sign * (max x 0 + 1)) = max x 0 + 1 := by cases s <;> simp [Side.sign]
    rw [this]; exact lt_add_one _
  have h2 : qLen γ g O ≠ 0 := by
    rw [← hg.whole]; exact (hg.diffuse.2 O (subset_univ _) hOo hOn).ne'
  have h3 : bankLen γ g s (Ioc 0 x) + qLen γ g O ≤ bankTotal γ g s := by
    have hd : Disjoint ((fun y => s.sign * y) ⁻¹' Ioc 0 x) O := disjoint_left.2 fun y hy hy' =>
      absurd (lt_of_le_of_lt (le_max_left x 0) hy') (not_lt.2 hy.2)
    rw [h1, bankTotal_eq, ← measure_union hd hOo.measurableSet]
    refine measure_mono ?_
    rintro y (hy | hy)
    · exact hy.1
    · exact (le_max_right x 0).trans_lt hy
  have h4 := (hg.banks s).2
  exact (ENNReal.lt_add_right (le_self_add.trans h3 |>.trans_lt h4).ne h2).trans_le h3

theorem before_add (hj : (r j).isSome) : before γ r s j + bankTotal γ (fieldAt r j) s =
    ∑' k, if (r k).isSome ∧ (lab r k < lab r j ∨ k = j) then bankTotal γ (fieldAt r k) s else 0 := by
  have h1 : bankTotal γ (fieldAt r j) s = ∑' k, if k = j then bankTotal γ (fieldAt r j) s else 0 := 
    (tsum_ite_eq j fun _ => bankTotal γ (fieldAt r j) s).symm
  unfold before
  rw [h1, ← ENNReal.tsum_add]
  refine tsum_congr fun k => ?_
  by_cases hk : k = j
  · subst hk; simp [hj]
  · simp [hk]

/-- The banks up to `j` lie before every later bead. -/
theorem before_le (hj : (r j).isSome) (h : lab r j < lab r i) : before γ r s j + bankTotal γ (fieldAt r j) s ≤ before γ r s i := by
  rw [before_add hj]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : (r k).isSome ∧ (lab r k < lab r j ∨ k = j)
  · have h2 : lab r k < lab r i := by
      rcases hk.2 with h1 | rfl
      · exact h1.trans h
      · exact h
    rw [ite_eq_left hk, ite_eq_left ⟨hk.1, h2⟩]
  · rw [ite_eq_right hk]; exact zero_le

variable (H : GoodExt γ e r)

include H in
theorem before_fin (hi : (r i).isSome) : before γ r e.opp i + bankTotal γ (fieldAt r i) e.opp < ⊤ := by
  refine lt_of_le_of_lt ?_ (H.summable i hi)
  rw [before_add hi]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : (r k).isSome ∧ (lab r k < lab r i ∨ k = i)
  · have h2 : lab r k ≤ lab r i := by
      rcases hk.2 with h1 | rfl
      · exact h1.le
      · exact le_rfl
    rw [ite_eq_left hk, ite_eq_left ⟨hk.1, h2⟩, S33J1.good_perim (e := e) (H.bead k hk.1)]
    have h3 : bankTotal γ (fieldAt r k) e.opp = ENNReal.ofReal (bankA γ e (fieldAt r k)) :=
      (ENNReal.ofReal_toReal ((H.bead k hk.1).banks e.opp).2.ne).symm
    rw [h3]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  · rw [ite_eq_right hk]; exact zero_le

include H in
theorem ofReal_end (hi : (r i).isSome) : ENNReal.ofReal (gluedEnd γ e r i) = before γ r e.opp i + bankTotal γ (fieldAt r i) e.opp := by
  have h1 : gluedEnd γ e r i = (before γ r e.opp i + bankTotal γ (fieldAt r i) e.opp).toReal := by
    unfold gluedEnd bankPos
    rw [← ENNReal.add_iSup, S33J1.iSup_bank]
    rfl
  rw [h1, ENNReal.ofReal_toReal (before_fin H hi).ne]

include H in
theorem bank_end (hi : (r i).isSome) :
    bankVec γ r e.opp (gluedEnd γ e r i) = fun j => if j = i then pole else if (r j).isSome ∧ lab r j < lab r i then pole else pt 0 := by
  have hfin := before_fin H hi
  have hE := ofReal_end H hi
  have pos : ∀ j x, bankPos γ r e.opp j x = before γ r e.opp j + bankLen γ (fieldAt r j) e.opp (Ioc 0 x) := fun _ _ => rfl
  -- the beads up to `i` are passed
  have passed : ∀ j, (r j).isSome → (j = i ∨ lab r j < lab r i) → ∀ x, ¬ ENNReal.ofReal (gluedEnd γ e r i) ≤ bankPos γ r e.opp j x := by
    intro j hj h x
    rw [not_le, hE, pos]
    have hjf : before γ r e.opp j ≠ ⊤ := (le_self_add.trans_lt (before_fin H hj)).ne
    refine (ENNReal.add_lt_add_left hjf (part_lt (H.bead j hj) e.opp x)).trans_le ?_
    rcases h with rfl | h
    · exact le_rfl
    · exact (before_le hj h).trans le_self_add
  funext j
  unfold bankVec
  by_cases hj : (r j).isSome
  · rw [ite_eq_left hj]
    by_cases h : j = i ∨ lab r j < lab r i
    · have h1 := passed j hj h
      rw [ite_eq_right (h1 0), ite_eq_right fun ⟨x, _, hx⟩ => h1 x hx]
      rcases h with h | h
      · rw [ite_eq_left h]
      · by_cases h2 : j = i
        · rw [ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_left ⟨hj, h⟩]
    · push Not at h
      have h2 : lab r i < lab r j := lt_of_le_of_ne h.2 fun h3 => h.1 (H.labels j i hj hi h3.symm)
      rw [ite_eq_left (show ENNReal.ofReal (gluedEnd γ e r i) ≤ bankPos γ r e.opp j 0 by
        rw [hE, pos]; exact (before_le hi h2).trans le_self_add), ite_eq_right h.1, ite_eq_right fun h3 => not_lt.2 h.2 h3.2]
  · rw [ite_eq_right hj, ite_eq_right fun h : j = i => hj (by rw [h]; exact hi), ite_eq_right fun h => hj h.1]

end MoT.S35J2
