import MoT.S35S4AA
import MoT.S33P1N

/-!
# Piece 35.S4a, part B: the banks of the exterior chain (deterministic)

`BankOK`: different labels, finite ends of the beads, increasing lengths, and the prefix lengths exceed every bound (the sum of the banks diverges:
4.C2). It follows from `GoodExt` (33.P1b), whose glued intervals fill the whole half-line. Then the bank vector is continuous, runs through every
bank of every bead and through every cut point, and at each position some bead is still ahead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S4A

open MoT.For MoT.S34J1 MoT.Sk33 MoT.Anc

variable {γ : ℝ} {ch : RawChain HField} {t : Side} {i j : ℕ}

/-- What is used of the bank `t` of the chain. -/
structure BankOK (γ : ℝ) (ch : RawChain HField) (t : Side) : Prop where
  labels : ∀ i j, (ch i).isSome → (ch j).isSome → lab ch i = lab ch j → i = j
  fin : ∀ i, (ch i).isSome → endLen γ ch t i < ⊤
  strict : ∀ i, (ch i).isSome → ∀ x x', 0 ≤ x → x < x' → bankPos γ ch t i x < bankPos γ ch t i x'
  unb : ∀ y : ℝ, ∃ i, (ch i).isSome ∧ ENNReal.ofReal y ≤ prefixLen γ ch t i

theorem end_le (f : ℕ → ℝ≥0∞) (hf : ∀ k, ((ch k).isSome ∧ lab ch k < lab ch i) ∨ k = i → bankTotal γ (fieldAt ch k) t ≤ f k) :
    endLen γ ch t i ≤ ∑' k, f k := by
  unfold endLen prefixLen
  rw [← tsum_ite_eq i fun k => bankTotal γ (fieldAt ch k) t, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = i
  · subst hk; simpa using hf k (.inr rfl)
  · by_cases h1 : (ch k).isSome ∧ lab ch k < lab ch i
    · simpa [hk, h1] using hf k (.inl h1)
    · simp [hk, h1]

theorem end_step (hi : (ch i).isSome) (h : lab ch i < lab ch j) : endLen γ ch t i ≤ prefixLen γ ch t j := by
  refine end_le _ fun k hk => ?_
  have : (ch k).isSome ∧ lab ch k < lab ch j := by
    rcases hk with hk | rfl
    · exact ⟨hk.1, hk.2.trans h⟩
    · exact ⟨hi, h⟩
  rw [ite_eq_left this]

theorem pos_le (x : ℝ) : bankPos γ ch t i x ≤ endLen γ ch t i := add_le_add le_rfl (measure_mono (subset_univ _))

theorem pos_zero : bankPos γ ch t i 0 = prefixLen γ ch t i := by
  unfold bankPos; rw [Ioc_self, measure_empty, add_zero]; rfl

theorem ray_meas (s : Side) : MeasurableSet s.ray := measurableSet_lt measurable_const (measurable_const_mul _)

theorem perim_fin {g : HField} (hg : GoodBead γ g) : rootLen γ g univ < ⊤ := by
  have h1 : (univ : Set ℝ) ⊆ (Side.left.ray ∪ {0}) ∪ Side.right.ray := fun x _ => by
    rcases lt_trichotomy x 0 with h | h | h
    · exact .inl (.inl (by simp [Side.ray, Side.sign, h]))
    · exact .inl (.inr h)
    · exact .inr (by simp [Side.ray, Side.sign, h])
  refine lt_of_le_of_lt ((measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))) ?_
  rw [hg.diffuse.1, hg.whole, ← bankTotal_eq, ← bankTotal_eq, add_zero]
  exact ENNReal.add_lt_top.2 ⟨(hg.banks _).2, (hg.banks _).2⟩

theorem total_le {g : HField} (hg : GoodBead γ g) (t : Side) : bankTotal γ g t ≤ ENNReal.ofReal (Zip.perim γ g) := by
  rw [Zip.perim, ENNReal.ofReal_toReal (perim_fin hg).ne, bankTotal_eq, ← hg.whole]
  exact measure_mono (subset_univ _)

theorem len_strict {g : HField} (hg : GoodBead γ g) (t : Side) {x x' : ℝ} (hx : 0 ≤ x) (h : x < x') :
    bankLen γ g t (Ioc 0 x) < bankLen γ g t (Ioc 0 x') := by
  have hs : t.sign * t.sign = 1 := by cases t <;> simp [Side.sign]
  have h1 : 0 < bankLen γ g t (Ioo x x') := by
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (show Ioo x x' ⊆ Ioi 0 from fun y hy => hx.trans_lt hy.1), Measure.map_apply (measurable_const_mul _) measurableSet_Ioo,
      ← hg.whole]
    refine hg.diffuse.2 _ (subset_univ _) (isOpen_Ioo.preimage (continuous_const_mul _)) ⟨t.sign * ((x + x') / 2), ?_⟩
    show t.sign * (t.sign * ((x + x') / 2)) ∈ Ioo x x'
    rw [← mul_assoc, hs, one_mul]
    exact ⟨by linarith, by linarith⟩
  have h2 : bankLen γ g t (Ioc 0 x) + bankLen γ g t (Ioo x x') ≤ bankLen γ g t (Ioc 0 x') := by
    rw [← measure_union (disjoint_left.2 fun y hy hy' => not_lt.2 hy.2 hy'.1) measurableSet_Ioo]
    exact measure_mono (union_subset (Ioc_subset_Ioc_right h.le) fun y hy => ⟨hx.trans_lt hy.1, hy.2.le⟩)
  have h3 : bankLen γ g t (Ioc 0 x) ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt (hg.banks t).2).ne
  exact (ENNReal.lt_add_right h3 h1.ne').trans_le h2

/-- **From the good exterior chain.** `GoodExt γ e` speaks of the bank `e.opp`. -/
theorem bank_ok {e : Side} (hG : GoodExt γ e ch) (ht : e.opp = t) : BankOK γ ch t := by
  subst ht
  have hfin : ∀ i, (ch i).isSome → endLen γ ch e.opp i < ⊤ := fun i hi => by
    refine lt_of_le_of_lt (end_le _ fun k hk => ?_) (hG.summable i hi)
    have h1 : (ch k).isSome ∧ lab ch k ≤ lab ch i := by
      rcases hk with hk | rfl
      · exact ⟨hk.1, hk.2.le⟩
      · exact ⟨hi, le_rfl⟩
    rw [ite_eq_left h1]
    exact total_le (hG.bead k h1.1) _
  refine ⟨hG.labels, hfin, fun i hi x x' hx h => ?_, fun y => ?_⟩
  · refine ENNReal.add_lt_add_left ?_ (len_strict (hG.bead i hi) _ hx h)
    exact (lt_of_le_of_lt le_self_add (hfin i hi)).ne
  -- some bead ends beyond any given position
  have key : ∀ y : ℝ, ∃ i, (ch i).isSome ∧ y < (endLen γ ch e.opp i).toReal := fun y => by
    by_contra hne
    push Not at hne
    have h1 : Ioi (max y 0) ⊆ Ioi (0 : ℝ) \ ⋃ i ∈ {i | (ch i).isSome}, Ioo (Zip.gluedEnd γ e ch i - bankA γ e (fieldAt ch i)) (Zip.gluedEnd γ e ch i) := by
      refine fun x hx => ⟨lt_of_le_of_lt (le_max_right y 0) hx, fun hm => ?_⟩
      obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 hm
      have h2 := hx'.2
      rw [S33P1.gluedEnd_eq] at h2
      exact not_lt.2 (hne i hi) ((lt_of_le_of_lt (le_max_left y 0) hx).trans h2)
    have h2 := measure_mono_null h1 hG.null
    rw [Real.volume_Ioi] at h2
    exact ENNReal.top_ne_zero h2
  obtain ⟨i, hi, h1⟩ := key y
  obtain ⟨j, hj, h2⟩ := key (endLen γ ch e.opp i).toReal
  have h3 : endLen γ ch e.opp i < endLen γ ch e.opp j := (ENNReal.toReal_lt_toReal (hfin i hi).ne (hfin j hj).ne).1 h2
  have h4 : lab ch i < lab ch j := by
    rcases lt_trichotomy (lab ch i) (lab ch j) with h | h | h
    · exact h
    · rw [hG.labels i j hi hj h] at h3; exact absurd h3 (lt_irrefl _)
    · exact absurd ((end_step hj h).trans le_self_add) (not_le.2 h3)
  refine ⟨j, hj, le_trans ?_ (end_step hi h4)⟩
  rw [← ENNReal.ofReal_toReal (hfin i hi).ne]
  exact ENNReal.ofReal_le_ofReal h1.le

/-! ## The bank vector -/

theorem vec_none (hj : ¬ (ch j).isSome) (y : ℝ) : bankVec γ ch t y j = pt 0 := ite_eq_right hj

theorem vec_eq (hj : (ch j).isSome) (y : ℝ) : bankVec γ ch t y j = toS t (inv (bankPos γ ch t j) y) := by
  unfold bankVec inv
  rw [ite_eq_left hj]
  split_ifs with h1 h2
  · simp [toS, realPt]
  · have h3 : 0 ≤ sInf {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ ch t j x} := Real.sInf_nonneg fun x hx => hx.1.le
    unfold toS
    rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h3]
  · simp [toS]

theorem BankOK.cont (H : BankOK γ ch t) : Continuous (bankVec γ ch t) := by
  refine continuous_pi fun j => ?_
  by_cases hj : (ch j).isSome
  · simp only [vec_eq hj]
    exact (toS_cont t).comp (inv_cont (H.strict j hj) (H.fin j hj).ne pos_le)
  · simp only [vec_none hj]; exact continuous_const

/-- The beads which end before the position are passed. -/
theorem BankOK.passed (H : BankOK γ ch t) (hj : (ch j).isSome) {y : ℝ} (hy : endLen γ ch t j ≤ ENNReal.ofReal y) : bankVec γ ch t y j = pole := by
  rw [vec_eq hj, inv_top (H.strict j hj) pos_le hy]; exact ite_eq_left rfl

/-- The beads which begin behind the position are ahead. -/
theorem ahead {y : ℝ} (hy : (ch j).isSome → ENNReal.ofReal y ≤ prefixLen γ ch t j) : bankVec γ ch t y j = pt 0 := by
  by_cases hj : (ch j).isSome
  · rw [vec_eq hj, inv, ite_eq_left (by rw [pos_zero]; exact hy hj)]; simp [toS, realPt]
  · exact vec_none hj y

/-- **Every point of the bank `t` of a bead.** -/
theorem BankOK.bank_pt (H : BankOK γ ch t) (hi : (ch i).isSome) {x : ℝ} (hx : 0 < x) :
    ((0, bankVec γ ch t (bankPos γ ch t i x).toReal, fun _ _ => pole) : Pos) = beadPt ch i (realPt (t.sign * x)) := by
  have h1 : ENNReal.ofReal (bankPos γ ch t i x).toReal = bankPos γ ch t i x := ENNReal.ofReal_toReal ((pos_le x).trans_lt (H.fin i hi)).ne
  unfold beadPt
  refine congrArg (fun v => ((0, v, fun _ _ => pole) : Pos)) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_left rfl, vec_eq hi, inv_at (H.strict j hi) hx, toS, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx.le]
  rw [ite_eq_right hj]
  split_ifs with h2
  · refine H.passed h2.1 ?_
    rw [h1]
    exact (end_step h2.1 h2.2).trans (le_self_add : prefixLen γ ch t i ≤ bankPos γ ch t i x)
  · refine ahead fun hs => ?_
    rw [h1]
    refine (pos_le x).trans (end_step hi ?_)
    exact lt_of_le_of_ne (not_lt.1 fun h => h2 ⟨hs, h⟩) fun h => hj (H.labels i j hi hs h).symm

/-- **Every cut point.** -/
theorem BankOK.cut_pt (H : BankOK γ ch t) {S : Set ℕ} (hS : IsPrefix ch S) :
    ∃ y : ℝ, 0 ≤ y ∧ ((0, bankVec γ ch t y, fun _ _ => pole) : Pos) = cutPt ch S := by
  obtain ⟨h1, i₀, hi₀, hn⟩ := hS
  set f : ℕ → ℝ≥0∞ := fun k => if (ch k).isSome ∧ k ∈ S then bankTotal γ (fieldAt ch k) t else 0 with hf
  have hlt : ∀ i, (ch i).isSome → i ∉ S → ∑' k, f k ≤ prefixLen γ ch t i := fun i hi hiS => by
    refine ENNReal.tsum_le_tsum fun k => ?_
    simp only [hf]
    by_cases hk : (ch k).isSome ∧ k ∈ S
    · have h2 : lab ch k < lab ch i := by
        rcases lt_trichotomy (lab ch k) (lab ch i) with h | h | h
        · exact h
        · exact absurd (H.labels k i hk.1 hi h ▸ hk.2) hiS
        · exact absurd (h1 k i hk.1 hi hk.2 h) hiS
      rw [ite_eq_left hk, ite_eq_left ⟨hk.1, h2⟩]
    · rw [ite_eq_right hk]; exact zero_le
  have hfin : ∑' k, f k ≠ ⊤ := ((hlt i₀ hi₀ hn).trans_lt (lt_of_le_of_lt le_self_add (H.fin i₀ hi₀))).ne
  refine ⟨(∑' k, f k).toReal, ENNReal.toReal_nonneg, congrArg (fun v => ((0, v, fun _ _ => pole) : Pos)) (funext fun j => ?_)⟩
  have e1 := ENNReal.ofReal_toReal hfin
  split_ifs with hj
  · refine H.passed hj.1 (e1.symm ▸ end_le _ fun k hk => ?_)
    have : (ch k).isSome ∧ k ∈ S := by
      rcases hk with hk | rfl
      · exact ⟨hk.1, h1 j k hj.1 hk.1 hj.2 hk.2⟩
      · exact hj
    simp only [hf]; rw [ite_eq_left this]
  · exact ahead fun hs => e1.symm ▸ hlt j hs fun h => hj ⟨hs, h⟩

/-- The opening point of a bead is a cut point. -/
theorem bead_zero (hi : (ch i).isSome) : IsPrefix ch {j | lab ch j < lab ch i} ∧ beadPt ch i (pt 0) = cutPt ch {j | lab ch j < lab ch i} := by
  refine ⟨⟨fun a b _ _ ha hb => lt_trans hb ha, i, hi, lt_irrefl (lab ch i)⟩, ?_⟩
  refine congrArg (fun v => ((0, v, fun _ _ => pole) : Pos)) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp
  · rw [ite_eq_right hj]; rfl

end MoT.S35S4A
