import MoT.S31B2BC
import MoT.S35S3AA
import MoT.S33P1N
import MoT.S33P5AB

/-!
# 33.P5a, part E: one side on one sample

`x = -Y`, the path of the list by disconnection. `newTop`, `firstT` are Borel readings of the path at a jump `T`: the supremum before `T`, and
the last time before `T` at which `x` is above every value below `x_T`. At the time of a bead the path exceeds its old supremum by the real bank
(`top_bead`); at the disconnection of a circle it does not (`top_circle`), and `firstT` is the time at which the circle was first met
(`first_circle`; the passage rule of 33.P3c near the root).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P5A

open MoT.Lev MoT.For MoT.Zip MoT.Sk33 MoT.Anc

variable {γ : ℝ} {e : Side} {r : RawChain HField} {F : Forest γ e}

/-! ## Readings of a path -/

/-- The supremum before `T`. -/
def newTop (x : ℝ≥0 → ℝ) (T : ℝ≥0) : EReal := ⨆ w : ℚ≥0, if (w : ℝ≥0) < T then ((x w : ℝ) : EReal) else ⊥

/-- The last time before `T` at which `x` is above every value below `x_T`. -/
def firstT (x : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ≥0 :=
  (⨅ k : ℕ, ⨆ w : ℚ≥0, if (w : ℝ≥0) < T ∧ atT x T - 1 / ((k : ℝ) + 1) < x w then ((w : ℝ≥0) : ℝ≥0∞) else 0).toNNReal

theorem measurable_newTop : Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => newTop q.1 q.2 := by
  refine Measurable.iSup fun w => Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  exact measurable_coe_real_ereal.comp ((measurable_pi_apply (w : ℝ≥0)).comp measurable_fst)

theorem measurable_firstT : Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => firstT q.1 q.2 := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun k => Measurable.iSup fun w => Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (measurable_atT.sub_const _) ((measurable_pi_apply (w : ℝ≥0)).comp measurable_fst))

/-- Rational times just after `w`. -/
theorem exists_rat {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {w T : ℝ≥0} (hw : w < T) {c : ℝ} (hc : c < x w) :
    ∃ q : ℚ≥0, w ≤ (q : ℝ≥0) ∧ (q : ℝ≥0) < T ∧ c < x q := by
  have h1 : ∀ᶠ s in 𝓝[>] w, c < x s := (hx.isRightContinuous w).eventually (lt_mem_nhds hc)
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨q, h2, h3⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (lt_min hw hb))
  have hq0 : 0 ≤ q := by exact_mod_cast w.coe_nonneg.trans h2.le
  have hcast : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (q : ℝ) := by
    have h := congrArg (fun z : ℚ => (z : ℝ)) (Rat.coe_toNNRat q hq0)
    simp only [Rat.cast_nnratCast] at h
    exact h
  have h4 : w < ((q.toNNRat : ℚ≥0) : ℝ≥0) := NNReal.coe_lt_coe.1 (by rw [hcast]; exact h2)
  have h5 : ((q.toNNRat : ℚ≥0) : ℝ≥0) < min T b := NNReal.coe_lt_coe.1 (by rw [hcast]; exact h3)
  exact ⟨q.toNNRat, h4.le, h5.trans_le (min_le_left _ _), hb' ⟨h4, h5.trans_le (min_le_right _ _)⟩⟩

/-! ## The path of a side -/

/-- `-Y`. -/
def upSide (γ : ℝ) (e : Side) (r : RawChain HField) (F : Forest γ e) : ℝ≥0 → ℝ := fun t => -sideProc γ e r F t

theorem up_cadlag (S : SideShape γ e r F) : IsCadlag (upSide γ e r F) :=
  ⟨fun t => (S.cadlag.isRightContinuous t).neg, fun t => by
    obtain ⟨l, hl⟩ := S.cadlag.tendsto_nhdsLT t
    exact ⟨-l, hl.neg⟩⟩

theorem up_jump (S : SideShape γ e r F) (t : ℝ≥0) : Lev.jump (upSide γ e r F) t = -Lev.jump (sideProc γ e r F) t := by
  have h : Function.leftLim (upSide γ e r F) t = -Function.leftLim (sideProc γ e r F) t := by
    rcases eq_or_ne (𝓝[<] t) ⊥ with h | h
    · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]; rfl
    · have : (𝓝[<] t).NeBot := ⟨h⟩
      exact leftLim_eq_of_tendsto (Pf.S27_F1.tendsto_left S.cadlag t).neg
  unfold Lev.jump
  rw [h]
  unfold upSide
  ring

theorem top_bead (S : SideShape γ e r F) {i : ℕ} (hi : (r i).isSome) :
    newTop (upSide γ e r F) (lineTime F.path (gluedEnd γ e r i)) =
      ((upSide γ e r F (lineTime F.path (gluedEnd γ e r i)) - bankD γ e (fieldAt r i) : ℝ) : EReal) := by
  have h1 := S31B2B.bead_bank S hi
  have hT0 := S31B2B.bead_time_pos S hi
  set T := lineTime F.path (gluedEnd γ e r i) with hT
  refine le_antisymm (iSup_le fun w => ?_) (le_of_forall_lt fun c hc => ?_)
  · split_ifs with hw
    · have h2 := S31B2B.bead_gap S hi hw
      rw [← hT] at h2
      refine EReal.coe_le_coe_iff.2 ?_
      unfold upSide
      linarith
    · exact bot_le
  · obtain ⟨c', hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have h3 : sInf (sideProc γ e r F '' Ico 0 T) < -c' := by
      rw [h1]; have := EReal.coe_lt_coe_iff.1 hc2; unfold upSide at this; linarith
    have hne : (sideProc γ e r F '' Ico 0 T).Nonempty := (nonempty_Ico.2 hT0).image _
    obtain ⟨_, ⟨w, hw, rfl⟩, h4⟩ := exists_lt_of_csInf_lt hne h3
    obtain ⟨q, -, hq2, hq3⟩ := exists_rat (up_cadlag S) hw.2 (show c' < upSide γ e r F w by unfold upSide; linarith)
    refine lt_iSup_iff.2 ⟨q, ?_⟩
    rw [ite_eq_left hq2]
    exact hc1.trans (EReal.coe_lt_coe_iff.2 hq3)

theorem top_circle (S : SideShape γ e r F) {v : ℝ≥0} (hv : v ∈ jumps F.path) :
    ¬ newTop (upSide γ e r F) (circleTime F.path v 0) < ((upSide γ e r F (circleTime F.path v 0) : ℝ) : EReal) := fun h => by
  obtain ⟨w, hw, h1⟩ := S.circle_min v hv
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have h2 : c < upSide γ e r F w := (EReal.coe_lt_coe_iff.1 hc2).trans_le (by unfold upSide; linarith)
  obtain ⟨q, -, hq2, hq3⟩ := exists_rat (up_cadlag S) hw h2
  have h3 : ((upSide γ e r F q : ℝ) : EReal) ≤ newTop (upSide γ e r F) (circleTime F.path v 0) := by
    refine le_trans ?_ (le_iSup _ q)
    rw [ite_eq_left hq2]
  exact absurd (h3.trans_lt hc1) (not_lt.2 (EReal.coe_le_coe_iff.2 hq3.le))

/-- **The first encounter of a circle is read at its disconnection.** -/
theorem first_circle (S : SideShape γ e r F) (hF : IsGoodPath F.path) {v : ℝ≥0} (hv : v ∈ jumps F.path) :
    firstT (upSide γ e r F) (circleTime F.path v 0) = v := by
  set T := circleTime F.path v 0 with hT
  set x := upSide γ e r F with hx
  have hl : 0 < Lev.jump F.path v := hv
  have hpass := S.circle_pass v hv
  rw [← hT] at hpass
  set U : ℕ → ℝ≥0∞ := fun k => ⨆ w : ℚ≥0, if (w : ℝ≥0) < T ∧ atT x T - 1 / ((k : ℝ) + 1) < x w then ((w : ℝ≥0) : ℝ≥0∞) else 0 with hU
  have hbdd : ∀ z, BddAbove {w | w < T ∧ sideProc γ e r F w < sideProc γ e r F T + z} := fun z => ⟨T, fun w hw => hw.1.le⟩
  have key : ⨅ k, U k = (v : ℝ≥0∞) := by
    refine le_antisymm ?_ (le_iInf fun k => ?_)
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨δ, hδ, h1⟩ := S31B2B.circle_near hF hv hε
      obtain ⟨z, hz, hzδ, h2⟩ := S31B2B.exists_near hl hδ hpass
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hz.1
      refine (iInf_le _ k).trans (iSup_le fun w => ?_)
      split_ifs with hw
      · have h3 : (w : ℝ≥0) ≤ circleTime F.path v (Lev.jump F.path v - z) := by
          rw [h2]
          refine le_csSup (hbdd z) ⟨hw.1, ?_⟩
          have h4 := hw.2
          rw [atT_eq (up_cadlag S)] at h4
          have h5 : -sideProc γ e r F T - 1 / ((k : ℝ) + 1) < -sideProc γ e r F w := h4
          linarith
        rw [← ENNReal.coe_add]
        exact ENNReal.coe_le_coe.2 (h3.trans (h1 z ⟨hz.1, hzδ⟩).2)
      · exact bot_le
    · obtain ⟨δ, hδ, h1⟩ := S31B2B.circle_near hF hv (one_pos : (0 : ℝ≥0) < 1)
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨z, hz, hzδ, h2⟩ := S31B2B.exists_near hl (lt_min hδ hk) hpass
      have h3 := (h1 z ⟨hz.1, hzδ.trans_le (min_le_left _ _)⟩).1
      rw [h2] at h3
      have hne : {w | w < T ∧ sideProc γ e r F w < sideProc γ e r F T + z}.Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty.1 hne] at h3
        simp at h3
      obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup hne h3
      have h4 : atT x T - 1 / ((k : ℝ) + 1) < x w := by
        rw [atT_eq (up_cadlag S)]
        show -sideProc γ e r F T - 1 / ((k : ℝ) + 1) < -sideProc γ e r F w
        linarith [hw.2, hzδ.trans_le (min_le_right δ (1 / ((k : ℝ) + 1)))]
      obtain ⟨q, hq1, hq2, hq3⟩ := exists_rat (up_cadlag S) hw.1 h4
      refine le_trans (ENNReal.coe_le_coe.2 (hvw.le.trans hq1)) (le_trans ?_ (le_iSup _ q))
      rw [ite_eq_left ⟨hq2, hq3⟩]
  unfold firstT
  rw [show (⨅ k : ℕ, ⨆ w : ℚ≥0, if (w : ℝ≥0) < T ∧ atT x T - 1 / ((k : ℝ) + 1) < x w then ((w : ℝ≥0) : ℝ≥0∞) else 0) = v from key]
  exact ENNReal.toNNReal_coe v

/-! ## The order of the beads -/

theorem end_mono (H : GoodExt γ e r) {i j : ℕ} (hi : (r i).isSome) (hj : (r j).isSome) (h : lab r i < lab r j) :
    0 ≤ gluedEnd γ e r i ∧ gluedEnd γ e r i ≤ gluedEnd γ e r j := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [S33P1.gluedEnd_eq, S33P1.gluedEnd_eq]
  have hb : ∀ k, (r k).isSome → bankTotal γ (fieldAt r k) e.opp ≤ ENNReal.ofReal (perim γ (fieldAt r k)) := fun k hk => by
    have G := H.bead k hk
    have h0 : rootLen γ (fieldAt r k) univ ≠ ⊤ := fun ht => by
      have h1 := G.diffuse.1 0
      have h2 : (univ : Set ℝ) ⊆ (Side.left.ray ∪ Side.right.ray) ∪ {0} := fun x _ => by
        rcases lt_trichotomy x 0 with h | h | h
        · exact Or.inl (Or.inl (by simp [Side.ray, Side.sign, h]))
        · exact Or.inr h
        · exact Or.inl (Or.inr (by simp [Side.ray, Side.sign, h]))
      have h3 := (measure_mono h2).trans ((measure_union_le (μ := rootLen γ (fieldAt r k)) _ _).trans (add_le_add_left (measure_union_le _ _) _))
      rw [h1, add_zero, G.whole, ← bankTotal_eq, ← bankTotal_eq, ← G.whole, ht] at h3
      exact absurd h3 (not_le.2 (ENNReal.add_lt_top.2 ⟨(G.banks _).2, (G.banks _).2⟩))
    rw [perim, ENNReal.ofReal_toReal h0, bankTotal_eq, ← G.whole]
    exact measure_mono (subset_univ _)
  have hfin : endLen γ r e.opp j < ⊤ := by
    refine lt_of_le_of_lt ?_ (H.summable j hj)
    unfold endLen prefixLen
    rw [← tsum_ite_eq j fun k => bankTotal γ (fieldAt r k) e.opp, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases hk : k = j
    · subst hk
      rw [ite_eq_right fun h => lt_irrefl _ h.2, ite_eq_left rfl, ite_eq_left ⟨hj, le_rfl⟩, zero_add]
      exact hb k hj
    · rw [ite_eq_right hk, add_zero]
      by_cases h2 : (r k).isSome ∧ lab r k < lab r j
      · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, h2.2.le⟩]; exact hb k h2.1
      · rw [ite_eq_right h2]; exact bot_le
  refine ENNReal.toReal_mono hfin.ne ?_
  unfold endLen prefixLen
  refine le_trans ?_ le_self_add
  rw [← tsum_ite_eq i fun k => bankTotal γ (fieldAt r k) e.opp, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_right fun h => lt_irrefl _ h.2, ite_eq_left rfl, ite_eq_left ⟨hi, h⟩, zero_add]
  · rw [ite_eq_right hk, add_zero]
    by_cases h2 : (r k).isSome ∧ lab r k < lab r i
    · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, h2.2.trans h⟩]
    · rw [ite_eq_right h2]; exact bot_le

/-- The beads are met in the order of their labels. -/
theorem time_lt_iff (H : GoodExt γ e r) (S : SideShape γ e r F) (hF : IsGoodPath F.path) {i j : ℕ} (hi : (r i).isSome) (hj : (r j).isSome) :
    lab r i < lab r j ↔ lineTime F.path (gluedEnd γ e r i) < lineTime F.path (gluedEnd γ e r j) := by
  have key : ∀ {i j : ℕ}, (r i).isSome → (r j).isSome → lab r i < lab r j →
      lineTime F.path (gluedEnd γ e r i) < lineTime F.path (gluedEnd γ e r j) := fun {i j} hi hj h => by
    obtain ⟨h1, h2⟩ := end_mono H hi hj h
    rcases h2.lt_or_eq with h3 | h3
    · exact S35S3A.line_strict hF h1 h3
    · have := S.bead_inj i j hi hj (by rw [h3])
      subst this
      exact absurd h (lt_irrefl _)
  refine ⟨key hi hj, fun h => ?_⟩
  rcases lt_trichotomy (lab r i) (lab r j) with h1 | h1 | h1
  · exact h1
  · have := H.labels i j hi hj h1
    subst this
    exact absurd h (lt_irrefl _)
  · exact absurd h (key hj hi h1).asymm

end MoT.S33P5A
