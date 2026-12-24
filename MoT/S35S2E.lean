import MoT.S35S2C
import MoT.S35S2D
import MoT.S34J1KDef
import MoT.S29N2B

/-!
# Piece 35.S2, part E: from the surfaces to the numbers (deterministic)

* `reads_of`: `SideShape` and the good chain give `Reads`.
* `contour_eq`: two contour points of one forest over the chain are equal iff the looptree distance is zero.
* `cross_eq`: the contours of the two forests meet in the pinches of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S2

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {ch : RawChain HField} {s e : Side} {i j : ℕ} {t t' : ℝ≥0}

/-- The beads of the chain. -/
def beadSet (ch : RawChain HField) : Set ℕ := {i | (ch i).isSome}

section Chain
variable (hG : GoodExt γ e ch)
include hG

/-- Beads with smaller labels lie before. -/
theorem end_le (hi : (ch i).isSome) (hj : (ch j).isSome) (s : Side) (h : lab ch i < lab ch j) : highEnd γ ch s i ≤ lowEnd γ ch s j := by
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 ?_
  rw [ofReal_high hG hi]
  refine le_of_le_of_eq ?_ (ofReal_low hG hj s).symm
  unfold pre
  rw [← tsum_ite_eq i fun k => bankTotal γ (fieldAt ch k) s, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = i
  · subst hk; simp [hi, h]
  · by_cases h1 : (ch k).isSome ∧ lab ch k < lab ch i
    · simp [hk, h1, h1.2.trans h]
    · simp only [hk, h1, ite_false, add_zero]; exact zero_le

theorem ends_apart (hi : (ch i).isSome) (hj : (ch j).isSome) (s : Side) (h : i ≠ j) :
    highEnd γ ch s i ≤ lowEnd γ ch s j ∨ highEnd γ ch s j ≤ lowEnd γ ch s i := by
  rcases lt_trichotomy (lab ch i) (lab ch j) with h1 | h1 | h1
  · exact .inl (end_le hG hi hj s h1)
  · exact absurd (hG.labels i j hi hj h1) h
  · exact .inr (end_le hG hj hi s h1)

theorem end_iff (hi : (ch i).isSome) (hj : (ch j).isSome) (s : Side) : highEnd γ ch s j ≤ lowEnd γ ch s i ↔ lab ch j < lab ch i := by
  refine ⟨fun h => ?_, end_le hG hj hi s⟩
  have h1 := low_lt_high hG hi s
  have h2 := low_lt_high hG hj s
  rcases lt_trichotomy (lab ch i) (lab ch j) with h3 | h3 | h3
  · linarith [end_le hG hi hj s h3]
  · obtain rfl := hG.labels i j hi hj h3; linarith
  · exact h3

theorem glued_high (hi : (ch i).isSome) : gluedEnd γ e ch i = highEnd γ ch e.opp i := by
  have h1 : ⨆ x : ℝ, bankPos γ ch e.opp i x = pre γ ch e.opp i + bankTotal γ (fieldAt ch i) e.opp := by
    simp only [bankPos_pre]; rw [← ENNReal.add_iSup, S33J1.iSup_bank]
  unfold gluedEnd highEnd
  rw [h1, ENNReal.toReal_add (pre_fin hG hi _).ne ((hG.bead i hi).banks _).2.ne]

theorem null_ends : volume (Ioi (0 : ℝ) \ ⋃ i ∈ beadSet ch, Ioo (lowEnd γ ch e.opp i) (highEnd γ ch e.opp i)) = 0 := by
  have h := hG.null
  have e1 : ⋃ i ∈ beadSet ch, Ioo (lowEnd γ ch e.opp i) (highEnd γ ch e.opp i) =
      ⋃ i ∈ {i | (ch i).isSome}, Ioo (gluedEnd γ e ch i - bankA γ e (fieldAt ch i)) (gluedEnd γ e ch i) := by
    refine iUnion_congr fun i => iUnion_congr fun hi => ?_
    rw [glued_high hG hi]
    congr 1
    unfold lowEnd highEnd bankA; ring
  rw [e1]; exact h

/-- The beginning of the bank `s` of a bead is the sum of the banks before it. -/
theorem low_sum (hi : (ch i).isSome) (s s' : Side) :
    HasSum ({j | j ∈ beadSet ch ∧ highEnd γ ch s' j ≤ lowEnd γ ch s' i}.indicator fun j => (bankTotal γ (fieldAt ch j) s).toReal) (lowEnd γ ch s i) := by
  have h1 := (pre_fin hG hi s).ne
  have h2 := (ENNReal.summable_toReal h1).hasSum
  rw [← ENNReal.tsum_toReal_eq fun k => ENNReal.ne_top_of_tsum_ne_top h1 k] at h2
  refine h2.congr_fun fun k => ?_
  simp only [indicator, mem_ofPred_eq, beadSet]
  by_cases hk : (ch k).isSome
  · simp only [hk, true_and, end_iff hG hi hk s']
    split_ifs <;> simp
  · simp [hk]

end Chain

/-! ## The process -/

theorem gapLen_eq (y : ℝ≥0 → ℝ) (r u : ℝ≥0) : realLen (fun t => y t.toNNReal) r u = gapLen y r u := by
  have h1 : (fun t : ℝ => y t.toNNReal) '' Ico (u : ℝ) r = y '' Ico u r := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h0 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (u.2.trans ht.1)
      exact ⟨t.toNNReal, ⟨NNReal.coe_le_coe.1 (by rw [h0]; exact ht.1), NNReal.coe_lt_coe.1 (by rw [h0]; exact ht.2)⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_lt_coe.2 ht.2⟩, by simp⟩
  unfold realLen gapLen
  simp only [h1, Real.toNNReal_coe]

/-- **One side as numbers.** -/
theorem reads_of {F : Forest γ e} (S : SideShape γ e ch F) (hG : GoodExt γ e ch) (hF : Lev.IsGoodPath F.path)
    (hs : ∀ s T : ℝ≥0, s ≤ T → HasSum (fun r : {r : ℝ≥0 // s < r ∧ r ≤ T ∧ Lev.jump (sideProc γ e ch F) r < 0} =>
      realLen (fun t => sideProc γ e ch F t.toNNReal) (r : ℝ≥0) s) (sideProc γ e ch F s - Lev.infOn (sideProc γ e ch F) s T))
    (ho : ∀ r, Lev.jump (sideProc γ e ch F) r < 0 → ∀ t < r, ∃ w, t < w ∧ w < r ∧ sideProc γ e ch F w < Function.leftLim (sideProc γ e ch F) r) :
    Reads F.path (sideProc γ e ch F) (beadSet ch) (lowEnd γ ch e.opp) (highEnd γ ch e.opp) fun i => bankD γ e (fieldAt ch i) := by
  have hg : ∀ i ∈ beadSet ch, gluedEnd γ e ch i = highEnd γ ch e.opp i := fun i hi => glued_high hG hi
  have hp : ∀ i ∈ beadSet ch, perim γ (fieldAt ch i) = bankD γ e (fieldAt ch i) + (highEnd γ ch e.opp i - lowEnd γ ch e.opp i) := fun i hi => by
    rw [S33J1.good_perim (e := e) (hG.bead i hi)]; unfold highEnd lowEnd bankA; ring
  refine
    { good := hF, cadlag := S.cadlag, lo_nonneg := fun _ _ => ENNReal.toReal_nonneg, lo_lt := fun i hi => low_lt_high hG hi _,
      d_pos := fun i hi => ENNReal.toReal_pos ((hG.bead i hi).banks e).1.ne' ((hG.bead i hi).banks e).2.ne,
      disj := fun i hi j hj h => ends_apart hG hi hj _ h, dense := fun a b ha hab => dense_of_null (null_ends hG) ha hab,
      circle_jump := S.circle_jump, bead_jump := fun i hi => ?_, only := fun u hu => ?_, circle_inj := S.circle_inj,
      bead_inj := fun i hi j hj h => S.bead_inj i j hi hj (by rw [hg i hi, hg j hj]; exact h),
      apart := fun v hv i hi => by rw [← hg i hi]; exact S.disjoint v hv i hi, bead_min := fun i hi w hw => ?_, removed := fun u => ?_,
      circle_pass := S.circle_pass, bead_pass := fun i hi => ?_, sumd := fun s T h => ?_, osc := ho }
  · have h1 := (S.bead_jump i hi).1
    rw [hp i hi, hg i hi] at h1; exact h1
  · rcases S.only u hu.ne with h | ⟨i, hi, h⟩
    · exact .inl h
    · exact .inr ⟨i, hi, by rw [← hg i hi]; exact h⟩
  · rw [← hg i hi] at hw ⊢; exact S34J1.before_bead S hi hw
  · have h1 := hasSum_subtype_iff_indicator (f := fun i => bankD γ e (fieldAt ch i))
      (s := {i | (ch i).isSome ∧ Lev.lineTime F.path (gluedEnd γ e ch i) ≤ u}) |>.1 (S.removed u)
    have h2 : {i | i ∈ beadSet ch ∧ Lev.lineTime F.path (highEnd γ ch e.opp i) ≤ u} =
        {i | (ch i).isSome ∧ Lev.lineTime F.path (gluedEnd γ e ch i) ≤ u} := by
      ext i; exact and_congr_right fun hi => by rw [hg i hi]
    rw [h2]; exact h1
  · have h1 := S.bead_pass i hi
    rw [hp i hi, hg i hi] at h1
    filter_upwards [h1] with z hz
    rw [← hz]; congr 1; ring
  · exact (hs s T h).congr_fun fun r => (gapLen_eq _ _ _).symm

/-! ## The contour points -/

/-- The chosen charts of the disks have the sizes of the jumps as perimeters. -/
def Sizes (F : Forest γ s) : Prop := ∀ v ∈ Lev.jumps F.path, rootLen γ (F.disk v).rep univ = ENNReal.ofReal (Lev.jump F.path v)

theorem root_iff {F : Forest γ s} (hF : Sizes F) {v : ℝ≥0} (hv : v ∈ Lev.jumps F.path) {u : ℝ} (hu : u ∈ Icc 0 (Lev.jump F.path v)) :
    F.onCircle v u = pole ↔ u = 0 ∨ u = Lev.jump F.path v := by
  have hl : 0 < Lev.jump F.path v := hv
  unfold Forest.onCircle bdryPt
  rw [ite_eq_left hv]
  simp only [hF v hv, ENNReal.ofReal_lt_ofReal_iff hl]
  constructor
  · intro h
    split_ifs at h with h1
    · exact absurd h (OnePoint.coe_ne_infty _)
    · by_contra h2
      push Not at h2
      have a := lt_of_le_of_ne hu.1 h2.1.symm
      have b := lt_of_le_of_ne hu.2 h2.2
      refine h1 ?_
      cases s <;> simp only [Side.select, ite_true, reduceCtorEq, ite_false] <;> constructor <;> linarith
  · intro h
    refine ite_eq_right fun h1 => ?_
    cases s <;> simp only [Side.select, ite_true, reduceCtorEq, ite_false] at h1 <;> rcases h with h | h <;> linarith [h1.1, h1.2]

theorem vec_root {F : Forest γ s} (hF : Sizes F) (hc : IsCadlag F.path) (t : ℝ≥0) :
    (F.vec t = fun _ => pole) ↔ ∀ v ∈ Lev.jumps F.path, Lev.height F.path v t = 0 ∨ Lev.height F.path v t = Lev.jump F.path v := by
  constructor
  · intro h v hv
    exact (root_iff hF hv (S33J1.height_mem hc hv)).1 (congrFun h v)
  · intro h
    funext v
    by_cases hv : v ∈ Lev.jumps F.path
    · exact (root_iff hF hv (S33J1.height_mem hc hv)).2 (h v hv)
    · exact ite_eq_right hv

theorem on_bank (hi : (ch i).isSome) (s : Side) (y : ℝ) : onBank γ ch s y = (0, bankVec γ ch s y) :=
  ite_eq_right fun h => by rw [h i] at hi; exact absurd hi (by simp)

theorem dist_iff {x : ℝ≥0 → ℝ} (hc : Lev.IsLooptreeCore x) : Lev.contour x t = Lev.contour x t' ↔ Lev.loopDist x t t' = 0 := by
  refine (SeparationQuotient.mk_eq_mk (X := Lev.LoopTime x)).trans (Metric.inseparable_iff.trans ?_)
  show (if Lev.IsLoopDist (Lev.loopDist x) then Lev.loopDist x t t' else 0) = 0 ↔ _
  rw [ite_eq_left hc.pseudo]

/-- **The contour of one forest over the chain.** -/
theorem contour_eq {F : Forest γ s} (hG : GoodExt γ s ch) (hF : Lev.IsGoodPath F.path) (hc : Lev.IsLooptreeCore F.path) (hS : S29N2.Same F) (t t' : ℝ≥0) :
    contourPt γ ch F t = contourPt γ ch F t' ↔ Lev.loopDist F.path t t' = 0 := by
  rw [← dist_iff hc, ← hS t t']
  obtain ⟨i, hi, -⟩ := dense_of_null (null_ends hG) le_rfl one_pos
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → bankVec γ ch s.opp a ≠ bankVec γ ch s.opp b := fun a b ha hab => by
    obtain ⟨k, hk, k1, k2⟩ := dense_of_null (null_ends hG) ha hab
    exact vec_inj hG hk hab k1 k2
  unfold contourPt
  simp only [on_bank hi, S33J1.bank_bare, Prod.mk.injEq, true_and]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases lt_trichotomy (Lev.lineCoord F.path t) (Lev.lineCoord F.path t') with h1 | h1 | h1
  · exact absurd h (key _ _ (coord_nonneg hF t) h1)
  · exact h1
  · exact absurd h.symm (key _ _ (coord_nonneg hF t') h1)

theorem opp_ne (e : Side) : e ≠ e.opp := by cases e <;> simp [Side.opp]

/-- **The contours of the two forests meet in the pinches.** -/
theorem cross_eq {F : Forest γ e} {L : Forest γ e.opp} (hG : GoodExt γ e ch) (hF : Lev.IsGoodPath F.path) (hL : Lev.IsGoodPath L.path)
    (sF : Sizes F) (sL : Sizes L) (t r : ℝ≥0) :
    contourPt γ ch F t = contourPt γ ch L r ↔
      ((∀ v ∈ Lev.jumps F.path, Lev.height F.path v t = 0 ∨ Lev.height F.path v t = Lev.jump F.path v) ∧
        ∀ i ∈ beadSet ch, (Lev.lineCoord F.path t ≤ lowEnd γ ch e.opp i ∧ Lev.lineCoord L.path r ≤ lowEnd γ ch e.opp.opp i) ∨
          (highEnd γ ch e.opp i ≤ Lev.lineCoord F.path t ∧ highEnd γ ch e.opp.opp i ≤ Lev.lineCoord L.path r)) ∧
        ∀ v ∈ Lev.jumps L.path, Lev.height L.path v r = 0 ∨ Lev.height L.path v r = Lev.jump L.path v := by
  obtain ⟨i, hi, -⟩ := dense_of_null (null_ends hG) le_rfl one_pos
  rw [← vec_root sF hF.cadlag, ← vec_root sL hL.cadlag]
  unfold contourPt
  simp only [on_bank hi, Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have a := congrFun h2 e
    have b := congrFun h2 e.opp
    rw [Function.update_self, Function.update_of_ne (opp_ne e)] at a
    rw [Function.update_self, Function.update_of_ne (opp_ne e).symm] at b
    exact ⟨⟨a, fun k hk => vec_opp hG hk (congrFun h1 k)⟩, b.symm⟩
  · rintro ⟨⟨a, h1⟩, b⟩
    refine ⟨funext fun k => ?_, by rw [a, b]; simp⟩
    by_cases hk : (ch k).isSome
    · rcases h1 k hk with ⟨c, c'⟩ | ⟨c, c'⟩
      · rw [vec_low hG hk c, vec_low hG hk c']
      · rw [vec_high hG hk c, vec_high hG hk c']
    · unfold bankVec; rw [ite_eq_right hk, ite_eq_right hk]

end MoT.S35S2
