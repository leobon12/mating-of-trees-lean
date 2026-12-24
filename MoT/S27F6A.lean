import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S17CutData
import IGBlueprint.S76QuantumData
import MoT.LevGoodDef

/-!
# Piece 27.F6, part A: infima, left limits, heights and first passages of a good path (deterministic)

`pass x a y` is the first time after `a` below the level `y`; `lineTime` and `circleTime` are special cases.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace MoT.S27F6

open MoT.Lev

variable {x : ℝ≥0 → ℝ} {r s t u : ℝ≥0} {c y : ℝ}

/-! ## Infima and left limits -/

theorem bdd (hx : IsGoodPath x) (s t : ℝ≥0) : BddBelow (x '' Icc s t) :=
  (isBounded_image_of_isCadlag_of_isCompact hx.cadlag isCompact_Icc).bddBelow

theorem inf_le (hx : IsGoodPath x) (h1 : s ≤ u) (h2 : u ≤ t) : infOn x s t ≤ x u :=
  csInf_le (bdd hx s t) (mem_image_of_mem x ⟨h1, h2⟩)

theorem le_inf (hst : s ≤ t) (h : ∀ u, s ≤ u → u ≤ t → c ≤ x u) : c ≤ infOn x s t := by
  refine le_csInf ⟨x s, mem_image_of_mem x ⟨le_rfl, hst⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu.1 hu.2

theorem inf_self : infOn x t t = x t := by simp [infOn]

theorem inf_mono (hx : IsGoodPath x) (h1 : s ≤ u) (h2 : u ≤ t) {t' : ℝ≥0} (h3 : t ≤ t') : infOn x s t' ≤ infOn x u t :=
  le_inf h2 fun _ hv hv' => inf_le hx (h1.trans hv) (hv'.trans h3)

theorem inf_split (hx : IsGoodPath x) (h1 : s ≤ u) (h2 : u ≤ t) : infOn x s t = min (infOn x s u) (infOn x u t) := by
  refine le_antisymm (le_min (inf_mono hx le_rfl h1 h2) (inf_mono hx h1 h2 le_rfl)) (le_inf (h1.trans h2) fun v hv hv' => ?_)
  rcases le_total v u with h | h
  · exact (min_le_left _ _).trans (inf_le hx hv h)
  · exact (min_le_right _ _).trans (inf_le hx h hv')

theorem left_tend (hx : IsGoodPath x) (t : ℝ≥0) : Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t)) := by
  obtain ⟨l, hl⟩ := hx.cadlag.tendsto_nhdsLT t
  rcases eq_or_ne (𝓝[<] t) ⊥ with h | h
  · simp [h]
  · have : (𝓝[<] t).NeBot := ⟨h⟩
    rwa [leftLim_eq_of_tendsto hl]

theorem right_tend (hx : IsGoodPath x) (t : ℝ≥0) : Tendsto x (𝓝[≥] t) (𝓝 (x t)) :=
  continuousWithinAt_Ioi_iff_Ici.1 (hx.cadlag.isRightContinuous t)

theorem le_left (hx : IsGoodPath x) (h : s < t) (H : ∀ u, s ≤ u → u < t → c ≤ x u) : c ≤ Function.leftLim x t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, h⟩
  refine ge_of_tendsto (left_tend hx t) ?_
  filter_upwards [Ioo_mem_nhdsLT h] with q hq
  exact H q hq.1.le hq.2

theorem inf_le_left (hx : IsGoodPath x) (h : s < t) : infOn x s t ≤ Function.leftLim x t :=
  le_left hx h fun _ hu hu' => inf_le hx hu hu'.le

theorem left_le_self (hx : IsGoodPath x) (t : ℝ≥0) : Function.leftLim x t ≤ x t := sub_nonneg.1 (hx.up t)

theorem left_zero : Function.leftLim x 0 = x 0 := leftLim_eq_of_eq_bot _ (by simp)

theorem jump_pos_time (hr : r ∈ jumps x) : 0 < r := by
  rcases eq_or_ne r 0 with rfl | h
  · have : 0 < jump x 0 := hr
    rw [jump, left_zero, sub_self] at this
    exact absurd this (lt_irrefl _)
  · exact pos_iff_ne_zero.2 h

theorem self_eq (r : ℝ≥0) : x r = Function.leftLim x r + jump x r := by unfold jump; ring

/-! ## Heights -/

theorem height_before (h : t < r) : height x r t = 0 := ite_eq_left h

theorem height_after (h : r ≤ t) : height x r t = max (infOn x r t - Function.leftLim x r) 0 := ite_eq_right h.not_gt

theorem height_nonneg (x : ℝ≥0 → ℝ) (r t : ℝ≥0) : 0 ≤ height x r t := by
  unfold height; split_ifs
  · exact le_rfl
  · exact le_max_right _ _

theorem height_le (hx : IsGoodPath x) (r t : ℝ≥0) : height x r t ≤ jump x r := by
  unfold height; split_ifs with h
  · exact hx.up r
  · exact max_le (sub_le_sub_right (inf_le hx le_rfl (not_lt.1 h)) _) (hx.up r)

theorem height_mem (hx : IsGoodPath x) (r t : ℝ≥0) : height x r t ∈ Icc 0 (jump x r) := ⟨height_nonneg x r t, height_le hx r t⟩

theorem height_self (hx : IsGoodPath x) (r : ℝ≥0) : height x r r = jump x r := by
  rw [height_after le_rfl, inf_self]; exact max_eq_left (hx.up r)

theorem height_lt (hx : IsGoodPath x) (hr : r ∈ jumps x) (h : r ≠ t) : height x r t < jump x r := by
  rcases lt_or_ge t r with h1 | h1
  · rw [height_before h1]; exact hr
  · have h2 := hx.fall r hr (t - r) (tsub_pos_of_lt (lt_of_le_of_ne h1 h))
    rw [add_tsub_cancel_of_le h1] at h2
    rw [height_after h1]
    exact max_lt (sub_lt_sub_right h2 _) hr

theorem height_zero (h : infOn x r t ≤ Function.leftLim x r) : height x r t = 0 := by
  unfold height; split_ifs
  · rfl
  · exact max_eq_right (sub_nonpos.2 h)

/-! ## The distance on a circle -/

section Circ
variable {l a b d : ℝ}

theorem cd_symm (l a b : ℝ) : circDist l a b = circDist l b a := by unfold circDist; rw [abs_sub_comm]

theorem cd_le (l a b : ℝ) : circDist l a b ≤ |a - b| := min_le_left _ _

theorem cd_self (hl : 0 ≤ l) (a : ℝ) : circDist l a a = 0 := by simp [circDist, hl]

theorem cd_nonneg (ha : a ∈ Icc 0 l) (hb : b ∈ Icc 0 l) : 0 ≤ circDist l a b :=
  le_min (abs_nonneg _) (sub_nonneg.2 (abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩))

theorem cd_tri (ha : a ∈ Icc 0 l) (hb : b ∈ Icc 0 l) (hd : d ∈ Icc 0 l) : circDist l a d ≤ circDist l a b + circDist l b d := by
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  obtain ⟨d0, d1⟩ := hd
  unfold circDist
  rcases min_cases |a - b| (l - |a - b|) with h | h <;> rcases min_cases |b - d| (l - |b - d|) with h' | h' <;> rw [h.1, h'.1] <;>
    rcases abs_cases (a - b) with e | e <;> rcases abs_cases (b - d) with e' | e' <;> rcases abs_cases (a - d) with e'' | e'' <;>
    rw [e.1, e'.1, e''.1] <;> rw [min_le_iff] <;> first | (left; linarith) | (right; linarith)

theorem cd_zero (ha : a ∈ Icc 0 l) (hb : b ∈ Icc 0 l) : circDist l a b = 0 ↔ a = b ∨ (a = 0 ∧ b = l) ∨ (a = l ∧ b = 0) := by
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  unfold circDist
  constructor
  · intro h
    rcases min_cases |a - b| (l - |a - b|) with h' | h'
    · left; rw [h'.1] at h; exact sub_eq_zero.1 (abs_eq_zero.1 h)
    · rw [h'.1] at h
      right
      rcases abs_cases (a - b) with e | e
      · right; constructor <;> linarith
      · left; constructor <;> linarith
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [a0.trans a1]
    · simp [abs_of_nonneg a1, a1]
    · simp [abs_of_nonneg b1, b1]

end Circ

/-! ## First passages -/

/-- The first time after `a` below the level `y`. -/
def pass (x : ℝ≥0 → ℝ) (a : ℝ≥0) (y : ℝ) : ℝ≥0 := sInf {u | a ≤ u ∧ x u < y}

theorem lineTime_eq (x : ℝ≥0 → ℝ) (y : ℝ) : lineTime x y = pass x 0 (-y) := by simp [lineTime, pass]

theorem circleTime_eq (x : ℝ≥0 → ℝ) (r : ℝ≥0) (h : ℝ) : circleTime x r h = pass x r (Function.leftLim x r + h) := rfl

theorem pass_nonempty (hx : IsGoodPath x) (a : ℝ≥0) (y : ℝ) : {u | a ≤ u ∧ x u < y}.Nonempty := by
  by_contra h
  refine hx.unbdd ⟨min y (infOn x 0 a), ?_⟩
  rintro _ ⟨u, rfl⟩
  rcases le_total u a with h1 | h1
  · exact (min_le_right _ _).trans (inf_le hx zero_le h1)
  · exact (min_le_left _ _).trans (not_lt.1 fun h2 => h ⟨u, h1, h2⟩)

theorem le_pass (hx : IsGoodPath x) (a : ℝ≥0) (y : ℝ) : a ≤ pass x a y := le_csInf (pass_nonempty hx a y) fun _ h => h.1

theorem pass_le (h1 : t ≤ u) (h2 : x u < y) : pass x t y ≤ u := csInf_le (OrderBot.bddBelow _) ⟨h1, h2⟩

theorem before_pass (h1 : t ≤ u) (h2 : u < pass x t y) : y ≤ x u := not_lt.1 fun h => (pass_le h1 h).not_gt h2

theorem pass_value (hx : IsGoodPath x) (hy : y ≤ x t) : x (pass x t y) = y := by
  set τ := pass x t y with hτ
  have h0 := le_pass hx t y
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 ((right_tend hx τ).eventually (lt_mem_nhds h))
    obtain ⟨u, hu, hub⟩ := exists_lt_of_csInf_lt (pass_nonempty hx t y) (show sInf {u | t ≤ u ∧ x u < y} < b from hb)
    exact lt_asymm hu.2 (hb' ⟨pass_le hu.1 hu.2, hub⟩)
  · rcases h0.eq_or_lt with h | h
    · rw [← hτ] at h; rwa [← h]
    · exact (le_left hx h fun u hu hu' => before_pass hu hu').trans (left_le_self hx _)

theorem pass_inf (hx : IsGoodPath x) (hy : y ≤ x t) : infOn x t (pass x t y) = y := by
  refine le_antisymm ((inf_le hx (le_pass hx t y) le_rfl).trans_eq (pass_value hx hy)) (le_inf (le_pass hx t y) fun u hu hu' => ?_)
  rcases hu'.eq_or_lt with rfl | h
  · exact (pass_value hx hy).ge
  · exact before_pass hu h

theorem pass_left (hx : IsGoodPath x) (hy : y ≤ x t) (h : t < pass x t y) : Function.leftLim x (pass x t y) = y :=
  le_antisymm ((left_le_self hx _).trans_eq (pass_value hx hy)) (le_left hx h fun _ hu hu' => before_pass hu hu')

theorem pass_anti (hx : IsGoodPath x) {y' : ℝ} (h : y' ≤ y) : pass x t y ≤ pass x t y' :=
  csInf_le_csInf (OrderBot.bddBelow _) (pass_nonempty hx t y') fun _ hu => ⟨hu.1, hu.2.trans_le h⟩

/-- Two starting times with no passage between them. -/
theorem pass_congr (hst : s ≤ t) (h : ∀ u, s ≤ u → u < t → y ≤ x u) : pass x s y = pass x t y := by
  unfold pass
  congr 1
  ext u
  exact ⟨fun hu => ⟨not_lt.1 fun h' => (h u hu.1 h').not_gt hu.2, hu.2⟩, fun hu => ⟨hst.trans hu.1, hu.2⟩⟩

end MoT.S27F6
