import MoT.S27F6B
import MoT.Pf.S27_F1a

/-!
# Piece 27.F6, part C: the looptree of a good path is a proper metric space with a proper contour (Lemma 27.1 without geodesics)

`core` is `IsGoodPath.core`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Classical

namespace MoT.S27F6

open MoT.Lev

variable {x : ℝ≥0 → ℝ} {r s t u : ℝ≥0} {c y : ℝ}

/-! ## Continuity and properness -/

theorem contour_continuous (hx : IsGoodPath x) : Continuous (contour x) := by
  refine Metric.continuous_iff.2 fun t ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := Pf.S27_F1.near hx.cadlag t (show 0 < ε / 4 by linarith)
  refine ⟨δ, hδ, fun q hq => ?_⟩
  rw [NNReal.dist_eq] at hq
  rcases lt_trichotomy q t with h | rfl | h
  · have h1 : Function.leftLim x t - ε / 4 ≤ infOn x q t := le_inf h.le fun u hu hu' => by
      rcases hu'.eq_or_lt with rfl | h'
      · linarith [left_le_self hx u]
      · have := (H u ((abs_sub_comm _ _).trans_lt (lt_of_le_of_lt ?_ hq))).1 h'
        · linarith [(abs_lt.1 this).1]
        · have e1 : (q : ℝ) ≤ u := hu
          have e2 : (u : ℝ) ≤ t := hu'
          rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    have h2 := (abs_lt.1 ((H q hq).1 h)).2
    rw [dist_eq hx]
    linarith [est hx h]
  · rw [dist_self]; exact hε
  · have h1 : x t - ε / 4 ≤ infOn x t q := le_inf h.le fun u hu hu' => by
      have := (H u (lt_of_le_of_lt ?_ hq)).2 hu
      · linarith [(abs_lt.1 this).1]
      · have e1 : (t : ℝ) ≤ u := hu
        have e2 : (u : ℝ) ≤ q := hu'
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have h2 := (abs_lt.1 ((H q hq).2 h.le)).2
    rw [dist_comm, dist_eq hx]
    linarith [est hx h, left_le_self hx q]

/-- A bounded line coordinate bounds the time. -/
theorem time_le (hx : IsGoodPath x) {n : ℝ} (h : lineCoord x t ≤ n) : t ≤ lineTime x n := by
  rw [lineTime_eq]
  by_contra h1
  rw [not_le] at h1
  obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt (pass_nonempty hx 0 (-n)) h1
  have h2 := inf_le hx hu.1 hu'.le
  have h3 := hu.2
  unfold lineCoord at h
  linarith

theorem lineCoord_continuous (hx : IsGoodPath x) : Continuous (lineCoord x) :=
  continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun q => line_le_dist hx q t) (tendsto_iff_dist_tendsto_zero.1 (contour_continuous hx).continuousAt))

theorem compact_stage (hx : IsGoodPath x) (n : ℝ) : IsCompact {t | lineCoord x t ≤ n} := by
  have h1 : IsClosed {t | lineCoord x t ≤ n} := isClosed_le (lineCoord_continuous hx) continuous_const
  have h2 : {t | lineCoord x t ≤ n} ⊆ Icc 0 (lineTime x n) := fun t ht => ⟨zero_le, time_le hx ht⟩
  exact isCompact_Icc.of_isClosed_subset h1 h2

theorem contour_surj : Function.Surjective (contour x) := fun z => Quotient.exists_rep z

theorem ball_sub (hx : IsGoodPath x) (t : ℝ≥0) (R : ℝ) :
    Metric.closedBall (contour x t) R ⊆ contour x '' {u | lineCoord x u ≤ lineCoord x t + R} := by
  intro z hz
  obtain ⟨u, rfl⟩ := contour_surj z
  refine mem_image_of_mem _ (?_ : lineCoord x u ≤ _)
  linarith [(abs_le.1 (line_le_dist hx u t)).2, Metric.mem_closedBall.1 hz]

theorem proper (hx : IsGoodPath x) : ProperSpace (Looptree x) := ⟨fun z R => by
  obtain ⟨t, rfl⟩ := contour_surj z
  exact ((compact_stage hx _).image (contour_continuous hx)).of_isClosed_subset Metric.isClosed_closedBall (ball_sub hx t R)⟩

theorem contour_proper (hx : IsGoodPath x) : Tendsto (contour x) (cocompact ℝ≥0) (cocompact (Looptree x)) := by
  refine ((hasBasis_cocompact).tendsto_right_iff).2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (contour x 0)
  filter_upwards [(compact_stage hx (lineCoord x 0 + R)).compl_mem_cocompact] with t ht h
  exact ht (by linarith [(abs_le.1 (line_le_dist hx t 0)).2, Metric.mem_closedBall.1 (hR h)] : lineCoord x t ≤ _)

/-! ## Lemma 27.1 -/

theorem line_isom (hx : IsGoodPath x) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') : dist (linePt x y) (linePt x y') = |y - y'| := by
  obtain ⟨h1, h2⟩ := MoT.Pf.S27_F5.f5_at_lineTime hx y hy
  obtain ⟨h1', h2'⟩ := MoT.Pf.S27_F5.f5_at_lineTime hx y' hy'
  rw [linePt, linePt, dist_eq hx, loopDist, h1, h1', tsum_congr fun r : jumps x => by rw [h2 r r.2, h2' r r.2, cd_self (hx.up _)], tsum_zero,
    add_zero]

theorem circle_isom (hx : IsGoodPath x) (hr : r ∈ jumps x) {h h' : ℝ} (hh : h ∈ Icc 0 (jump x r)) (hh' : h' ∈ Icc 0 (jump x r)) :
    dist (circlePt x r h) (circlePt x r h') = circDist (jump x r) h h' := by
  obtain ⟨h1, h2, h3, h4⟩ := MoT.Pf.S27_F5.f5_at_circleTime hx hr hh
  obtain ⟨h1', h2', h3', h4'⟩ := MoT.Pf.S27_F5.f5_at_circleTime hx hr hh'
  rw [circlePt, circlePt, dist_eq hx, loopDist, h2, h2', sub_self, abs_zero, zero_add, tsum_eq_single (⟨r, hr⟩ : jumps x)]
  · rw [h1, h1']
  · intro q hq
    rcases lt_or_gt_of_ne (fun h => hq (Subtype.ext h) : (q : ℝ≥0) ≠ r) with h | h
    · rw [h3 q q.2 h, h3' q q.2 h, cd_self (hx.up _)]
    · rw [h4 q q.2 h, h4' q q.2 h, cd_self (hx.up _)]

theorem core (hx : IsGoodPath x) : IsLooptreeCore x where
  vertical := hx.vertical
  finite := summable_cd hx
  pseudo := isLoopDist hx
  cont := by
    have h : (fun q : ℝ≥0 × ℝ≥0 => loopDist x q.1 q.2) = fun q => dist (contour x q.1) (contour x q.2) := funext fun q => (dist_eq hx _ _).symm
    rw [h]
    exact ((contour_continuous hx).comp continuous_fst).dist ((contour_continuous hx).comp continuous_snd)
  zero _ _ h := MoT.Pf.S27_F5.f5_zero hx h
  proper := proper hx
  contour_cont := contour_continuous hx
  contour_proper := contour_proper hx
  line_passage y hy := by
    refine ⟨?_, by rw [lineTime_eq]; exact pass_value hx (by rw [hx.zero]; linarith)⟩
    obtain ⟨u, hu⟩ := pass_nonempty hx 0 (-y)
    exact ⟨u, hu.2⟩
  line_isom _ _ hy hy' := line_isom hx hy hy'
  circle_passage r _ h hh := ⟨pass_nonempty hx r _, by rw [circleTime_eq]; exact pass_value hx (by linarith [hh.2, self_eq (x := x) r])⟩
  circle_isom _ hr _ hh _ hh' := circle_isom hx hr hh hh'

end MoT.S27F6
