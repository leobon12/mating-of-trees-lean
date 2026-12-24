import MoT.S27F6B

/-!
# Piece 27.F6, part D: circles are disjoint from each other and from the line; the projections are locally constant (deterministic)

* `between`: at a jump `r` some circle that starts in `(a,r)` is in progress, strictly inside.
* `line_step`, `circle_step`: two points with different projections are at least as far from each other as the first one is from its
  projection. So the projections are locally constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Classical

namespace MoT.S27F6

open MoT.Lev

variable {x : ℝ≥0 → ℝ} {a r s t t' : ℝ≥0} {y : ℝ}

/-! ## Disjointness -/

theorem inf_lt_left (hx : IsGoodPath x) (hr : r ∈ jumps x) (h : a < r) : infOn x a r < Function.leftLim x r :=
  (csInf_le_csInf (bdd hx a r) ((nonempty_Ico.2 h).image x) (image_mono Ico_subset_Icc_self)).trans_lt (hx.strict r hr a h)

theorem between (hx : IsGoodPath x) (hr : r ∈ jumps x) (h : a < r) :
    ∃ q ∈ jumps x, a < q ∧ q < r ∧ 0 < height x q r ∧ height x q r < jump x q := by
  by_contra hne
  push Not at hne
  have h0 : ∀ q ∈ jumps x, a < q → q < r → height x q r = 0 := fun q hq h1 h2 => by
    by_contra h3
    exact (height_lt hx hq h2.ne).not_ge (hne q hq h1 h2 (lt_of_le_of_ne (height_nonneg _ _ _) (Ne.symm h3)))
  have h1 := MoT.Pf.S27_F5.f5_vertical_left hx r
  have h2 : (fun q : jumps x => if (q : ℝ≥0) < r then height x q r else 0) =
      fun q : jumps x => if 0 < (q : ℝ≥0) ∧ (q : ℝ≥0) ≤ a then height x q r else 0 := by
    funext q
    have hq := jump_pos_time q.2
    rcases le_or_gt (q : ℝ≥0) a with h3 | h3
    · rw [ite_eq_left (h3.trans_lt h), ite_eq_left ⟨hq, h3⟩]
    · rw [ite_eq_right (fun h4 => h4.2.not_gt h3 : ¬(0 < (q : ℝ≥0) ∧ (q : ℝ≥0) ≤ a))]
      split_ifs with h4
      · exact h0 q q.2 h3 h4
      · rfl
  rw [h2] at h1
  have h3 := tsum_part_le hx (t := r) (M := infOn x a r) 0 (fun q => 0 < q ∧ q ≤ a) (fun q hq => ⟨hq.1, hq.2.trans h.le⟩) fun c hc => by
    rcases hc with rfl | hc
    · exact inf_mono hx zero_le h.le le_rfl
    · exact inf_mono hx hc.2 h.le le_rfl
  rw [h1.tsum_eq] at h3
  linarith [inf_lt_left hx hr h]

theorem cd_inside {l u : ℝ} (h0 : 0 < u) (h1 : u < l) : circDist l u 0 ≠ 0 := fun h => by
  rcases (cd_zero ⟨h0.le, h1.le⟩ ⟨le_rfl, h0.le.trans h1.le⟩).1 h with h | h | h
  · linarith
  · linarith [h.1]
  · linarith [h.1]

theorem circle_circle (hx : IsGoodPath x) (hr : r ∈ jumps x) (ha : a ∈ jumps x) (h : a < r) {u v : ℝ} (hu : u ∈ Icc 0 (jump x r))
    (hv : v ∈ Icc 0 (jump x a)) : circlePt x r u ≠ circlePt x a v := fun he => by
  obtain ⟨q, hq, h1, h2, h3, h4⟩ := between hx hr h
  have h5 := ((contour_eq hx).1 he).2 q hq
  rw [(MoT.Pf.S27_F5.f5_at_circleTime hx hr hu).2.2.1 q hq h2, (MoT.Pf.S27_F5.f5_at_circleTime hx ha hv).2.2.2 q hq h1] at h5
  exact cd_inside h3 h4 h5

theorem circle_line (hx : IsGoodPath x) (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) (hy : 0 ≤ y) :
    circlePt x r u ≠ linePt x y := fun he => by
  obtain ⟨q, hq, h1, h2, h3, h4⟩ := between hx hr (jump_pos_time hr)
  have h5 := ((contour_eq hx).1 he).2 q hq
  rw [(MoT.Pf.S27_F5.f5_at_circleTime hx hr hu).2.2.1 q hq h2, (MoT.Pf.S27_F5.f5_at_lineTime hx y hy).2 q hq] at h5
  exact cd_inside h3 h4 h5

theorem disjoint (hx : IsGoodPath x) (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) :
    (∀ r' ∈ jumps x, r' ≠ r → ∀ u' ∈ Icc 0 (jump x r'), circlePt x r u ≠ circlePt x r' u') ∧
      ∀ y, 0 ≤ y → circlePt x r u ≠ linePt x y := by
  refine ⟨fun r' hr' hne u' hu' => ?_, fun y hy => circle_line hx hr hu hy⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact circle_circle hx hr hr' h hu hu'
  · exact (circle_circle hx hr' hr h hu' hu).symm

/-! ## The projections are locally constant -/

theorem lineCoord_nonneg (hx : IsGoodPath x) (t : ℝ≥0) : 0 ≤ lineCoord x t := by
  have := inf_le hx (le_rfl : (0 : ℝ≥0) ≤ 0) (zero_le : 0 ≤ t)
  rw [hx.zero] at this
  exact neg_nonneg.2 this

/-- If the infimum from `a` changes between `t` and `t'`, no circle that starts after `a` is in progress at both times. -/
theorem split_zero (hx : IsGoodPath x) (h1 : a ≤ t) (h2 : a ≤ t') (h : infOn x a t ≠ infOn x a t') {q : ℝ≥0} (hq : a < q) :
    height x q t = 0 ∨ height x q t' = 0 := by
  have key : ∀ {t t' : ℝ≥0}, a ≤ t → t ≤ t' → infOn x a t ≠ infOn x a t' → height x q t = 0 ∨ height x q t' = 0 := by
    intro t t' h1 h2 h
    rcases lt_or_ge t q with h3 | h3
    · exact Or.inl (height_before h3)
    · right
      have h4 := inf_split hx h1 h2
      have h5 : infOn x t t' < infOn x a t := by
        by_contra h6
        exact h (by rw [h4, min_eq_left (not_lt.1 h6)])
      refine height_zero ((inf_mono hx h3 h2 le_rfl).trans (h5.le.trans ?_))
      exact le_left hx hq fun u hu hu' => inf_le hx hu (hu'.le.trans h3)
  rcases le_total t t' with h3 | h3
  · exact key h1 h3 h
  · exact (key h2 h3 h.symm).symm

theorem line_step (hx : IsGoodPath x) (h : lineCoord x t' ≠ lineCoord x t) :
    dist (contour x t) (linePt x (lineCoord x t)) ≤ dist (contour x t) (contour x t') := by
  obtain ⟨h1, h2⟩ := MoT.Pf.S27_F5.f5_at_lineTime hx _ (lineCoord_nonneg hx t)
  refine dist_le_of hx (by rw [h1, sub_self, abs_zero]; exact abs_nonneg _) fun q hq => ?_
  rw [h2 q hq]
  rcases split_zero hx (zero_le : 0 ≤ t) (zero_le : 0 ≤ t') (fun he => h (by unfold lineCoord; rw [he])) (jump_pos_time hq) with h3 | h3
  · rw [h3, cd_self (hx.up q)]
    exact cd_nonneg ⟨le_rfl, hx.up q⟩ (height_mem hx _ _)
  · rw [h3]

/-- While the circle of `r` is in progress, the older coordinates stay. -/
theorem inside (hx : IsGoodPath x) (hr : r ∈ jumps x) (h : 0 < height x r t) :
    r ≤ t ∧ lineCoord x t = lineCoord x r ∧ ∀ q, q < r → height x q t = height x q r := by
  have h1 : r ≤ t := not_lt.1 fun h1 => by rw [height_before h1] at h; exact lt_irrefl _ h
  have h2 : Function.leftLim x r < infOn x r t := by
    by_contra h2
    rw [height_zero (not_lt.1 h2)] at h; exact lt_irrefl _ h
  have h3 : ∀ q, q < r → infOn x q t = infOn x q r := fun q hq => by
    rw [inf_split hx hq.le h1, min_eq_left ((inf_le_left hx hq).trans h2.le)]
  exact ⟨h1, by unfold lineCoord; rw [h3 0 (jump_pos_time hr)], fun q hq => by
    rw [height_after hq.le, height_after (hq.le.trans h1), h3 q hq]⟩

theorem circle_step (hx : IsGoodPath x) (hr : r ∈ jumps x) (h : height x r t' ≠ height x r t) :
    dist (contour x t) (circlePt x r (height x r t)) ≤ dist (contour x t) (contour x t') := by
  obtain ⟨h1, h2, h3, h4⟩ := MoT.Pf.S27_F5.f5_at_circleTime hx hr (height_mem hx r t)
  have hin : (lineCoord x t = lineCoord x r ∧ ∀ q, q < r → height x q t = height x q r) ∨
      (lineCoord x t' = lineCoord x r ∧ ∀ q, q < r → height x q t' = height x q r) := by
    rcases (height_nonneg x r t).eq_or_lt with h5 | h5
    · exact Or.inr (inside hx hr (lt_of_le_of_ne (height_nonneg x r t') fun h6 => h (h6.symm.trans h5))).2
    · exact Or.inl (inside hx hr h5).2
  refine dist_le_of hx ?_ fun q hq => ?_
  · rw [h2]
    rcases hin with h5 | h5
    · rw [h5.1, sub_self, abs_zero]; exact abs_nonneg _
    · rw [h5.1]
  · rcases lt_trichotomy q r with h5 | rfl | h5
    · rw [h3 q hq h5]
      rcases hin with h6 | h6
      · rw [h6.2 q h5, cd_self (hx.up q)]; exact cd_nonneg (height_mem hx _ _) (height_mem hx _ _)
      · rw [h6.2 q h5]
    · rw [h1, cd_self (hx.up q)]; exact cd_nonneg (height_mem hx _ _) (height_mem hx _ _)
    · rw [h4 q hq h5]
      have h6 : height x q t = 0 ∨ height x q t' = 0 := by
        rcases lt_or_ge t r with h7 | h7
        · exact Or.inl (height_before (h7.trans h5))
        rcases lt_or_ge t' r with h8 | h8
        · exact Or.inr (height_before (h8.trans h5))
        exact split_zero hx h7 h8 (fun he => h (by rw [height_after h7, height_after h8, he])) h5
      rcases h6 with h6 | h6
      · rw [h6, cd_self (hx.up q)]; exact cd_nonneg ⟨le_rfl, hx.up q⟩ (height_mem hx _ _)
      · rw [h6]

theorem local_of {p : ℝ≥0 → Prop} {t : ℝ≥0} {z₀ : Looptree x} (h0 : contour x t ≠ z₀)
    (h : ∀ t', ¬p t' → dist (contour x t) z₀ ≤ dist (contour x t) (contour x t')) :
    ∀ᶠ z in 𝓝 (contour x t), ∀ t', contour x t' = z → p t' := by
  filter_upwards [Metric.ball_mem_nhds (contour x t) (dist_pos.2 h0)] with z hz t' ht'
  by_contra hp
  subst ht'
  rw [Metric.mem_ball, dist_comm] at hz
  exact (h t' hp).not_gt hz

open scoped MeasureTheory ProbabilityTheory ENNReal Real in
theorem local_line : ∀ {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (t : ℝ≥0) (ht : ∀ y, 0 ≤ y → contour x t ≠ linePt x y),
    ∀ᶠ z in 𝓝 (contour x t), ∀ t', contour x t' = z → lineCoord x t' = lineCoord x t := by
  intro x hx t ht
  exact local_of (p := fun t' => lineCoord x t' = lineCoord x t) (ht _ (lineCoord_nonneg hx t)) fun t' h => line_step hx h

open scoped MeasureTheory ProbabilityTheory ENNReal Real in
theorem local_circle : ∀ {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) (t : ℝ≥0)
    (ht : ∀ u ∈ Icc 0 (jump x r), contour x t ≠ circlePt x r u),
    ∀ᶠ z in 𝓝 (contour x t), ∀ t', contour x t' = z →
      modLen (jump x r) (height x r t') = modLen (jump x r) (height x r t) := by
  intro x hx r hr t ht
  exact local_of (p := fun t' => modLen (jump x r) (height x r t') = modLen (jump x r) (height x r t)) (ht _ (height_mem hx r t))
    fun t' h => circle_step hx hr fun he => h (by rw [he])

end MoT.S27F6
