import MoT.S27F6B

/-!
# Piece 27.F6, part E: continua from a point to the line and to a circle (deterministic)

`descent x t m`: the points of the first passages after `t` of the levels from `x_t` down to `m`. The parametrization by the level is
1-Lipschitz. To the line and to a circle in progress one descends from `t`; to the root of another circle `r` one descends from `t` and goes up the
descent which starts at `τ_r(0)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Classical

namespace MoT.S27F6

open MoT.Lev

variable {x : ℝ≥0 → ℝ} {a r s t v : ℝ≥0} {m y : ℝ}

def descent (x : ℝ≥0 → ℝ) (t : ℝ≥0) (m : ℝ) : Set (Looptree x) := (fun y => contour x (pass x t y)) '' Icc m (x t)

theorem descent_step (hx : IsGoodPath x) {y' : ℝ} (h : y' ≤ y) (hy : y ≤ x t) :
    dist (contour x (pass x t y)) (contour x (pass x t y')) ≤ y - y' := by
  rcases (pass_anti hx h (t := t)).eq_or_lt with h1 | h1
  · rw [h1, dist_self]; linarith
  · have h2 : y' ≤ infOn x (pass x t y) (pass x t y') := le_inf h1.le fun u hu hu' => by
      rcases hu'.eq_or_lt with rfl | h3
      · exact (pass_value hx (h.trans hy)).ge
      · exact before_pass ((le_pass hx t y).trans hu) h3
    have h3 := est hx h1
    have h4 := left_le_self hx (pass x t y')
    rw [pass_value hx (h.trans hy)] at h4
    rw [pass_value hx hy] at h3
    rw [dist_eq hx]
    linarith

theorem descent_cont (hx : IsGoodPath x) (t : ℝ≥0) (m : ℝ) : ContinuousOn (fun y => contour x (pass x t y)) (Icc m (x t)) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun y hy y' hy' => ?_).continuousOn
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total y y' with h | h
  · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact descent_step hx h hy'.2
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact descent_step hx h hy.2

theorem descent_compact (hx : IsGoodPath x) (t : ℝ≥0) (m : ℝ) : IsCompact (descent x t m) :=
  isCompact_Icc.image_of_continuousOn (descent_cont hx t m)

theorem descent_conn (hx : IsGoodPath x) (h : m ≤ x t) : IsConnected (descent x t m) :=
  (isConnected_Icc h).image _ (descent_cont hx t m)

theorem descent_top (hx : IsGoodPath x) (t : ℝ≥0) : contour x (pass x t (x t)) = contour x t := by
  rcases (le_pass hx t (x t)).eq_or_lt with h | h
  · rw [← h]
  · symm
    rw [← dist_eq_zero]
    refine le_antisymm ?_ dist_nonneg
    have h1 := est hx h
    rw [pass_left hx le_rfl h, pass_inf hx le_rfl] at h1
    rw [dist_eq hx]; linarith

theorem start_mem (hx : IsGoodPath x) (h : m ≤ x t) : contour x t ∈ descent x t m := ⟨x t, ⟨h, le_rfl⟩, descent_top hx t⟩

/-! ## To the line -/

open scoped MeasureTheory ProbabilityTheory ENNReal Real in
theorem join_line : ∀ {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (t : ℝ≥0),
    ∃ C : Set (Looptree x), IsCompact C ∧ IsConnected C ∧ contour x t ∈ C ∧
      C ∩ linePt x '' Ici 0 = {linePt x (lineCoord x t)} := by
  intro x hx t
  have h0 : 0 ≤ lineCoord x t := by
    have := inf_le hx (le_rfl : (0 : ℝ≥0) ≤ 0) (zero_le : 0 ≤ t)
    rw [hx.zero] at this; exact neg_nonneg.2 this
  have h1 : infOn x 0 t ≤ x t := inf_le hx zero_le le_rfl
  refine ⟨descent x t (infOn x 0 t), descent_compact hx _ _, descent_conn hx h1, start_mem hx h1, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨y, hy, rfl⟩, z, hz, he⟩
    have h2 : lineCoord x (pass x t y) = lineCoord x t := by
      unfold lineCoord
      rw [inf_split hx zero_le (le_pass hx t y), pass_inf hx hy.2, min_eq_left hy.1]
    have h3 := ((contour_eq hx).1 he).1
    rw [(MoT.Pf.S27_F5.f5_at_lineTime hx z hz).1] at h3
    show contour x (pass x t y) = _
    rw [← h2, ← h3]; exact he.symm
  · rintro _ rfl
    refine ⟨⟨infOn x 0 t, ⟨le_rfl, h1⟩, ?_⟩, mem_image_of_mem _ h0⟩
    show contour x (pass x t (infOn x 0 t)) = _
    rw [linePt, lineTime_eq, lineCoord, neg_neg, pass_congr zero_le fun u _ hu => inf_le hx zero_le hu.le]

/-! ## To a circle -/

theorem level (hx : IsGoodPath x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) :
    r ≤ circleTime x r u ∧ x (circleTime x r u) = Function.leftLim x r + u ∧ Function.leftLim x r ≤ Function.leftLim x (circleTime x r u) ∧
      circleTime x r u ≤ circleTime x r 0 := by
  have h1 : r ≤ circleTime x r u := le_pass hx r _
  refine ⟨h1, pass_value hx (by linarith [hu.2, self_eq (x := x) r]), ?_, pass_anti hx (by linarith [hu.1])⟩
  rcases h1.eq_or_lt with h2 | h2
  · rw [← h2]
  · exact le_left hx h2 fun w hw hw' => by linarith [before_pass (y := Function.leftLim x r + u) hw hw', hu.1]

/-- After `τ_r(0)` the contour can meet the circle of `r` only at its root. -/
theorem late (hx : IsGoodPath x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) (hv : circleTime x r 0 ≤ v)
    (h : contour x v = circlePt x r u) : contour x v = circlePt x r 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := level hx hu
  have h5 := (level hx ⟨le_rfl, hu.1.trans hu.2⟩).2.1
  rw [add_zero] at h5
  rcases hv.eq_or_lt with h6 | h6
  · rw [← h6]; rfl
  · obtain ⟨h7, h8⟩ := (MoT.Pf.S27_F5.f5_zero hx (h4.trans_lt h6)).1 ((contour_eq_iff hx).1 h.symm)
    have h9 := inf_le hx h4 hv
    have h10 := inf_mono hx h4 hv le_rfl
    have h11 := est hx h6
    symm
    rw [circlePt, ← dist_eq_zero]
    refine le_antisymm ?_ dist_nonneg
    rw [dist_eq hx]
    linarith

/-- Before `r` the contour does not meet the circle of `r`. -/
theorem early (hx : IsGoodPath x) (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) (hv : v < r) : contour x v ≠ circlePt x r u := fun h => by
  obtain ⟨h1, -, h3, -⟩ := level hx hu
  obtain ⟨h7, h8⟩ := (MoT.Pf.S27_F5.f5_zero hx (hv.trans_le h1)).1 ((contour_eq_iff hx).1 h)
  have h9 : infOn x v (circleTime x r u) ≤ sInf (x '' Ico v r) := by
    refine le_csInf ⟨x v, mem_image_of_mem x ⟨le_rfl, hv⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact inf_le hx hw.1 (hw.2.le.trans h1)
  linarith [hx.strict r hr v hv]

/-- Down from `t`, then up to the root of the circle of `r`. -/
theorem join_root (hx : IsGoodPath x) (hr : r ∈ jumps x) (h0 : height x r t = 0) (h1 : m ≤ x t) (h2 : m ≤ Function.leftLim x r)
    (h3 : pass x t m = pass x (circleTime x r 0) m) (h4 : ∀ y ≤ x t, pass x t y < r ∨ circleTime x r 0 ≤ pass x t y) :
    ∃ C : Set (Looptree x), IsCompact C ∧ IsConnected C ∧ contour x t ∈ C ∧
      C ∩ circlePt x r '' Icc 0 (jump x r) = {circlePt x r (height x r t)} := by
  have h00 : (0 : ℝ) ∈ Icc 0 (jump x r) := ⟨le_rfl, hx.up r⟩
  have h5 : x (circleTime x r 0) = Function.leftLim x r := by rw [(level hx h00).2.1, add_zero]
  have h6 : m ≤ x (circleTime x r 0) := by rw [h5]; exact h2
  refine ⟨descent x t m ∪ descent x (circleTime x r 0) m, (descent_compact hx _ _).union (descent_compact hx _ _),
    IsConnected.union ⟨contour x (pass x t m), ⟨m, ⟨le_rfl, h1⟩, rfl⟩, m, ⟨le_rfl, h6⟩, by simp only [h3]⟩ (descent_conn hx h1) (descent_conn hx h6),
    Or.inl (start_mem hx h1), ?_⟩
  rw [h0]
  apply Subset.antisymm
  · rintro _ ⟨h | h, u, hu, he⟩
    · obtain ⟨y, hy, rfl⟩ := h
      rcases h4 y hy.2 with h7 | h7
      · exact absurd he.symm (early hx hr hu h7)
      · exact late hx hu h7 he.symm
    · obtain ⟨y, hy, rfl⟩ := h
      exact late hx hu (le_pass hx _ _) he.symm
  · rintro _ rfl
    exact ⟨Or.inr (start_mem hx h6), mem_image_of_mem _ h00⟩

open scoped MeasureTheory ProbabilityTheory ENNReal Real in
theorem join_circle : ∀ {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) (t : ℝ≥0),
    ∃ C : Set (Looptree x), IsCompact C ∧ IsConnected C ∧ contour x t ∈ C ∧
      C ∩ circlePt x r '' Icc 0 (jump x r) = {circlePt x r (height x r t)} := by
  intro x hx r hr t
  have h00 : (0 : ℝ) ∈ Icc 0 (jump x r) := ⟨le_rfl, hx.up r⟩
  obtain ⟨g1, g2, -, -⟩ := level hx h00
  rw [add_zero] at g2
  rcases lt_or_ge t r with h | h
  · refine join_root hx hr (height_before h) (inf_le hx le_rfl h.le) (inf_le_left hx h) (pass_congr (h.le.trans g1) fun u hu hu' => ?_) fun y hy => ?_
    · rcases le_total u r with h1 | h1
      · exact inf_le hx hu h1
      · have := before_pass (y := Function.leftLim x r + 0) h1 hu'
        linarith [inf_le_left hx h]
    · rcases lt_or_ge (pass x t y) r with h1 | h1
      · exact Or.inl h1
      · right
        have h2 : y ≤ Function.leftLim x r := le_left hx h fun u hu hu' => before_pass hu (hu'.trans_le h1)
        exact le_csInf (pass_nonempty hx t y) fun u hu => pass_le (h1.trans (pass_le hu.1 hu.2)) (by linarith [hu.2])
  · rcases le_or_gt (Function.leftLim x r) (infOn x r t) with h1 | h1
    · have h2 : infOn x r t ≤ x t := inf_le hx h le_rfl
      have h3 : Function.leftLim x r + height x r t = infOn x r t := by rw [height_after h, max_eq_left (by linarith)]; ring
      refine ⟨descent x t (infOn x r t), descent_compact hx _ _, descent_conn hx h2, start_mem hx h2, ?_⟩
      apply Subset.antisymm
      · rintro _ ⟨⟨y, hy, rfl⟩, u, hu, he⟩
        have h4 : height x r (pass x t y) = height x r t := by
          rw [height_after h, height_after (h.trans (le_pass hx t y)), inf_split hx h (le_pass hx t y), pass_inf hx hy.2, min_eq_left hy.1]
        have h5 := ((contour_eq hx).1 he).2 r hr
        rw [(MoT.Pf.S27_F5.f5_at_circleTime hx hr hu).1, h4] at h5
        show contour x (pass x t y) = _
        refine he.symm.trans ((contour_eq hx).2 ?_)
        obtain ⟨a1, a2, a3, a4⟩ := MoT.Pf.S27_F5.f5_at_circleTime hx hr hu
        obtain ⟨b1, b2, b3, b4⟩ := MoT.Pf.S27_F5.f5_at_circleTime hx hr (height_mem hx r t)
        refine ⟨a2.trans b2.symm, fun q hq => ?_⟩
        rcases lt_trichotomy q r with h6 | rfl | h6
        · rw [a3 q hq h6, b3 q hq h6, cd_self (hx.up q)]
        · rw [a1, b1]; exact h5
        · rw [a4 q hq h6, b4 q hq h6, cd_self (hx.up q)]
      · rintro _ rfl
        refine ⟨⟨infOn x r t, ⟨le_rfl, h2⟩, ?_⟩, mem_image_of_mem _ (height_mem hx r t)⟩
        show contour x (pass x t (infOn x r t)) = _
        rw [circlePt, circleTime_eq, h3, pass_congr h fun u hu hu' => inf_le hx hu hu'.le]
    · have h2 : circleTime x r 0 ≤ t := by
        by_contra h2
        refine h1.not_ge (le_inf h fun u hu hu' => ?_)
        have := before_pass (y := Function.leftLim x r + 0) hu (hu'.trans_lt (not_le.1 h2))
        linarith
      refine join_root hx hr (height_zero h1.le) (inf_le hx h2 le_rfl) ((inf_le hx le_rfl h2).trans_eq g2) ?_ fun y _ => Or.inr (h2.trans (le_pass hx t y))
      exact (pass_congr h2 fun u hu hu' => inf_le hx hu hu'.le).symm

end MoT.S27F6
