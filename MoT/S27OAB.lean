import MoT.S27OAA

/-!
# Piece 27.O1, part B: such a homeomorphism keeps the order of the circles (deterministic)

`Match x x' Θ E`: `Θ` maps the looptree of `x` to that of `x'`, the initial point to the initial point, the circle of `r` onto the circle of `E r`, and
keeps the direction of the circles. `Stack x`: of two jumps `r < t` with the same line coordinate and `t` not on the circle of `r`, there is a
circle which contains both, `t` strictly lower. Then `E` is increasing (`Match.order`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Classical

namespace MoT.S27OA

open MoT.Lev MoT.S27F6

variable {x x' : ℝ≥0 → ℝ} {r t a : ℝ≥0} {u u' : ℝ} {E : ℝ≥0 → ℝ≥0} {Θ : Looptree x ≃ₜ Looptree x'}

/-- `Θ` keeps the initial point and carries the circle of `r` onto the circle of `E r`. -/
structure Pre (x x' : ℝ≥0 → ℝ) (Θ : Looptree x ≃ₜ Looptree x') (E : ℝ≥0 → ℝ≥0) : Prop where
  start : Θ (contour x 0) = contour x' 0
  bij : BijOn E (jumps x) (jumps x')
  circ : ∀ r ∈ jumps x, Θ '' circ x r = circ x' (E r)

/-- It also keeps the direction of the circles. -/
structure Match (x x' : ℝ≥0 → ℝ) (Θ : Looptree x ≃ₜ Looptree x') (E : ℝ≥0 → ℝ≥0) : Prop extends Pre x x' Θ E where
  dir : ∀ a ∈ jumps x, ∀ u u', 0 < u → u < u' → u' < jump x a → ∀ w ∈ Icc 0 (jump x' (E a)), ∀ w' ∈ Icc 0 (jump x' (E a)),
    Θ (circlePt x a u) = circlePt x' (E a) w → Θ (circlePt x a u') = circlePt x' (E a) w' → w < w'

/-- The stack property. -/
def Stack (x : ℝ≥0 → ℝ) : Prop := ∀ r ∈ jumps x, ∀ t ∈ jumps x, r < t →
  lineCoord x r < lineCoord x t ∨ 0 < height x r t ∨ ∃ a ∈ jumps x, a < r ∧ 0 < height x a t ∧ height x a t < height x a r

theorem Pre.proj (M : Pre x x' Θ E) (hx : IsGoodPath x) (hx' : IsGoodPath x') (hr : r ∈ jumps x) (z : Looptree x) :
    prC x' (E r) (Θ z) = Θ (prC x r z) :=
  (prC_retr hx hr).equi (prC_retr hx' (M.bij.mapsTo hr)) Θ (M.circ r hr) z

theorem Pre.root (M : Pre x x' Θ E) (hx : IsGoodPath x) (hx' : IsGoodPath x') (hr : r ∈ jumps x) :
    Θ (circlePt x r 0) = circlePt x' (E r) 0 := by
  have h := M.proj hx hx' hr (contour x 0)
  rw [M.start, prC_contour hx hr, prC_contour hx' (M.bij.mapsTo hr), height_zero_time hr, height_zero_time (M.bij.mapsTo hr)] at h
  exact h.symm

theorem Pre.point (M : Pre x x' Θ E) (hx : IsGoodPath x) (hx' : IsGoodPath x') (hr : r ∈ jumps x) :
    Θ (contour x r) = contour x' (E r) := by
  rw [root_eq hx hr, M.root hx hx' hr, root_eq hx' (M.bij.mapsTo hr)]

theorem Pre.height (M : Pre x x' Θ E) (hx : IsGoodPath x) (hx' : IsGoodPath x') (ha : a ∈ jumps x) (ht : t ∈ jumps x) :
    Θ (circlePt x a (height x a t)) = circlePt x' (E a) (Lev.height x' (E a) (E t)) := by
  rw [← prC_contour hx ha, ← M.proj hx hx' ha, M.point hx hx' ht, prC_contour hx' (M.bij.mapsTo ha)]

/-- Off the root stays off the root. -/
theorem Pre.height_pos (M : Pre x x' Θ E) (hx : IsGoodPath x) (hx' : IsGoodPath x') (ha : a ∈ jumps x) (ht : t ∈ jumps x) (hat : a ≠ t)
    (h : 0 < Lev.height x a t) : 0 < Lev.height x' (E a) (E t) := by
  refine lt_of_le_of_ne (height_nonneg _ _ _) fun h1 => ?_
  have h2 := M.height hx hx' ha ht
  rw [← h1, ← M.root hx hx' ha] at h2
  have h3 := (circlePt_eq hx ha (height_mem hx a t) ⟨le_rfl, hx.up a⟩).1 (Θ.injective h2)
  exact cd_inside h (height_lt hx ha hat) h3

/-! ## The line -/

theorem Pre.lines (M : Pre x x' Θ E) (hx : IsGoodPath x) (hx' : IsGoodPath x') : Θ '' S27OA.line x = S27OA.line x' := by
  have key : ∀ z, Θ z ∈ S27OA.line x' ↔ z ∈ S27OA.line x := fun z => by
    rw [mem_line hx, mem_line hx']
    constructor
    · intro h r hr
      have := h (E r) (M.bij.mapsTo hr)
      rw [M.proj hx hx' hr, ← M.root hx hx' hr] at this
      exact Θ.injective this
    · intro h r' hr'
      obtain ⟨r, hr, rfl⟩ := M.bij.surjOn hr'
      rw [M.proj hx hx' hr, h r hr, M.root hx hx' hr]
  ext w
  obtain ⟨z, rfl⟩ := Θ.surjective w
  rw [key, Θ.injective.mem_set_image]

theorem Pre.coord (M : Pre x x' Θ E) (hx : IsGoodPath x) (hx' : IsGoodPath x') (hr : r ∈ jumps x) (ht : t ∈ jumps x)
    (h : lineCoord x r < lineCoord x t) : lineCoord x' (E r) < lineCoord x' (E t) := by
  set g : ℝ → ℝ := fun y => lineCoord x' (tm (Θ (linePt x y))) with hg
  have h1 : ∀ y, 0 ≤ y → Θ (linePt x y) = linePt x' (g y) := fun y hy => by
    have : Θ (linePt x y) ∈ S27OA.line x' := M.lines hx hx' ▸ mem_image_of_mem Θ ⟨y, hy, rfl⟩
    exact ((prL_retr hx').fix _ this).symm
  have hc : ContinuousOn g (Icc 0 (lineCoord x t)) := by
    have c1 : Continuous fun z : Looptree x' => lineCoord x' (tm z) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun z w => ?_).continuous
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      simpa only [contour_tm] using line_le_dist hx' (tm z) (tm w)
    have c2 : ContinuousOn (linePt x) (Icc 0 (lineCoord x t)) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun y hy y' hy' => ?_).continuousOn
      rw [(core hx).line_isom y y' hy.1 hy'.1, NNReal.coe_one, one_mul, Real.dist_eq]
    exact (c1.comp Θ.continuous).comp_continuousOn c2
  have hi : InjOn g (Icc 0 (lineCoord x t)) := fun y hy y' hy' he => by
    have h2 := h1 y hy.1
    rw [he, ← h1 y' hy'.1] at h2
    exact (linePt_eq hx hy.1 hy'.1).1 (Θ.injective h2)
  have g0 : g 0 = 0 := by
    have h2 := h1 0 le_rfl
    rw [line_start hx, M.start, ← line_start hx'] at h2
    exact ((linePt_eq hx' le_rfl (coord_nonneg hx' _)).1 h2).symm
  have hv : ∀ s ∈ jumps x, g (lineCoord x s) = lineCoord x' (E s) := fun s hs => by
    have h2 := (prL_retr hx).equi (prL_retr hx') Θ (M.lines hx hx') (contour x s)
    rw [M.point hx hx' hs, prL_contour hx, prL_contour hx', h1 _ (coord_nonneg hx s)] at h2
    exact ((linePt_eq hx' (coord_nonneg hx' _) (coord_nonneg hx' _)).1 h2).symm
  have hr0 := coord_nonneg hx r
  have ht0 := coord_nonneg hx t
  rw [← hv r hr, ← hv t ht]
  rcases hc.strictMonoOn_of_injOn_Icc' ht0 hi with hm | hm
  · exact hm ⟨hr0, h.le⟩ ⟨ht0, le_rfl⟩ h
  · have := hm ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ (hr0.trans_lt h)
    rw [g0] at this
    exact absurd (coord_nonneg hx' _) (not_le.2 this)

/-! ## The order -/

theorem Match.order (M : Match x x' Θ E) (hx : IsGoodPath x) (hx' : IsGoodPath x') (hS : Stack x) (hr : r ∈ jumps x) (ht : t ∈ jumps x)
    (hrt : r < t) : E r < E t := by
  by_contra hn
  have hne : E r ≠ E t := fun h => hrt.ne (M.bij.injOn hr ht h)
  have hlt : E t < E r := lt_of_le_of_ne (not_lt.1 hn) hne.symm
  rcases hS r hr t ht hrt with h | h | ⟨a, ha, har, h1, h2⟩
  · have h3 := M.coord hx hx' hr ht h
    have h4 := inf_mono hx' le_rfl (zero_le : 0 ≤ E t) hlt.le
    unfold lineCoord at h3
    linarith
  · have h3 := M.height_pos hx hx' hr ht hrt.ne h
    rw [height_before hlt] at h3
    exact lt_irrefl _ h3
  · have h3 := M.dir a ha _ _ h1 h2 (height_lt hx ha har.ne) _ (height_mem hx' _ _) _ (height_mem hx' _ _) (M.toPre.height hx hx' ha ht) (M.toPre.height hx hx' ha hr)
    have h4 := M.height_pos hx hx' ha ht (har.trans hrt).ne h1
    have h5 : E a ≤ E t := not_lt.1 fun h => by rw [height_before h] at h4; exact lt_irrefl _ h4
    rw [height_after h5, height_after (h5.trans hlt.le)] at h3
    exact (max_le_max_right 0 (sub_le_sub_right (inf_mono hx' le_rfl h5 hlt.le) _)).not_gt h3

end MoT.S27OA
