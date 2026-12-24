import MoT.S27F6A
import MoT.Pf.S27_F5

/-!
# Piece 27.F6, part B: the pseudometric of a good path

`est`: `d(s,t) ≤ x_s + x_{t-} - 2 inf_{[s,t]} x` for `s < t`. Equality of points is equality of all coordinates (`contour_eq`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Classical

namespace MoT.S27F6

open MoT.Lev

variable {x : ℝ≥0 → ℝ} {r s t u : ℝ≥0} {c y : ℝ}

/-! ## The heights at one time are lengths of disjoint intervals -/

theorem sum_le (hx : IsGoodPath x) {M : ℝ} (F : Finset ℝ≥0) : ∀ a : ℝ≥0, (∀ q ∈ F, a < q ∧ q ≤ t) →
    (∀ c, (c = a ∨ c ∈ F) → infOn x c t ≤ M) → ∑ q ∈ F, height x q t ≤ M - infOn x a t := by
  induction F using Finset.induction_on_min with
  | empty => intro a _ hM; simpa using hM a (Or.inl rfl)
  | insert r F hr ih =>
    intro a hF hM
    have hn : r ∉ F := fun h => lt_irrefl _ (hr r h)
    obtain ⟨h1, h2⟩ := hF r (Finset.mem_insert_self _ _)
    have h3 := ih r (fun q hq => ⟨hr q hq, (hF q (Finset.mem_insert_of_mem hq)).2⟩) fun c hc => hM c (Or.inr (by
      rcases hc with rfl | hc
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hc))
    have h4 : infOn x a t ≤ Function.leftLim x r := le_left hx h1 fun u hu hu' => inf_le hx hu (hu'.le.trans h2)
    have h5 : height x r t ≤ infOn x r t - infOn x a t := by
      rw [height_after h2]
      exact max_le (by linarith) (sub_nonneg.2 (inf_mono hx h1.le h2 le_rfl))
    rw [Finset.sum_insert hn]
    linarith

theorem summable_height (hx : IsGoodPath x) (t : ℝ≥0) : Summable fun r : jumps x => height x r t := (hx.vertical t).summable

theorem summable_part (hx : IsGoodPath x) (t : ℝ≥0) (p : ℝ≥0 → Prop) [DecidablePred p] :
    Summable fun r : jumps x => if p r then height x r t else 0 := by
  refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) (summable_height hx t) <;> split_ifs
  · exact height_nonneg _ _ _
  · exact le_rfl
  · exact le_rfl
  · exact height_nonneg _ _ _

theorem tsum_part_le (hx : IsGoodPath x) {M : ℝ} (a : ℝ≥0) (p : ℝ≥0 → Prop) [DecidablePred p] (hp : ∀ q, p q → a < q ∧ q ≤ t)
    (hM : ∀ c, (c = a ∨ p c) → infOn x c t ≤ M) : ∑' r : jumps x, (if p r then height x r t else 0) ≤ M - infOn x a t := by
  refine (summable_part hx t p).tsum_le_of_sum_le fun F => ?_
  rw [← Finset.sum_filter]
  have h := sum_le hx (M := M) (t := t) ((F.filter fun r : jumps x => p r).map (Function.Embedding.subtype _)) a (fun q hq => ?_) fun c hc => ?_
  · rwa [Finset.sum_map] at h
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hq
    exact hp _ (Finset.mem_filter.1 hr).2
  · refine hM c (hc.imp_right fun hc => ?_)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hc
    exact (Finset.mem_filter.1 hr).2

/-! ## The pseudometric -/

theorem summable_cd (hx : IsGoodPath x) (s t : ℝ≥0) : Summable fun r : jumps x => circDist (jump x r) (height x r s) (height x r t) := by
  refine Summable.of_nonneg_of_le (fun r => cd_nonneg (height_mem hx _ _) (height_mem hx _ _)) (fun r => ?_)
    ((summable_height hx s).add (summable_height hx t))
  refine (cd_le _ _ _).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith [height_nonneg x r s, height_nonneg x r t]

theorem line_diff (hx : IsGoodPath x) (h : s ≤ t) : |lineCoord x s - lineCoord x t| = infOn x 0 s - infOn x 0 t := by
  have := inf_mono hx le_rfl (zero_le : 0 ≤ s) h
  unfold lineCoord
  rw [abs_sub_comm, abs_of_nonneg] <;> linarith

theorem est_term (hx : IsGoodPath x) (h : s < t) (r : ℝ≥0) : circDist (jump x r) (height x r s) (height x r t) ≤
    height x r s - (if r < t then height x r t else 0) + 2 * (if s < r ∧ r < t then height x r t else 0) := by
  rcases le_or_gt r s with h1 | h1
  · have h2 : height x r t ≤ height x r s := by
      rw [height_after h1, height_after (h1.trans h.le)]
      exact max_le_max (sub_le_sub_right (inf_mono hx le_rfl h1 h.le) _) le_rfl
    simp only [h1.trans_lt h, h1.not_gt, false_and, ite_true, ite_false]
    refine (cd_le _ _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 h2)]; linarith
  · rw [height_before h1]
    rcases lt_trichotomy r t with h2 | h2 | h2
    · simp only [h1, h2, and_self, ite_true]
      refine (cd_le _ _ _).trans ?_
      rw [zero_sub, abs_neg, abs_of_nonneg (height_nonneg _ _ _)]; linarith
    · subst h2
      simp only [lt_irrefl, and_false, ite_false]
      rw [height_self hx, (cd_zero ⟨le_rfl, hx.up _⟩ ⟨hx.up _, le_rfl⟩).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))]; simp
    · simp only [h2.not_gt, and_false, ite_false]
      rw [height_before h2, cd_self (hx.up _)]; simp

/-- **The estimate of the text.** -/
theorem est (hx : IsGoodPath x) (h : s < t) : loopDist x s t ≤ x s + Function.leftLim x t - 2 * infOn x s t := by
  have h3 := tsum_part_le hx (t := t) (M := Function.leftLim x t) s (fun r => s < r ∧ r < t) (fun q hq => ⟨hq.1, hq.2.le⟩) fun c hc => by
    rcases hc with rfl | hc
    · exact inf_le_left hx h
    · exact inf_le_left hx hc.2
  set T := ∑' r : jumps x, (if s < (r : ℝ≥0) ∧ (r : ℝ≥0) < t then height x r t else 0) with hT
  have s1 : HasSum (fun r : jumps x => if (r : ℝ≥0) < t then height x r t else 0) (Function.leftLim x t - infOn x 0 t) :=
    MoT.Pf.S27_F5.f5_vertical_left hx t
  have s2 : HasSum (fun r : jumps x => 2 * (if s < (r : ℝ≥0) ∧ (r : ℝ≥0) < t then height x r t else 0)) (2 * T) :=
    (summable_part hx t fun r => s < r ∧ r < t).hasSum.mul_left 2
  have h1 := hasSum_le (fun r : jumps x => est_term hx h r) (summable_cd hx s t).hasSum (((hx.vertical s).sub s1).add s2)
  have h4 := line_diff hx h.le
  have h5 : loopDist x s t = |lineCoord x s - lineCoord x t| +
    ∑' r : jumps x, circDist (jump x r) (height x r s) (height x r t) := rfl
  rw [h5, h4]
  linarith

theorem isLoopDist (hx : IsGoodPath x) : IsLoopDist (loopDist x) where
  self s := by simp [loopDist, cd_self (hx.up _)]
  symm s t := by
    unfold loopDist
    rw [abs_sub_comm]
    congr 1
    exact tsum_congr fun r => cd_symm _ _ _
  tri s t u := by
    unfold loopDist
    have h1 := abs_sub_le (lineCoord x s) (lineCoord x t) (lineCoord x u)
    have h2 := (summable_cd hx s u).tsum_le_tsum (fun r : jumps x => cd_tri (height_mem hx r s) (height_mem hx r t) (height_mem hx r u))
      ((summable_cd hx s t).add (summable_cd hx t u))
    rw [(summable_cd hx s t).tsum_add (summable_cd hx t u)] at h2
    linarith

theorem dist_eq (hx : IsGoodPath x) (s t : ℝ≥0) : dist (contour x s) (contour x t) = loopDist x s t :=
  ite_eq_left (isLoopDist hx)

theorem contour_eq_iff (hx : IsGoodPath x) : contour x s = contour x t ↔ loopDist x s t = 0 := by
  rw [← dist_eq hx, dist_eq_zero]

theorem cd_le_dist (hx : IsGoodPath x) (hr : r ∈ jumps x) (s t : ℝ≥0) :
    circDist (jump x r) (height x r s) (height x r t) ≤ dist (contour x s) (contour x t) := by
  rw [dist_eq hx]
  have h := (summable_cd hx s t).le_tsum ⟨r, hr⟩ fun r _ => cd_nonneg (height_mem hx r s) (height_mem hx r t)
  exact h.trans (le_add_of_nonneg_left (abs_nonneg _))

theorem line_le_dist (hx : IsGoodPath x) (s t : ℝ≥0) : |lineCoord x s - lineCoord x t| ≤ dist (contour x s) (contour x t) := by
  rw [dist_eq hx]
  exact le_add_of_nonneg_right (tsum_nonneg fun r => cd_nonneg (height_mem hx r s) (height_mem hx r t))

/-- Equal points: equal line coordinates and equal projections. -/
theorem contour_eq (hx : IsGoodPath x) : contour x s = contour x t ↔
    lineCoord x s = lineCoord x t ∧ ∀ r ∈ jumps x, circDist (jump x r) (height x r s) (height x r t) = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun r hr => ?_⟩
    · have := line_le_dist hx s t
      rw [h, dist_self] at this
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
    · have := cd_le_dist hx hr s t
      rw [h, dist_self] at this
      exact le_antisymm this (cd_nonneg (height_mem hx r s) (height_mem hx r t))
  · rintro ⟨h1, h2⟩
    rw [contour_eq_iff hx, loopDist, h1, sub_self, abs_zero, zero_add]
    simp [h2 _ (Subtype.coe_prop _)]

/-- The first of two distances is smaller if this is so coordinate by coordinate. -/
theorem dist_le_of (hx : IsGoodPath x) {s t s' t' : ℝ≥0} (h1 : |lineCoord x s - lineCoord x t| ≤ |lineCoord x s' - lineCoord x t'|)
    (h2 : ∀ r ∈ jumps x, circDist (jump x r) (height x r s) (height x r t) ≤ circDist (jump x r) (height x r s') (height x r t')) :
    dist (contour x s) (contour x t) ≤ dist (contour x s') (contour x t') := by
  rw [dist_eq hx, dist_eq hx]
  exact add_le_add h1 ((summable_cd hx s t).tsum_le_tsum (fun r => h2 r r.2) (summable_cd hx s' t'))

end MoT.S27F6
