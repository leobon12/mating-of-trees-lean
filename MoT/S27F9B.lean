import MoT.S27F6D

/-!
# Piece 27.F9, part B: between two different points of the looptree of a good path there is a third one

All distances are sums over the coordinates (line and circles). If the line coordinates differ, take the point of the line half way. If they agree,
some circle has two different projections; one of them is not the root, so the circle is in progress at that time. Take a point of the circle on
the shorter arc: its older coordinates are those of this time, its later ones are zero, and at one of the two times they are zero as well.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal Classical

namespace MoT.S27F9

open MoT.Lev

variable {x : ℝ≥0 → ℝ} {r s t v : ℝ≥0}

/-- A point strictly inside the shorter arc between two points of a circle. -/
theorem circ_mid {l u v : ℝ} (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) (h : circDist l u v ≠ 0) :
    ∃ w ∈ Icc 0 l, circDist l u w + circDist l w v = circDist l u v ∧ circDist l u w ≠ 0 ∧ circDist l w v ≠ 0 := by
  have key : ∀ {u v : ℝ}, u ∈ Icc 0 l → v ∈ Icc 0 l → u ≤ v → circDist l u v ≠ 0 →
      ∃ w ∈ Icc 0 l, circDist l u w + circDist l w v = circDist l u v ∧ circDist l u w ≠ 0 ∧ circDist l w v ≠ 0 := by
    clear hu hv h u v
    rintro u v ⟨hu0, hul⟩ ⟨hv0, hvl⟩ huv h
    have e : circDist l u v = min (v - u) (l - (v - u)) := by
      rw [circDist, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
    rw [e] at h ⊢
    have p1 : 0 < v - u := lt_of_le_of_ne (by linarith) fun h1 => h (by rw [← h1, min_eq_left]; linarith)
    have p2 : 0 < l - (v - u) := lt_of_le_of_ne (by linarith) fun h1 => h (by rw [← h1, min_eq_right]; linarith)
    have val : ∀ {p q d : ℝ}, 0 ≤ q - p → (d = q - p ∧ d ≤ l - d ∨ d = l - (q - p) ∧ d ≤ l - d) →
        circDist l p q = d := by
      rintro p q d h0 (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [circDist, abs_sub_comm, abs_of_nonneg h0, min_eq_left] <;> linarith
      · rw [circDist, abs_sub_comm, abs_of_nonneg h0, min_eq_right] <;> linarith
    rcases le_total (v - u) (l - (v - u)) with h1 | h1
    · have a1 : circDist l u ((u + v) / 2) = (v - u) / 2 := val (by linarith) (Or.inl ⟨by ring, by linarith⟩)
      have a2 : circDist l ((u + v) / 2) v = (v - u) / 2 := val (by linarith) (Or.inl ⟨by ring, by linarith⟩)
      exact ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, by rw [a1, a2, min_eq_left h1]; ring, by rw [a1]; linarith, by rw [a2]; linarith⟩
    · rcases hu0.eq_or_lt with h0 | h0
      · subst h0
        have a1 : circDist l 0 ((v + l) / 2) = (l - v) / 2 := val (by linarith) (Or.inr ⟨by ring, by linarith⟩)
        have a2 : circDist l ((v + l) / 2) v = (l - v) / 2 := by
          rw [S27F6.cd_symm]; exact val (by linarith) (Or.inl ⟨by ring, by linarith⟩)
        exact ⟨(v + l) / 2, ⟨by linarith, by linarith⟩, by rw [a1, a2, min_eq_right h1]; ring, by rw [a1]; linarith, by rw [a2]; linarith⟩
      · have a1 : circDist l u (u / 2) = u / 2 := by
          rw [S27F6.cd_symm]; exact val (by linarith) (Or.inl ⟨by ring, by linarith⟩)
        have a2 : circDist l (u / 2) v = l - v + u / 2 := val (by linarith) (Or.inr ⟨by ring, by linarith⟩)
        exact ⟨u / 2, ⟨by linarith, by linarith⟩, by rw [a1, a2, min_eq_right h1]; ring, by rw [a1]; linarith, by rw [a2]; linarith⟩
  rcases le_total u v with h1 | h1
  · exact key hu hv h1 h
  · obtain ⟨w, h2, h3, h4, h5⟩ := key hv hu h1 (by rwa [S27F6.cd_symm])
    refine ⟨w, h2, ?_, by rwa [S27F6.cd_symm], by rwa [S27F6.cd_symm]⟩
    rw [S27F6.cd_symm l u w, S27F6.cd_symm l w v, S27F6.cd_symm l u v, ← h3, add_comm]

/-- Betweenness may be checked coordinate by coordinate. -/
theorem dist_add (hx : IsGoodPath x)
    (h1 : |lineCoord x s - lineCoord x v| + |lineCoord x v - lineCoord x t| = |lineCoord x s - lineCoord x t|)
    (h2 : ∀ r ∈ jumps x, circDist (jump x r) (height x r s) (height x r v) + circDist (jump x r) (height x r v) (height x r t) =
      circDist (jump x r) (height x r s) (height x r t)) :
    dist (contour x s) (contour x v) + dist (contour x v) (contour x t) = dist (contour x s) (contour x t) := by
  have h3 : loopDist x s t = _ + ∑' r : jumps x, circDist (jump x r) (height x r s) (height x r t) := rfl
  rw [S27F6.dist_eq hx, S27F6.dist_eq hx, S27F6.dist_eq hx, h3, ← h1, tsum_congr fun r : jumps x => (h2 r r.2).symm,
    (S27F6.summable_cd hx s v).tsum_add (S27F6.summable_cd hx v t)]
  unfold loopDist
  ring

/-- If the point `v` shares a coordinate with one of the two others, it is between them there. -/
theorem cd_share {l a b c : ℝ} (hl : 0 ≤ l) (h : c = a ∨ c = b) : circDist l a c + circDist l c b = circDist l a b := by
  rcases h with rfl | rfl <;> simp [S27F6.cd_self hl]

theorem exists_between (hx : IsGoodPath x) (a b : Looptree x) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ dist a c + dist c b = dist a b := by
  obtain ⟨s, rfl⟩ : ∃ s, contour x s = a := Quotient.exists_rep a
  obtain ⟨t, rfl⟩ : ∃ t, contour x t = b := Quotient.exists_rep b
  by_cases hl : lineCoord x s = lineCoord x t
  · obtain ⟨r, hr, hne⟩ : ∃ r ∈ jumps x, circDist (jump x r) (height x r s) (height x r t) ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hab ((S27F6.contour_eq hx).2 ⟨hl, hno⟩)
    obtain ⟨w, hw, h1, h2, h3⟩ := circ_mid (S27F6.height_mem hx r s) (S27F6.height_mem hx r t) hne
    obtain ⟨k1, k2, k3, k4⟩ := Pf.S27_F5.f5_at_circleTime hx hr hw
    have hh : height x r s ≠ height x r t := fun h => hne (by rw [h, S27F6.cd_self (hx.up r)])
    have hin : (lineCoord x s = lineCoord x r ∧ ∀ q, q < r → height x q s = height x q r) ∨
        (lineCoord x t = lineCoord x r ∧ ∀ q, q < r → height x q t = height x q r) := by
      rcases (S27F6.height_nonneg x r s).eq_or_lt with h | h
      · exact Or.inr (S27F6.inside hx hr (lt_of_le_of_ne (S27F6.height_nonneg x r t) fun h' => hh (h.symm.trans h'))).2
      · exact Or.inl (S27F6.inside hx hr h).2
    refine ⟨circlePt x r w, ?_, ?_, dist_add hx ?_ fun q hq => ?_⟩
    · intro h
      have := S27F6.cd_le_dist hx hr s (circleTime x r w)
      rw [show contour x (circleTime x r w) = contour x s from h, dist_self, k1] at this
      exact h2 (le_antisymm this (S27F6.cd_nonneg (S27F6.height_mem hx r s) hw))
    · intro h
      have := S27F6.cd_le_dist hx hr (circleTime x r w) t
      rw [show contour x (circleTime x r w) = contour x t from h, dist_self, k1] at this
      exact h3 (le_antisymm this (S27F6.cd_nonneg hw (S27F6.height_mem hx r t)))
    · rw [k2]
      rcases hin with h | h
      · rw [← h.1]; simp
      · rw [← h.1]; simp
    · rcases lt_trichotomy q r with h5 | rfl | h5
      · rw [k3 q hq h5]
        exact cd_share (hx.up q) (hin.imp (fun h => (h.2 q h5).symm) fun h => (h.2 q h5).symm)
      · rw [k1]; exact h1
      · rw [k4 q hq h5]
        refine cd_share (hx.up q) ?_
        rcases lt_or_ge s r with h7 | h7
        · exact Or.inl (S27F6.height_before (h7.trans h5)).symm
        rcases lt_or_ge t r with h8 | h8
        · exact Or.inr (S27F6.height_before (h8.trans h5)).symm
        exact (S27F6.split_zero hx h7 h8 (fun he => hh (by rw [S27F6.height_after h7, S27F6.height_after h8, he])) h5).imp Eq.symm Eq.symm
  · have hs := S27F6.lineCoord_nonneg hx s
    have ht := S27F6.lineCoord_nonneg hx t
    set y := (lineCoord x s + lineCoord x t) / 2 with hy
    obtain ⟨k1, k2⟩ := Pf.S27_F5.f5_at_lineTime hx y (by linarith)
    refine ⟨linePt x y, ?_, ?_, dist_add hx ?_ fun q hq => ?_⟩
    · intro h
      have := ((S27F6.contour_eq hx).1 h).1
      rw [k1] at this
      exact hl (by linarith)
    · intro h
      have := ((S27F6.contour_eq hx).1 h).1
      rw [k1] at this
      exact hl (by linarith)
    · rw [k1, hy]
      rcases le_total (lineCoord x s) (lineCoord x t) with h | h
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [k2 q hq]
      exact cd_share (hx.up q) ((S27F6.split_zero hx (zero_le : 0 ≤ s) (zero_le : 0 ≤ t)
        (fun he => hl (by unfold lineCoord; rw [he])) (S27F6.jump_pos_time hq)).imp Eq.symm Eq.symm)

end MoT.S27F9
