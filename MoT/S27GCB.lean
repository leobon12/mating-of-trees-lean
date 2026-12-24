import MoT.S27GCA
import MoT.S27F6G
import MoT.S34J1DDef

/-!
# Piece 27.G4, part B: one circle of one forest

`Cell m c F v i G ℓ`: the circle of the jump `v` of `F` is run by the curve `c` along the boundary of a disk in the bead `i`, read by the map `G` of the
closed half-plane; the disk has the boundary length `ℓ`, which is at most the size of the jump. `tm F v x`: the contour time of the boundary point `x ∈ ℝ`
of the disk. It increases with `x` on the left side, and decreases on the right side (`tm_lt`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GC

open MoT.For MoT.Lev MoT.S27F6

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {c : ℝ≥0 → Pos} {s : Side} {F : Forest γ s} {v w : ℝ≥0} {i : ℕ} {G : SphereMap} {ℓ a b x y : ℝ}

/-- Among almost all `u` there is one whose point is not one of the two ends. -/
theorem pick {p : ℝ → Prop} (h : ∀ᵐ u ∂volume.restrict (Ioo a b), p u) (hab : a < b) (f : ℝ → Sph) (hf : ∀ u u', p u → p u' → f u = f u' → u = u') :
    ∃ u ∈ Ioo a b, p u ∧ f u ≠ pt 0 ∧ f u ≠ pole := by
  have key : ∀ a' b', a ≤ a' → b' ≤ b → a' < b' → ∃ u ∈ Ioo a' b', p u := fun a' b' h1 h2 h3 => by
    obtain ⟨u, hu, hp⟩ := S34J1.ex_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 h) h3
    exact ⟨u, hu, hp ⟨h1.trans_lt hu.1, hu.2.trans_le h2⟩⟩
  obtain ⟨u1, k1, p1⟩ := key a b le_rfl le_rfl hab
  obtain ⟨u2, k2, p2⟩ := key u1 b k1.1.le le_rfl k1.2
  obtain ⟨u3, k3, p3⟩ := key u2 b (k1.1.trans k2.1).le le_rfl k2.2
  have m2 : u2 ∈ Ioo a b := ⟨k1.1.trans k2.1, k2.2⟩
  have m3 : u3 ∈ Ioo a b := ⟨m2.1.trans k3.1, k3.2⟩
  have e12 : f u1 ≠ f u2 := fun e => k2.1.ne (hf _ _ p1 p2 e)
  have e23 : f u2 ≠ f u3 := fun e => k3.1.ne (hf _ _ p2 p3 e)
  have e13 : f u1 ≠ f u3 := fun e => (k2.1.trans k3.1).ne (hf _ _ p1 p3 e)
  by_contra! hne
  have q1 := hne u1 k1 p1
  have q2 := hne u2 m2 p2
  have q3 := hne u3 m3 p3
  by_cases z1 : f u1 = pt 0
  · have z2 : f u2 ≠ pt 0 := fun e => e12 (z1.trans e.symm)
    have z3 : f u3 ≠ pt 0 := fun e => e13 (z1.trans e.symm)
    exact e23 ((q2 z2).trans (q3 z3).symm)
  · by_cases z2 : f u2 = pt 0
    · have z3 : f u3 ≠ pt 0 := fun e => e23 (z2.trans e.symm)
      exact e13 ((q1 z1).trans (q3 z3).symm)
    · exact e12 ((q1 z1).trans (q2 z2).symm)

/-! ## The circle in the disk, for every good path -/

/-- As `S27F6.diskPt_circle`, without any hypothesis on the lengths of the disks. -/
theorem diskPt_circle' (hx : IsGoodPath F.path) (hv : v ∈ jumps F.path) {u : ℝ} (hu : u ∈ Icc 0 (jump F.path v)) :
    diskPt γ bare F v (F.onCircle v u) = contourPt γ bare F (circleTime F.path v u) := by
  obtain ⟨h1, h2, h3, h4⟩ := MoT.Pf.S27_F5.f5_at_circleTime hx hv hu
  rw [diskPt_eq, contourPt_eq, pos_ext]
  refine ⟨h2.symm, fun r => ?_⟩
  by_cases h : r = v
  · subst h
    rw [Function.update_self]
    show _ = F.onCircle r _
    rw [h1]
  · rw [Function.update_of_ne h]
    show F.onCircle r _ = F.onCircle r _
    by_cases hr : r ∈ jumps F.path
    · rcases lt_or_gt_of_ne h with h5 | h5
      · rw [h3 r hr h5]
      · rw [h4 r hr h5, height_before h5]
    · unfold Forest.onCircle; rw [ite_eq_right hr, ite_eq_right hr]

theorem origin_eq' (hx : IsGoodPath F.path) : contourPt γ bare F 0 = linePos γ bare F 0 := by
  obtain ⟨h1, h2⟩ := MoT.Pf.S27_F5.f5_at_lineTime hx 0 le_rfl
  rw [linePos, contourPt_eq, contourPt_eq, pos_ext]
  refine ⟨by rw [h1, lineCoord, inf_self, hx.zero, neg_zero], fun r => ?_⟩
  show F.onCircle r _ = F.onCircle r _
  by_cases hr : r ∈ jumps F.path
  · rw [h2 r hr, height_before (jump_pos_time hr)]
  · unfold Forest.onCircle; rw [ite_eq_right hr, ite_eq_right hr]

/-- The contour time decreases strictly with the height. -/
theorem circleTime_anti (hx : IsGoodPath F.path) : StrictAntiOn (circleTime F.path v) (Icc 0 (jump F.path v)) := by
  intro u hu u' hu' h
  have hv : ∀ {u : ℝ}, u ∈ Icc 0 (jump F.path v) → F.path (circleTime F.path v u) = Function.leftLim F.path v + u := fun {u} hu => by
    rw [circleTime_eq]; exact pass_value hx (by have := self_eq (x := F.path) v; linarith [hu.2])
  refine lt_of_le_of_ne ?_ fun he => ?_
  · rw [circleTime_eq, circleTime_eq]; exact pass_anti hx (by linarith)
  · have h1 := hv hu; have h2 := hv hu'; rw [he] at h2; linarith

theorem circleTime_top (hx : IsGoodPath F.path) (hv : v ∈ jumps F.path) : circleTime F.path v (jump F.path v) = v := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun w hw => ?_) (by rw [circleTime_eq]; exact le_pass hx _ _)
  have h1 := hx.fall v hv (w - v) (tsub_pos_of_lt hw)
  rw [add_tsub_cancel_of_le hw.le] at h1
  obtain ⟨_, ⟨q, hq, rfl⟩, h2⟩ := exists_lt_of_csInf_lt ((nonempty_Icc.2 hw.le).image _) h1
  rw [circleTime_eq]
  exact (pass_le hq.1 (by have := self_eq (x := F.path) v; linarith)).trans hq.2

/-! ## The boundary points of the disk and their times -/

/-- The height of the boundary point `x`. -/
def hgt (F : Forest γ s) (v : ℝ≥0) (x : ℝ) : ℝ :=
  s.select (jump F.path v - cdf (rootLen γ (F.disk v).rep) x) (cdf (rootLen γ (F.disk v).rep) x)

/-- The contour time of the boundary point `x`. -/
def tm (F : Forest γ s) (v : ℝ≥0) (x : ℝ) : ℝ≥0 := circleTime F.path v (hgt F v x)

structure Cell (m : RawChain (Dec hWin 1)) (c : ℝ≥0 → Pos) (F : Forest γ s) (v : ℝ≥0) (i : ℕ) (G : SphereMap) (ℓ : ℝ) : Prop where
  some : (m i).isSome
  jump : v ∈ jumps F.path
  good : IsGoodPath F.path
  loop : Loop (rootLen γ (F.disk v).rep) ℓ
  le : ℓ ≤ Lev.jump F.path v
  circ : ∀ u ∈ Icc 0 (Lev.jump F.path v), c (circleTime F.path v u) = beadPt (forget m) i (G (F.onCircle v u))

theorem Cell.hgt_mem (K : Cell m c F v i G ℓ) (x : ℝ) : hgt F v x ∈ Ioo 0 (Lev.jump F.path v) := by
  have h := K.loop.cdf_mem x
  have hl := K.le
  cases s
  · exact ⟨by show 0 < Lev.jump F.path v - _; linarith [h.2], by show Lev.jump F.path v - _ < _; linarith [h.1]⟩
  · exact ⟨h.1, h.2.trans_le hl⟩

theorem Cell.onCircle (K : Cell m c F v i G ℓ) (x : ℝ) : F.onCircle v (hgt F v x) = realPt x := by
  unfold Forest.onCircle
  rw [ite_eq_left K.jump, bdryPt_eq, ← K.loop.bp_cdf x]
  congr 1
  cases s
  · show Lev.jump F.path v - (Lev.jump F.path v - _) = _; ring
  · rfl

theorem Cell.tm_at (K : Cell m c F v i G ℓ) (x : ℝ) : c (tm F v x) = beadPt (forget m) i (G (realPt x)) := by
  rw [tm, K.circ _ (Ioo_subset_Icc_self (K.hgt_mem x)), K.onCircle]

theorem Cell.hgt_lt (K : Cell m c F v i G ℓ) : hgt F v x < hgt F v y ↔ s.sign * x < s.sign * y := by
  have h := K.loop.strict.lt_iff_lt (a := x) (b := y)
  have h' := K.loop.strict.lt_iff_lt (a := y) (b := x)
  cases s
  · show Lev.jump F.path v - _ < Lev.jump F.path v - _ ↔ (-1 : ℝ) * x < -1 * y
    rw [sub_lt_sub_iff_left, h']; constructor <;> intro <;> linarith
  · show _ ↔ (1 : ℝ) * x < 1 * y
    rw [one_mul, one_mul]; exact h

theorem Cell.tm_lt (K : Cell m c F v i G ℓ) (h : s.sign * y < s.sign * x) : tm F v x < tm F v y :=
  circleTime_anti K.good (Ioo_subset_Icc_self (K.hgt_mem y)) (Ioo_subset_Icc_self (K.hgt_mem x)) (K.hgt_lt.2 h)

theorem Cell.le_tm (K : Cell m c F v i G ℓ) (x : ℝ) : v ≤ tm F v x := by rw [tm, circleTime_eq]; exact le_pass K.good _ _

/-- On the left side the boundary points far to the left are visited soon after the jump. -/
theorem Cell.near {F : Forest γ .left} (K : Cell m c F v i G ℓ) (hw : v < w) : ∃ X, ∀ x < X, v ≤ tm F v x ∧ tm F v x < w := by
  have h1 := K.good.fall v K.jump (w - v) (tsub_pos_of_lt hw)
  rw [add_tsub_cancel_of_le hw.le] at h1
  obtain ⟨w', hw1, hw2⟩ := exists_between hw
  have h1 := K.good.fall v K.jump (w' - v) (tsub_pos_of_lt hw1)
  rw [add_tsub_cancel_of_le hw1.le] at h1
  obtain ⟨_, ⟨q, hq, rfl⟩, h2⟩ := exists_lt_of_csInf_lt ((nonempty_Icc.2 hw1.le).image _) h1
  set δ := min (F.path v - F.path q) ℓ / 2 with hδ
  have hδ0 : 0 < min (F.path v - F.path q) ℓ := lt_min (sub_pos.2 h2) K.loop.pos
  obtain ⟨X, hX⟩ := K.loop.exists_cdf (v := δ) ⟨by positivity, by have := min_le_right (F.path v - F.path q) ℓ; linarith [K.loop.pos]⟩
  refine ⟨X, fun x hx => ⟨K.le_tm x, lt_of_le_of_lt ?_ hw2⟩⟩
  rw [tm, circleTime_eq]
  refine (pass_le hq.1 ?_).trans hq.2
  have h3 : cdf (rootLen γ (F.disk v).rep) x < δ := hX ▸ K.loop.strict hx
  have h4 : hgt F v x = Lev.jump F.path v - cdf (rootLen γ (F.disk v).rep) x := rfl
  have h5 := min_le_left (F.path v - F.path q) ℓ
  have h6 := self_eq (x := F.path) v
  rw [h4]
  linarith

/-- Between any two boundary points there is one which the curve visits once. -/
theorem Cell.dense (K : Cell m c F v i G ℓ) (hO : ∀ᵐ u ∂volume.restrict (Ioo 0 (Lev.jump F.path v)), ∀ t, c t = c (circleTime F.path v u) →
    t = circleTime F.path v u) (hab : a < b) : ∃ x ∈ Ioo a b, GP m c i (G (realPt x)) (tm F v x) := by
  -- the heights between the two points
  obtain ⟨p, q, hpq, hp, hq, hsub⟩ : ∃ p q, p < q ∧ 0 ≤ p ∧ q ≤ Lev.jump F.path v ∧ ∀ u ∈ Ioo p q, ∃ x ∈ Ioo a b, hgt F v x = u := by
    have h1 := K.loop.strict hab
    have ha := K.loop.cdf_mem a
    have hb := K.loop.cdf_mem b
    have hl := K.le
    have key : ∀ u ∈ Ioo (cdf (rootLen γ (F.disk v).rep) a) (cdf (rootLen γ (F.disk v).rep) b), ∃ x ∈ Ioo a b, cdf (rootLen γ (F.disk v).rep) x = u :=
      fun u hu => by
        obtain ⟨x, hx⟩ := K.loop.exists_cdf (v := u) ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
        exact ⟨x, ⟨K.loop.strict.lt_iff_lt.1 (hx ▸ hu.1), K.loop.strict.lt_iff_lt.1 (hx ▸ hu.2)⟩, hx⟩
    cases s
    · refine ⟨Lev.jump F.path v - cdf (rootLen γ (F.disk v).rep) b, Lev.jump F.path v - cdf (rootLen γ (F.disk v).rep) a, by linarith, by linarith [hb.2],
        by linarith [ha.1], fun u hu => ?_⟩
      obtain ⟨x, hx, he⟩ := key (Lev.jump F.path v - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact ⟨x, hx, by show Lev.jump F.path v - _ = u; rw [he]; ring⟩
    · exact ⟨_, _, h1, ha.1.le, hb.2.le.trans hl, fun u hu => key u hu⟩
  have hsubI : Ioo p q ⊆ Ioo 0 (Lev.jump F.path v) := Ioo_subset_Ioo hp hq
  obtain ⟨u, hu, ⟨h1, h2⟩, h3, h4⟩ := pick (p := fun u => u ∈ Icc 0 (Lev.jump F.path v) ∧ ∀ t, c t = c (circleTime F.path v u) → t = circleTime F.path v u)
    ((ae_restrict_mem measurableSet_Ioo).mp ((ae_restrict_of_ae_restrict_of_subset hsubI hO).mono fun u h hu =>
      ⟨Ioo_subset_Icc_self (hsubI hu), h⟩)) hpq (fun u => G (F.onCircle v u)) (fun u u' h h' he => by
        have h5 : c (circleTime F.path v u) = c (circleTime F.path v u') := by rw [K.circ u h.1, K.circ u' h'.1]; exact congrArg _ he
        exact (circleTime_anti K.good).injOn h.1 h'.1 (h'.2 _ h5))
  obtain ⟨x, hx, rfl⟩ := hsub u hu
  rw [K.onCircle] at h3 h4
  refine ⟨x, hx, K.some, K.tm_at x, h3, h4, (jump_pos_time K.jump).trans_le (K.le_tm x), h2⟩

end MoT.S27GC
