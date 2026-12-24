import MoT.S33M3K

/-!
# 27.O3, part E: the matrix of the heights under the reversal of a segment

`mirror_height`: for *all* pairs of jumps of a segment the height modulo the size of the circle becomes its negative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev MoT.S33M3 MoT.Zip

theorem modLen_zero {l : ℝ} (hl : 0 < l) : modLen l 0 = 0 := ite_eq_left hl
theorem modLen_self (l : ℝ) : modLen l l = 0 := ite_eq_right (lt_irrefl l)

theorem modLen_neg {l u : ℝ} (hl : 0 < l) (hu : u ≤ l) : modLen l (l - modLen l u) = modLen l (l - u) := by
  rcases hu.eq_or_lt with rfl | h
  · rw [modLen_self, sub_zero, sub_self, modLen_self, modLen_zero hl]
  · rw [show modLen l u = u from ite_eq_left h]

variable {x X' : ℝ≥0 → ℝ} {a : ℝ} {r v : ℝ≥0}

/-- A jump which comes after the descent of `r` has height zero on the circle of `r`. -/
theorem height_past (hb : BddBelow (x '' Icc r v)) {t : ℝ≥0} (h1 : r ≤ t) (h2 : t ≤ v) (h3 : x t ≤ Function.leftLim x r) : height x r v = 0 := by
  rw [height, ite_eq_right (not_lt.2 (h1.trans h2))]
  exact max_eq_right (sub_nonpos.2 ((csInf_le hb (mem_image_of_mem x ⟨h1, h2⟩)).trans h3))

theorem height_pre (h : v < r) : height x r v = 0 := ite_eq_left h

/-- Nothing jumps at the end of a descent. -/
theorem end_ne (h : Pa x a) (hr : r ∈ jumps x) (hv : v ∈ jumps x) : circleTime x v 0 ≠ r := by
  intro he
  have h1 := h.at_circle hv ⟨le_rfl, le_of_lt hv⟩
  have h2 := h.circle_lt_top hv
  rw [he] at h1 h2
  have h3 : Function.leftLim x v ≤ Function.leftLim x r := by
    have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨v, h2⟩
    refine ge_of_tendsto (h.left_tendsto r) ?_
    filter_upwards [Ioo_mem_nhdsLT h2] with t ht
    have := Pa.before_circle ht.1.le (he ▸ ht.2 : t < circleTime x v 0)
    linarith
  have h4 : 0 < jump x r := hr
  rw [jump] at h4
  linarith

theorem mirror_height (m : Mir x a X') (h : Pa x a) (hr : r ∈ segJumps x 0 a) (hv : v ∈ segJumps x 0 a) :
    modLen (jump x r) (height X' (lineTime x a - circleTime x r 0) (lineTime x a - circleTime x v 0)) =
      modLen (jump x r) (jump x r - modLen (jump x r) (height x r v)) := by
  obtain ⟨hr1, hr2⟩ := h.mem_seg.1 hr
  obtain ⟨hv1, hv2⟩ := h.mem_seg.1 hv
  have hl : 0 < jump x r := hr1
  have hrS := h.circle_lt_S hr1 hr2
  have hvS := h.circle_lt_S hv1 hv2
  have hb : ∀ s, BddBelow (X' '' Icc s (lineTime x a - circleTime x v 0)) := fun s =>
    (m.bdd h hv).mono (image_mono (Icc_subset_Icc_left zero_le))
  have zero : modLen (jump x r) (jump x r - modLen (jump x r) 0) = 0 := by rw [modLen_zero hl, sub_zero, modLen_self]
  rcases lt_trichotomy v r with hlt | rfl | hlt
  · rw [height_pre (x := x) hlt, zero]
    rcases lt_or_gt_of_ne (end_ne h hr1 hv1) with h1 | h1
    · obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt (s := {t | lineTime x a - circleTime x r 0 ≤ t ∧
        X' t < Function.leftLim X' (lineTime x a - circleTime x r 0) + 0}) (by simpa using m.seen r hr)
        (show circleTime X' (lineTime x a - circleTime x r 0) 0 < lineTime x a - circleTime x v 0 by
          rw [m.zero h hr]; exact tsub_lt_tsub_left_of_le hr2.le h1)
      rw [height_past (hb _) ht.1 ht'.le (by linarith [ht.2]), modLen_zero hl]
    · have h2 := (h.descent hv1 hr1 hlt h1).2.2.2.2
      rw [height_pre (tsub_lt_tsub_left_of_le hvS.le h2), modLen_zero hl]
  · have e : ∀ {z : ℝ≥0 → ℝ} {s : ℝ≥0}, 0 ≤ jump z s → height z s s = jump z s := fun {z s} hz => by
      rw [height, ite_eq_right (lt_irrefl _), infOn, Icc_self, image_singleton, csInf_singleton]
      exact max_eq_left hz
    rw [e (by rw [m.jmp v hr]; exact hl.le), m.jmp v hr, e hl.le, modLen_self, sub_zero, modLen_self]
  · rcases lt_or_ge v (circleTime x r 0) with h1 | h1
    · obtain ⟨d1, d2, -⟩ := h.descent hr1 hv1 hlt h1
      have h2 : height x r v ≤ jump x r := by
        rw [height, ite_eq_right (not_lt.2 hlt.le)]
        exact max_le (by linarith) hl.le
      rw [m.height h hr hv hlt h1, modLen_neg hl h2]
    · have h2 : height x r v = 0 := height_past ((h.bdd v).mono (image_mono (Icc_subset_Icc_left zero_le)))
        (h.circle_lt_top hr1).le h1 (by rw [h.at_circle hr1 ⟨le_rfl, hl.le⟩, add_zero])
      rw [h2, zero, height_pre (tsub_lt_tsub_left_of_le hvS.le (h1.trans_lt (h.circle_lt_top hv1))), modLen_zero hl]

/-- Both coordinates are strictly inside the segment. -/
theorem coord_lt (m : Mir x a X') (h : Pa x a) (hr : r ∈ segJumps x 0 a) : 0 < lineCoord x r ∧ lineCoord x r < a := by
  refine ⟨(Mir.coord_pos h hr).1, ?_⟩
  obtain ⟨hr1, hr2⟩ := h.mem_seg.1 hr
  have h1 := m.coord h hr
  have h2 := m.line ⟨0, le_rfl, one_pos⟩
  simp only [Rat.cast_zero, zero_mul, sub_zero, one_mul, tsub_self] at h2
  have h3 : lineTime X' 0 < lineTime x a - circleTime x r 0 := by
    rw [h2.2]; exact tsub_pos_of_lt (h.circle_lt_S hr1 hr2)
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt (s := {t | X' t < -(0 : ℝ)}) h2.1 h3
  have h4 := csInf_le (m.bdd h hr) (mem_image_of_mem X' (⟨zero_le, ht'.le⟩ : t ∈ Icc 0 (lineTime x a - circleTime x r 0)))
  have h5 : X' t < -0 := ht
  have h6 : lineCoord X' (lineTime x a - circleTime x r 0) = -sInf (X' '' Icc 0 (lineTime x a - circleTime x r 0)) := rfl
  linarith

end MoT.S27O3
