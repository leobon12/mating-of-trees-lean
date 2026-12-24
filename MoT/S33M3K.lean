import MoT.S33M3I

/-!
# 33.M3, part K: the heights are reflected
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Zip

variable {x X' : ℝ≥0 → ℝ} {a : ℝ} {r v : ℝ≥0}

namespace Pa
variable (h : Pa x a)
include h

theorem bdd' (r v : ℝ≥0) : BddBelow (x '' Icc r v) := (h.bdd v).mono (image_mono (Icc_subset_Icc_left zero_le))

/-- During the descent of `r`: the minimum since `r` is between `x_{r-}` and `x_r`, and a later jump starts above it, and above `x_{r-}`. -/
theorem descent (hr : r ∈ jumps x) (hv : v ∈ jumps x) (hrv : r < v) (hvr : v < circleTime x r 0) :
    Function.leftLim x r ≤ infOn x r v ∧ infOn x r v ≤ Function.leftLim x r + jump x r ∧ infOn x r v ≤ Function.leftLim x v ∧
      Function.leftLim x r < Function.leftLim x v ∧ circleTime x v 0 < circleTime x r 0 := by
  have hge : ∀ t, r ≤ t → t ≤ v → Function.leftLim x r ≤ x t := fun t h1 h2 => by
    have := Pa.before_circle h1 (h2.trans_lt hvr)
    linarith
  have h4 : Function.leftLim x r < Function.leftLim x v := by
    refine lt_of_le_of_lt (le_csInf ⟨_, mem_image_of_mem x (⟨le_rfl, hrv⟩ : r ∈ Ico r v)⟩ ?_) (h.good.strict v hv r hrv)
    rintro _ ⟨t, ht, rfl⟩
    exact hge t ht.1 ht.2.le
  refine ⟨le_csInf ⟨_, mem_image_of_mem x (⟨le_rfl, hrv.le⟩ : r ∈ Icc r v)⟩ ?_, ?_, ?_, h4, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hge t ht.1 ht.2
  · refine (csInf_le (h.bdd' r v) (mem_image_of_mem x (⟨le_rfl, hrv.le⟩ : r ∈ Icc r v))).trans (le_of_eq ?_)
    rw [jump]; ring
  · have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨r, hrv⟩
    refine ge_of_tendsto (h.left_tendsto v) ?_
    filter_upwards [Ioo_mem_nhdsLT hrv] with t ht using csInf_le (h.bdd' r v) (mem_image_of_mem x ⟨ht.1.le, ht.2.le⟩)
  · have h1 := h.at_circle hr ⟨le_rfl, le_of_lt hr⟩
    have h2 := h.at_circle hv ⟨le_rfl, le_of_lt hv⟩
    refine lt_of_le_of_ne (Pa.circle_le hvr.le (by rw [h1]; linarith)) fun he => ?_
    rw [he, h1] at h2
    linarith

/-- A level below the minimum since `r` is passed after the descent of `v`. -/
theorem pass_late (hr : r ∈ jumps x) (hv : v ∈ jumps x) (hrv : r < v) (hvr : v < circleTime x r 0) {y : ℝ} (hy : 0 ≤ y)
    (h1 : Function.leftLim x r + y < infOn x r v) : circleTime x v 0 < circleTime x r y := by
  obtain ⟨-, d2, d3, -, -⟩ := h.descent hr hv hrv hvr
  have hyl : y ∈ Icc 0 (jump x r) := ⟨hy, by linarith⟩
  have h2 := h.at_circle hr hyl
  have h3 : v < circleTime x r y := by
    by_contra hc
    have := csInf_le (h.bdd' r v) (mem_image_of_mem x (⟨h.circle_ge hr hyl, not_lt.1 hc⟩ : circleTime x r y ∈ Icc r v))
    rw [h2] at this
    exact absurd this (not_le.2 h1)
  refine lt_of_le_of_ne (Pa.circle_le h3.le (by rw [h2]; linarith)) fun he => ?_
  have h4 := h.at_circle hv ⟨le_rfl, le_of_lt hv⟩
  rw [he, h2] at h4
  linarith

omit h in
/-- A level above the minimum since `r` is passed before `v`. -/
theorem pass_early (hrv : r < v) {y : ℝ} (h1 : infOn x r v < Function.leftLim x r + y) : circleTime x r y ≤ v := by
  obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem x (⟨le_rfl, hrv.le⟩ : r ∈ Icc r v)⟩ h1
  exact (Pa.circle_le ht.1 h2).trans ht.2

end Pa

/-- **The heights are reflected.** -/
theorem Mir.height (m : Mir x a X') (h : Pa x a) (hr : r ∈ segJumps x 0 a) (hv : v ∈ segJumps x 0 a) (hrv : r < v)
    (hvr : v < circleTime x r 0) : Lev.height X' (lineTime x a - circleTime x r 0) (lineTime x a - circleTime x v 0) =
      jump x r - Lev.height x r v := by
  obtain ⟨hr1, hr2⟩ := h.mem_seg.1 hr
  obtain ⟨hv1, hv2⟩ := h.mem_seg.1 hv
  obtain ⟨d1, d2, d3, d4, d5⟩ := h.descent hr1 hv1 hrv hvr
  have hl : 0 < jump x r := hr1
  have hrS := h.circle_lt_S hr1 hr2
  have hvS := h.circle_lt_S hv1 hv2
  set S := lineTime x a
  set sr := S - circleTime x r 0 with hsr
  set sv := S - circleTime x v 0 with hsv
  have hs : sr ≤ sv := tsub_le_tsub_left d5.le _
  have eH : Lev.height x r v = infOn x r v - Function.leftLim x r := by
    rw [Lev.height, ite_eq_right (not_lt.2 hrv.le), max_eq_left (by linarith)]
  set H := Lev.height x r v with hH
  set L := Function.leftLim X' sr with hL
  have hb : BddBelow (X' '' Icc sr sv) := (m.bdd h hv).mono (image_mono (Icc_subset_Icc_left zero_le))
  have hne : (X' '' Icc sr sv).Nonempty := ⟨_, mem_image_of_mem X' ⟨le_rfl, hs⟩⟩
  have eJ : X' sr = L + jump x r := by
    have := m.jmp r hr
    rw [Lev.jump] at this
    linarith
  -- a level above the reflected height is passed before the time of `v`
  have hA : ∀ u : Qu, jump x r - H < ((u : ℚ) : ℝ) * jump x r → infOn X' sr sv < L + ((u : ℚ) : ℝ) * jump x r := by
    intro u hu
    have hu0 := u_mem u
    have h1 := h.pass_late hr1 hv1 hrv hvr (y := (1 - ((u : ℚ) : ℝ)) * jump x r) (mul_nonneg (by linarith) hl.le) (by linarith)
    have h2 : circleTime x r ((1 - ((u : ℚ) : ℝ)) * jump x r) ≤ S :=
      (h.circle_anti hr1 le_rfl (mul_nonneg (by linarith) hl.le) (by nlinarith)).trans hrS.le
    have h3 : circleTime X' sr (((u : ℚ) : ℝ) * jump x r) < sv := by
      rw [m.circ r hr u]
      exact tsub_lt_tsub_left_of_le h2 h1
    obtain ⟨t, ht, ht'⟩ := (m.seen r hr)
    obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt (s := {t | sr ≤ t ∧ X' t < Function.leftLim X' sr + ((u : ℚ) : ℝ) * jump x r})
      ⟨t, ht, ht'.trans_le (le_add_of_nonneg_right (mul_nonneg hu0.1 hl.le))⟩ h3
    exact (csInf_le hb (mem_image_of_mem X' ⟨ht.1, ht'.le⟩)).trans_lt ht.2
  -- a level below it is not
  have hB' : ∀ u : Qu, circleTime x r ((1 - ((u : ℚ) : ℝ)) * jump x r) ≤ v → L + ((u : ℚ) : ℝ) * jump x r ≤ infOn X' sr sv := by
    intro u hu
    have h3 : sv < circleTime X' sr (((u : ℚ) : ℝ) * jump x r) := by
      rw [m.circ r hr u]
      exact (tsub_lt_tsub_left_of_le hvS.le (h.circle_lt_top hv1)).trans_le (tsub_le_tsub_left hu _)
    refine le_csInf hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact Pa.before_circle ht.1 (ht.2.trans_lt h3)
  have h0 : L ≤ infOn X' sr sv := by
    have := hB' ⟨0, le_rfl, one_pos⟩ (by
      simp only [Rat.cast_zero, sub_zero, one_mul]
      rw [h.circle_top hr1]
      exact hrv.le)
    simpa using this
  have key : infOn X' sr sv - L = jump x r - H := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_of_forall_lt fun c hc => ?_)
    · rcases (show 0 ≤ H by rw [eH]; linarith).eq_or_lt with h1 | h1
      · have := csInf_le hb (mem_image_of_mem X' (⟨le_rfl, hs⟩ : sr ∈ Icc sr sv))
        have e : infOn X' sr sv ≤ X' sr := this
        rw [← h1] at hc
        linarith
      · obtain ⟨u, -, hu, hu'⟩ := exists_u hl (show jump x r - H < min c (jump x r) from lt_min hc (by linarith)) (by rw [eH]; linarith)
          (min_le_right _ _)
        have := hA u hu
        linarith [hu'.trans_le (min_le_left _ _)]
    · rcases (show 0 ≤ jump x r - H by rw [eH]; linarith).eq_or_lt with h1 | h1
      · linarith
      · obtain ⟨u, -, hu, hu'⟩ := exists_u hl (show max c 0 < jump x r - H from max_lt hc h1) (le_max_right _ _) (by rw [eH]; linarith)
        have := hB' u (Pa.pass_early hrv (by linarith))
        linarith [(le_max_left _ _).trans_lt hu]
  rw [Lev.height, ite_eq_right (not_lt.2 hs), max_eq_left (by linarith)]
  exact key

end MoT.S33M3
