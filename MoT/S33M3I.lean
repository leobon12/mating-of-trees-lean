import MoT.S33M3F
import MoT.S33M3D

/-!
# 33.M3, part I: from the passages at rational fractions to all clauses

`Mir x a X'`: at the rational fractions the passage times of `X'` are those of `x` read backwards. Then almost all passage times, the line
coordinates and the heights are reflected. Deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Zip

/-- Rational fractions of `l` are dense. -/
theorem exists_u {l α β : ℝ} (hl : 0 < l) (h : α < β) (h0 : 0 ≤ α) (h1 : β ≤ l) :
    ∃ u : Qu, 0 < (u : ℚ) ∧ α < ((u : ℚ) : ℝ) * l ∧ ((u : ℚ) : ℝ) * l < β := by
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (div_lt_div_of_pos_right h hl)
  have h2 : (0 : ℝ) < u := (div_nonneg h0 hl.le).trans_lt hu1
  have h3 : (u : ℝ) < 1 := hu2.trans_le ((div_le_one hl).2 h1)
  exact ⟨⟨u, by exact_mod_cast h2.le, by exact_mod_cast h3⟩, by exact_mod_cast h2, (div_lt_iff₀ hl).1 hu1, (lt_div_iff₀ hl).1 hu2⟩

/-- Monotone functions which agree on a dense set agree almost everywhere. -/
theorem ae_eq_of_dense {f g : ℝ → ℝ≥0} {l : ℝ} (hl : 0 < l) (hf : MonotoneOn f (Ioo 0 l)) (hg : MonotoneOn g (Ioo 0 l))
    (hd : ∀ u : Qu, 0 < (u : ℚ) → f ((1 - (u : ℚ)) * l) = g ((1 - (u : ℚ)) * l)) : ∀ᵐ h ∂volume.restrict (Ioo 0 l), f h = g h := by
  have hN := hg.countable_not_continuousWithinAt.ae_notMem (volume.restrict (Ioo 0 l))
  have hdense : ∀ α β : ℝ, 0 ≤ α → β ≤ l → α < β → ∃ z ∈ Ioo α β, f z = g z := fun α β h0 h1 h => by
    obtain ⟨u, hu, h2, h3⟩ := exists_u hl (show l - β < l - α by linarith) (by linarith) (by linarith)
    exact ⟨_, ⟨by linarith, by linarith⟩, hd u hu⟩
  filter_upwards [hN, ae_restrict_mem measurableSet_Ioo] with h h1 h2
  have hc : ContinuousAt g h := by
    by_contra hc
    exact h1 ⟨h2, fun h3 => hc (h3.continuousAt (Ioo_mem_nhds h2.1 h2.2))⟩
  refine le_antisymm (le_of_forall_gt fun c hc' => ?_) (le_of_forall_lt fun c hc' => ?_)
  · obtain ⟨α, β, hαβ, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hc.tendsto.eventually (gt_mem_nhds hc'))
    obtain ⟨z, hz, he⟩ := hdense h (min β l) h2.1.le (min_le_right _ _) (lt_min hαβ.2 h2.2)
    have hz2 := lt_min_iff.1 hz.2
    calc f h ≤ f z := hf h2 ⟨h2.1.trans hz.1, hz2.2⟩ hz.1.le
      _ = g z := he
      _ < c := hsub ⟨hαβ.1.trans hz.1, hz2.1⟩
  · obtain ⟨α, β, hαβ, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hc.tendsto.eventually (lt_mem_nhds hc'))
    obtain ⟨z, hz, he⟩ := hdense (max α 0) h (le_max_right _ _) h2.2.le (max_lt hαβ.1 h2.1)
    have hz2 := max_lt_iff.1 hz.1
    calc c < g z := hsub ⟨hz2.1, hz.2.trans hαβ.2⟩
      _ = f z := he.symm
      _ ≤ f h := hf ⟨hz2.2, hz.2.trans h2.2⟩ h2 hz.2.le

/-- The passage times of `X'` at the rational fractions are those of `x` read backwards from `τ_a`. -/
structure Mir (x : ℝ≥0 → ℝ) (a : ℝ) (X' : ℝ≥0 → ℝ) : Prop where
  line : ∀ u : Qu, {t | X' t < -(((u : ℚ) : ℝ) * a)}.Nonempty ∧ lineTime X' (((u : ℚ) : ℝ) * a) = lineTime x a - lineTime x ((1 - (u : ℚ)) * a)
  circ : ∀ r ∈ segJumps x 0 a, ∀ u : Qu, circleTime X' (lineTime x a - circleTime x r 0) (((u : ℚ) : ℝ) * jump x r) =
    lineTime x a - circleTime x r ((1 - (u : ℚ)) * jump x r)
  seen : ∀ r ∈ segJumps x 0 a, {t | lineTime x a - circleTime x r 0 ≤ t ∧ X' t < Function.leftLim X' (lineTime x a - circleTime x r 0)}.Nonempty
  jmp : ∀ r ∈ segJumps x 0 a, jump X' (lineTime x a - circleTime x r 0) = jump x r

variable {x X' : ℝ≥0 → ℝ} {a : ℝ} {r v : ℝ≥0}

theorem u_mem (u : Qu) : (0 : ℝ) ≤ (u : ℚ) ∧ ((u : ℚ) : ℝ) < 1 := ⟨by exact_mod_cast u.2.1, by exact_mod_cast u.2.2⟩

namespace Mir
variable (m : Mir x a X') (h : Pa x a)
include m h

/-- Almost all heights. -/
theorem heights (hr : r ∈ segJumps x 0 a) : ∀ᵐ h' ∂volume.restrict (Ioo 0 (jump x r)),
    circleTime X' (lineTime x a - circleTime x r 0) (jump x r - h') = lineTime x a - circleTime x r h' := by
  obtain ⟨hr1, hr2⟩ := h.mem_seg.1 hr
  have hl : 0 < jump x r := hr1
  refine ae_eq_of_dense hl (fun u hu v hv huv => ?_) (fun u hu v hv huv => tsub_le_tsub_left (h.circle_anti hr1 hu.1.le huv hv.2.le) _) fun u _ => ?_
  · obtain ⟨t, ht1, ht2⟩ := m.seen r hr
    refine csInf_le_csInf (OrderBot.bddBelow _) ⟨t, ht1, ht2.trans_le (by linarith [hv.2])⟩ fun t ht => ⟨ht.1, ht.2.trans_le (by linarith)⟩
  · rw [← m.circ r hr u]
    congr 1
    ring

/-- The descent begins and ends where it should. -/
theorem zero (hr : r ∈ segJumps x 0 a) : circleTime X' (lineTime x a - circleTime x r 0) 0 = lineTime x a - r := by
  have h1 := m.circ r hr ⟨0, le_rfl, one_pos⟩
  simp only [Rat.cast_zero, zero_mul, sub_zero, one_mul] at h1
  rw [h1, h.circle_top (h.mem_seg.1 hr).1]

/-- Almost all positions of the line. -/
theorem lines : ∀ᵐ y ∂volume.restrict (Ioo 0 a), lineTime X' (a - y) = lineTime x a - lineTime x y := by
  have key : ∀ᵐ y ∂volume.restrict (Ioo 0 a), lineTime X' y = lineTime x a - lineTime x (a - y) := by
    refine ae_eq_of_dense h.pos (fun u hu v hv huv => ?_) (fun u hu v hv huv => tsub_le_tsub_left ?_ _) fun u hu => ?_
    · obtain ⟨w, -, hw, -⟩ := exists_u h.pos hv.2 hv.1.le le_rfl
      obtain ⟨t, ht⟩ := (m.line w).1
      have ht' : X' t < -(((w : ℚ) : ℝ) * a) := ht
      refine csInf_le_csInf (OrderBot.bddBelow _) ⟨t, show X' t < -v by linarith⟩ fun t (ht : X' t < -v) =>
        show X' t < -u by linarith
    · rcases huv.eq_or_lt with rfl | h1
      · exact le_rfl
      · exact (h.line_lt (by linarith [hv.2] : 0 ≤ a - v) (by linarith)).le
    · have h1 := (m.line ⟨1 - u, by linarith [u.2.2], by linarith⟩).2
      push_cast at h1
      rw [h1]
      congr 2
      ring
  rw [ae_restrict_iff' measurableSet_Ioo] at key ⊢
  filter_upwards [(Measure.measurePreserving_sub_left volume a).quasiMeasurePreserving.ae key] with y hy hy'
  have := hy ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
  rwa [sub_sub_cancel] at this

omit m in
theorem inf_le_left (hr : r ∈ jumps x) : infOn x 0 r ≤ Function.leftLim x r := by
  have h0 : 0 < r := Pf.S27_F1.pos_of_jump (x := x) (ne_of_gt hr)
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  refine ge_of_tendsto (h.left_tendsto r) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using csInf_le (h.bdd r) (mem_image_of_mem x ⟨zero_le, le_of_lt ht⟩)

/-- Below the reflected coordinate: the position is passed before the reflected time. -/
theorem line_low (hr : r ∈ segJumps x 0 a) {u : Qu} (hu : ((u : ℚ) : ℝ) * a < a - lineCoord x r) :
    ∃ t < lineTime x a - circleTime x r 0, X' t < -(((u : ℚ) : ℝ) * a) := by
  obtain ⟨hr1, hr2⟩ := h.mem_seg.1 hr
  set y : ℝ := (1 - ((u : ℚ) : ℝ)) * a with hy
  have hy0 : 0 ≤ y := mul_nonneg (by linarith [(u_mem u).2]) h.pos.le
  have hya : y ≤ a := by nlinarith [(u_mem u).1, h.pos]
  have hyb : -y < infOn x 0 r := by
    have : lineCoord x r = -infOn x 0 r := rfl
    rw [hy]; linarith
  have h1 := h.at_line hy0
  have h2 := inf_le_left h hr1
  have h3 : r < lineTime x y := by
    by_contra hc
    have := csInf_le (h.bdd r) (mem_image_of_mem x (⟨zero_le, not_lt.1 hc⟩ : lineTime x y ∈ Icc 0 r))
    rw [h1] at this
    exact absurd this (not_le.2 hyb)
  have h4 : circleTime x r 0 < lineTime x y := by
    refine lt_of_le_of_ne (Pa.circle_le h3.le (by rw [h1]; linarith)) fun he => ?_
    have := h.at_circle hr1 ⟨le_rfl, le_of_lt hr1⟩
    rw [he, h1] at this
    linarith
  have h5 : lineTime x y ≤ lineTime x a := by
    rcases hya.eq_or_lt with he | he
    · rw [he]
    · exact (h.line_lt hy0 he).le
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt (m.line u).1
    (show lineTime X' _ < lineTime x a - circleTime x r 0 by rw [(m.line u).2]; exact tsub_lt_tsub_left_of_le h5 h4)
  exact ⟨t, ht', ht⟩

/-- Above the reflected coordinate: the position is not passed before the reflected time. -/
theorem line_up (hr : r ∈ segJumps x 0 a) {u : Qu} (hu : a - lineCoord x r < ((u : ℚ) : ℝ) * a) :
    ∀ t ≤ lineTime x a - circleTime x r 0, -(((u : ℚ) : ℝ) * a) ≤ X' t := by
  obtain ⟨hr1, hr2⟩ := h.mem_seg.1 hr
  intro t ht
  refine Pa.before_line (ht.trans_lt ?_)
  rw [(m.line u).2]
  have h1 : infOn x 0 r < -((1 - ((u : ℚ) : ℝ)) * a) := by
    have : lineCoord x r = -infOn x 0 r := rfl
    linarith
  obtain ⟨_, ⟨w, hw, rfl⟩, h2⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem x (⟨le_rfl, zero_le⟩ : (0 : ℝ≥0) ∈ Icc 0 r)⟩ h1
  exact (tsub_lt_tsub_left_of_le (h.circle_lt_S hr1 hr2).le (h.circle_lt_top hr1)).trans_le
    (tsub_le_tsub_left ((Pa.line_le h2).trans hw.2) _)

omit m in
theorem coord_pos (hr : r ∈ segJumps x 0 a) : 0 < lineCoord x r ∧ lineCoord x r ≤ a := by
  obtain ⟨hr1, hr2⟩ := h.mem_seg.1 hr
  have h0 : 0 < r := Pf.S27_F1.pos_of_jump (x := x) (ne_of_gt hr1)
  constructor
  · obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (h.core.line_passage 0 le_rfl).1 (show lineTime x 0 < r by rw [h.line0]; exact h0)
    have h1 := csInf_le (h.bdd r) (mem_image_of_mem x (⟨zero_le, htr.le⟩ : t ∈ Icc 0 r))
    have h2 : x t < -0 := ht
    rw [neg_zero] at h2
    exact neg_pos.2 (h1.trans_lt h2)
  · refine neg_le.1 (le_csInf ⟨_, mem_image_of_mem x (⟨le_rfl, zero_le⟩ : (0 : ℝ≥0) ∈ Icc 0 r)⟩ ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact Pa.before_line (ht.2.trans_lt hr2)

theorem bdd (hr : r ∈ segJumps x 0 a) : BddBelow (X' '' Icc 0 (lineTime x a - circleTime x r 0)) := by
  obtain ⟨h1, h2⟩ := coord_pos h hr
  obtain ⟨u, -, hu, -⟩ := exists_u h.pos (show a - lineCoord x r < a by linarith) (by linarith) le_rfl
  refine ⟨-(((u : ℚ) : ℝ) * a), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact m.line_up h hr hu t ht.2

/-- **The line coordinate is reflected.** -/
theorem coord (hr : r ∈ segJumps x 0 a) : lineCoord X' (lineTime x a - circleTime x r 0) = a - lineCoord x r := by
  obtain ⟨h1, h2⟩ := coord_pos h hr
  have hne : (X' '' Icc 0 (lineTime x a - circleTime x r 0)).Nonempty := ⟨_, mem_image_of_mem X' ⟨le_rfl, zero_le⟩⟩
  have hlow : ∀ u : Qu, (∃ t < lineTime x a - circleTime x r 0, X' t < -(((u : ℚ) : ℝ) * a)) →
      ((u : ℚ) : ℝ) * a < lineCoord X' (lineTime x a - circleTime x r 0) := fun u ⟨t, ht, ht'⟩ =>
    lt_neg.1 ((csInf_le (m.bdd h hr) (mem_image_of_mem X' ⟨zero_le, ht.le⟩)).trans_lt ht')
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_of_forall_lt fun c hc => ?_)
  · obtain ⟨u, -, hu, hu'⟩ := exists_u h.pos (show a - lineCoord x r < min c a from lt_min hc (by linarith)) (by linarith) (min_le_right _ _)
    refine lt_of_le_of_lt (neg_le.1 (le_csInf hne ?_)) (hu'.trans_le (min_le_left _ _))
    rintro _ ⟨t, ht, rfl⟩
    exact m.line_up h hr hu t ht.2
  · rcases h2.eq_or_lt with h3 | h3
    · have h4 := (m.line ⟨0, le_rfl, one_pos⟩)
      have h5 := hlow ⟨0, le_rfl, one_pos⟩ (by
        obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt h4.1 (show lineTime X' _ < lineTime x a - circleTime x r 0 by
          rw [h4.2]
          simp only [Rat.cast_zero, sub_zero, one_mul, tsub_self]
          exact tsub_pos_of_lt (h.circle_lt_S (h.mem_seg.1 hr).1 (h.mem_seg.1 hr).2))
        exact ⟨t, ht', ht⟩)
      simp only [Rat.cast_zero, zero_mul] at h5
      linarith
    · obtain ⟨u, -, hu, hu'⟩ := exists_u h.pos (show max c 0 < a - lineCoord x r from max_lt hc (by linarith)) (le_max_right _ _) (by linarith)
      exact (le_max_left _ _).trans_lt (hu.trans (hlow u (m.line_low h hr hu')))

end Mir

end MoT.S33M3
