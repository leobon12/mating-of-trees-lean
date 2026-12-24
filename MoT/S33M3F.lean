import MoT.Pf.S27_F1a
import MoT.S33M3B

/-!
# 33.M3, part F: the forward record of a good path stopped at `τ_a`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C MoT.Zip

/-- What is used of the path: it is good, the passage times are exact, it goes below `0` at once. -/
structure Pa (x : ℝ≥0 → ℝ) (a : ℝ) : Prop where
  good : IsGoodPath x
  core : IsLooptreeCore x
  pos : 0 < a
  line0 : lineTime x 0 = 0

variable {x : ℝ≥0 → ℝ} {a : ℝ} {r s t : ℝ≥0}

namespace Pa
variable (h : Pa x a)
include h

theorem at_line {b : ℝ} (hb : 0 ≤ b) : x (lineTime x b) = -b := (h.core.line_passage b hb).2

omit h in
theorem before_line {b : ℝ} (ht : t < lineTime x b) : -b ≤ x t := not_lt.1 fun hc => absurd (csInf_le (OrderBot.bddBelow {t | x t < -b}) hc) (not_le.2 ht)

omit h in
theorem line_le {b : ℝ} (ht : x t < -b) : lineTime x b ≤ t := csInf_le (OrderBot.bddBelow _) ht

theorem line_lt {b b' : ℝ} (hb : 0 ≤ b) (hbb : b < b') : lineTime x b < lineTime x b' := by
  have h1 := h.at_line hb
  have h2 := h.at_line (hb.trans hbb.le)
  refine lt_of_le_of_ne (line_le (by rw [h2]; linarith)) fun he => ?_
  rw [he, h2] at h1
  linarith

/-- The passage of the line before `τ_a` is seen before `τ_a`. -/
theorem line_seen {b : ℝ} (hb : 0 ≤ b) (hba : b < a) : ∃ t, x t < -b ∧ t < lineTime x a :=
  exists_lt_of_csInf_lt (h.core.line_passage b hb).1 (h.line_lt hb hba)

theorem bdd (t : ℝ≥0) : BddBelow (x '' Icc 0 t) := (isBounded_image_of_isCadlag_of_isCompact h.good.cadlag isCompact_Icc).bddBelow

theorem mem_seg : r ∈ segJumps x 0 a ↔ r ∈ jumps x ∧ r < lineTime x a := by
  rw [segJumps, mem_ofPred_eq, h.line0, zero_add]
  exact and_congr_right fun hr => ⟨fun h => h.2, fun h => ⟨pos_of_jump (x := x) (ne_of_gt hr), h⟩⟩

theorem left_tendsto (r : ℝ≥0) : Tendsto x (𝓝[<] r) (𝓝 (Function.leftLim x r)) := tendsto_left h.good.cadlag r

/-- A jump before `τ_a` starts strictly above `-a`. -/
theorem left_gt (hr : r ∈ jumps x) (hrS : r < lineTime x a) : -a < Function.leftLim x r := by
  have h0 : 0 < r := pos_of_jump (x := x) (ne_of_gt hr)
  refine lt_of_le_of_lt (le_csInf ⟨_, mem_image_of_mem x (⟨le_rfl, h0⟩ : (0 : ℝ≥0) ∈ Ico 0 r)⟩ ?_) (h.good.strict r hr 0 h0)
  rintro _ ⟨t, ht, rfl⟩
  exact before_line (ht.2.trans hrS)

theorem at_circle (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) :
    x (circleTime x r u) = Function.leftLim x r + u := (h.core.circle_passage r hr u hu).2

theorem circle_ge (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) : r ≤ circleTime x r u :=
  le_csInf (h.core.circle_passage r hr u hu).1 fun _ ht => ht.1

omit h in
theorem circle_le {u : ℝ} (hrt : r ≤ t) (ht : x t < Function.leftLim x r + u) : circleTime x r u ≤ t :=
  csInf_le (OrderBot.bddBelow _) ⟨hrt, ht⟩

omit h in
theorem before_circle {u : ℝ} (hrt : r ≤ t) (ht : t < circleTime x r u) : Function.leftLim x r + u ≤ x t :=
  not_lt.1 fun hc => absurd (circle_le hrt hc) (not_le.2 ht)

theorem circle_lt (hr : r ∈ jumps x) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ jump x r) : circleTime x r v < circleTime x r u := by
  have h1 := h.at_circle hr ⟨hu, huv.le.trans hv⟩
  have h2 := h.at_circle hr ⟨hu.trans huv.le, hv⟩
  refine lt_of_le_of_ne (circle_le (h.circle_ge hr ⟨hu, huv.le.trans hv⟩) (by rw [h1]; linarith)) fun he => ?_
  rw [he, h1] at h2
  linarith

theorem circle_anti (hr : r ∈ jumps x) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ jump x r) : circleTime x r v ≤ circleTime x r u := by
  rcases huv.eq_or_lt with rfl | h1
  · exact le_rfl
  · exact (h.circle_lt hr hu h1 hv).le

/-- The whole descent is before `τ_a`. -/
theorem circle_lt_S (hr : r ∈ jumps x) (hrS : r < lineTime x a) : circleTime x r 0 < lineTime x a := by
  have h1 := h.left_gt hr hrS
  have h2 := h.at_line h.pos.le
  refine lt_of_le_of_ne (circle_le hrS.le (by rw [h2]; linarith)) fun he => ?_
  have := h.at_circle hr ⟨le_rfl, le_of_lt hr⟩
  rw [he, h2] at this
  linarith

theorem circle_top (hr : r ∈ jumps x) : circleTime x r (jump x r) = r := by
  have h0 : 0 ≤ jump x r := le_of_lt hr
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (h.circle_ge hr ⟨h0, le_rfl⟩)
  have h1 := h.good.fall r hr (c - r) (tsub_pos_of_lt hc)
  rw [add_tsub_cancel_of_le hc.le] at h1
  obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem x (⟨le_rfl, hc.le⟩ : r ∈ Icc r c)⟩ h1
  have h3 : x t < Function.leftLim x r + jump x r := by rw [jump]; linarith
  refine lt_of_le_of_ne ((circle_le ht.1 h3).trans ht.2) fun he => ?_
  have h4 := h.at_circle hr ⟨h0, le_rfl⟩
  have h5 : t = c := le_antisymm ht.2 (he ▸ circle_le ht.1 h3)
  rw [he, ← h5] at h4
  linarith

theorem circle_lt_top (hr : r ∈ jumps x) : r < circleTime x r 0 := by
  have := h.circle_lt hr le_rfl hr le_rfl
  rwa [h.circle_top hr] at this

/-- The passages of a circle are seen before `τ_a`. -/
theorem circle_seen (hr : r ∈ jumps x) (hrS : r < lineTime x a) :
    ∃ t, r ≤ t ∧ x t < Function.leftLim x r ∧ t < lineTime x a := by
  obtain ⟨t, ht, htS⟩ := exists_lt_of_csInf_lt (h.core.circle_passage r hr 0 ⟨le_rfl, le_of_lt hr⟩).1 (h.circle_lt_S hr hrS)
  exact ⟨t, ht.1, by simpa using ht.2, htS⟩

theorem reg (d : ℝ≥0) : Reg x d := fun s _ => ⟨h.good.cadlag.isRightContinuous s, h.good.cadlag.tendsto_nhdsLT s⟩

end Pa

/-! ## The forward record -/

theorem dinf_congr {A A' : Set ℝ≥0} {d : ℝ≥0} (h : ∀ t < d, (t ∈ A ↔ t ∈ A')) : dinf A d = dinf A' d :=
  iInf_congr fun k => by
    by_cases hk : q k < d
    · by_cases h1 : q k ∈ A
      · rw [ite_eq_left ⟨h1, hk⟩, ite_eq_left ⟨(h _ hk).1 h1, hk⟩]
      · rw [ite_eq_right fun h2 => h1 h2.1, ite_eq_right fun h2 => h1 ((h _ hk).2 h2.1)]
    · rw [ite_eq_right fun h2 => hk h2.2, ite_eq_right fun h2 => hk h2.2]

theorem Ll_congr {y y' : ℝ≥0 → ℝ} {d : ℝ≥0} (hy : ∀ t < d, y t = y' t) (hs : s < d) : Ll y s = Ll y' s := by
  have h1 : ∀ n, dn n s ≤ s := fun n => by
    rcases eq_zero_or_pos s with rfl | h0
    · simp [dn]
    · have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
      exact ((div_lt_iff₀ h2).2 (Nat.lt_ceil.1 (Nat.sub_lt (Nat.ceil_pos.2 (mul_pos h0 h2)) one_pos))).le
  exact congrArg (limUnder atTop) (funext fun n => hy _ ((h1 n).trans_lt hs))

theorem CT_congr {y y' : ℝ≥0 → ℝ} {d : ℝ≥0} (hy : ∀ t < d, y t = y' t) (hs : s < d) (u : ℝ) : CT y d s u = CT y' d s u := by
  unfold CT
  rw [Ll_congr hy hs]
  exact congrArg _ (dinf_congr fun t ht => by simp only [mem_ofPred_eq, hy t ht])

theorem LT_congr {y y' : ℝ≥0 → ℝ} {d : ℝ≥0} (hy : ∀ t < d, y t = y' t) (b : ℝ) : LT y d b = LT y' d b := by
  unfold LT
  rw [dinf_congr (A' := {t | y' t < -b}) fun t ht => by simp only [mem_ofPred_eq, hy t ht]]

/-- What happens before the end is seen along the dense sequence. -/
theorem Reg.seen {y : ℝ≥0 → ℝ} {d : ℝ≥0} (h : Reg y d) {c : ℝ} (hst : s ≤ t) (ht : t < d) (hc : y t < c) :
    ∃ k, s ≤ q k ∧ q k < d ∧ y (q k) < c := by
  obtain ⟨b, hb, hb'⟩ := h.right_open ht hc
  obtain ⟨k, h1, h2⟩ := exists_q (lt_min hb ht)
  exact ⟨k, hst.trans h1.le, h2.trans_le (min_le_right _ _), hb' ⟨h1, h2.trans_le (min_le_left _ _)⟩⟩

namespace Pa
variable (h : Pa x a)
include h

theorem LT_line {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : LT x (lineTime x a) b = lineTime x b := by
  rcases hba.eq_or_lt with rfl | h1
  · exact LT_top fun t ht => before_line ht
  · exact LT_eq (h.reg _) (h.line_seen hb h1)

theorem CT_circle (hr : r ∈ segJumps x 0 a) {u : ℝ} (hu : 0 ≤ u) : CT x (lineTime x a) r u = circleTime x r u := by
  obtain ⟨hr1, hr2⟩ := h.mem_seg.1 hr
  obtain ⟨t, h1, h2, h3⟩ := h.circle_seen hr1 hr2
  exact CT_eq (h.reg _) (pos_of_jump (x := x) (ne_of_gt hr1)) ⟨t, h1, by linarith, h3⟩

end Pa

end MoT.S33M3
