import MoT.ZipCode

/-!
# Piece 35.Z2b, part C: two codes of one side which agree on countably many Borel functions are equal

No probability. The paths are compared at rational times, the marks through a Borel map `N` into the fields which reads both lists of marks
(`mk (N d) = d`): a jump is alone among the jumps above a rational size in a rational interval, so the marked jump measure shows its mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2B

open MoT.For MoT.Zip

variable {γ : ℝ}

theorem jump_le {y : ℝ → ℝ} (hy : IsCadlag y) {p q l ε : ℝ} (h : ∀ w ∈ Ioo p q, y w ∈ Metric.closedBall l (ε / 2)) {t : ℝ}
    (ht : t ∈ Ioo p q) : |Lev.jump y t| ≤ ε := by
  obtain ⟨m, hm⟩ := hy.2 t
  have h1 : m ∈ Metric.closedBall l (ε / 2) :=
    Metric.isClosed_closedBall.mem_of_tendsto hm (Filter.mem_of_superset (Ioo_mem_nhdsLT ht.1) fun w hw => h w ⟨hw.1, hw.2.trans ht.2⟩)
  have h2 := h t ht
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h1 h2
  unfold Lev.jump
  rw [leftLim_eq_of_tendsto hm, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A time has a rational neighbourhood without other jumps above a given size. -/
theorem isolate {y : ℝ → ℝ} (hy : IsCadlag y) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℚ, (a : ℝ) < r ∧ r < b ∧ ∀ t ∈ Ioo (a : ℝ) b, t ≠ r → |Lev.jump y t| ≤ ε := by
  obtain ⟨l, hl⟩ := hy.2 r
  have hr : Tendsto y (𝓝[>] r) (𝓝 (y r)) := hy.1 r
  have h1 := hl (Metric.closedBall_mem_nhds l (half_pos hε))
  have h2 := hr (Metric.closedBall_mem_nhds (y r) (half_pos hε))
  obtain ⟨p, hp, hp'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (sub_one_lt r)).1 h1
  obtain ⟨q, hq, hq'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one r)).1 h2
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (mem_Iio.1 hp)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (mem_Ioi.1 hq)
  refine ⟨a, b, ha', hb, fun t ht hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact jump_le hy (fun w hw => hp' hw) ⟨ha.trans ht.1, h⟩
  · exact jump_le hy (fun w hw => hq' hw) ⟨h, ht.2.trans hb'⟩

/-- The marked jump measure shows the mark of an isolated jump. -/
theorem mark_test {s : SideCode γ} {r : ℝ} (hr : r ∈ falls s.path) {a b ε : ℝ} (hab : r ∈ Ioo a b) (hε : ε < -Lev.jump s.path r)
    (hi : ∀ t ∈ Ioo a b, t ≠ r → |Lev.jump s.path t| ≤ ε) {B : Set (RDisk γ)} (hB : MeasurableSet B) :
    s.list (Ioo a b ×ˢ (Ioi ε ×ˢ B)) ≠ 0 ↔ s.mark r ∈ B := by
  have hm : MeasurableSet (Ioo a b ×ˢ (Ioi ε ×ˢ B)) := measurableSet_Ioo.prod (measurableSet_Ioi.prod hB)
  unfold SideCode.list
  rw [Measure.sum_apply _ hm, Ne, ENNReal.tsum_eq_zero, not_forall]
  constructor
  · rintro ⟨t, ht⟩
    rw [Measure.dirac_apply' _ hm] at ht
    have h1 := mem_of_indicator_ne_zero ht
    have h2 : (t : ℝ) = r := by
      by_contra hne
      have h3 := hi t h1.1 hne
      have h4 : ε < -Lev.jump s.path t := h1.2.1
      linarith [neg_le_abs (Lev.jump s.path t)]
    rw [← h2]; exact h1.2.2
  · intro h
    refine ⟨⟨r, hr⟩, ?_⟩
    rw [Measure.dirac_apply' _ hm, indicator_of_mem]
    · exact one_ne_zero
    · exact ⟨hab, hε, h⟩

theorem path_eq {y y' : ℝ → ℝ} (hy : IsCadlag y) (hy' : IsCadlag y') (h : ∀ q : ℚ, y q = y' q) : y = y' := by
  funext t
  refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝[>] t) (show Tendsto y _ _ from hy.1 t) (show Tendsto y' _ _ from hy'.1 t) ?_
  intro hcon
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 hcon
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (mem_Ioi.1 hb)
  exact hsub ⟨h1, h2⟩ (h q)

/-- **Two codes of one side are equal** if the countably many tests agree. -/
theorem side_eq {N : RDisk γ → HField} (hN : Measurable N) {S : ℕ → Set HField} (hS : ∀ n, MeasurableSet (S n))
    (sep : ∀ g g', (∀ n, g ∈ S n ↔ g' ∈ S n) → g = g') {s s' : SideCode γ} (hs : IsCadlag s.path) (hs' : IsCadlag s'.path)
    (hq : ∀ q : ℚ, s.path q = s'.path q)
    (hm : ∀ (a b ε : ℚ) (n : ℕ), s.list (Ioo (a : ℝ) b ×ˢ (Ioi (ε : ℝ) ×ˢ (N ⁻¹' S n))) = s'.list (Ioo (a : ℝ) b ×ˢ (Ioi (ε : ℝ) ×ˢ (N ⁻¹' S n))))
    (r : ∀ t, RDisk.mk γ (N (s.mark t)) = s.mark t) (r' : ∀ t, RDisk.mk γ (N (s'.mark t)) = s'.mark t)
    (o : ∀ t, t ∉ falls s.path → s.mark t = default) (o' : ∀ t, t ∉ falls s'.path → s'.mark t = default) : s = s' := by
  have hp := path_eq hs hs' hq
  refine SideCode.ext hp (funext fun t => ?_)
  by_cases ht : t ∈ falls s.path
  · have ht' : t ∈ falls s'.path := by rw [← hp]; exact ht
    have h0 : 0 < -Lev.jump s.path t := neg_pos.2 ht
    obtain ⟨ε, e1, e2⟩ := exists_rat_btwn h0
    obtain ⟨a, b, h1, h2, h3⟩ := isolate hs t e1
    have key : N (s.mark t) = N (s'.mark t) := sep _ _ fun n => by
      have k1 := mark_test ht ⟨h1, h2⟩ e2 h3 (hN (hS n))
      have k2 := mark_test ht' ⟨h1, h2⟩ (by rw [← hp]; exact e2) (by rw [← hp]; exact h3) (hN (hS n))
      rw [hm a b ε n] at k1
      exact k1.symm.trans k2
    rw [← r t, key, r' t]
  · rw [o t ht, o' t (by rw [← hp]; exact ht)]

end MoT.S35Z2B
