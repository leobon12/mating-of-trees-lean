import MoT.S33P3BF
import MoT.S33P2A

/-!
# 33.P3b, part I: gluing the segments (deterministic)

The intervals `(l i, l i + a i)` are ordered by the labels `v i`; the descent of every jump lies over one of them and their durations fill the time
(33.P2). Then the concatenation `val` of the segments read backwards, with a final entry `(w i, δ i)` for each, is the list by disconnection (`glue`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip

variable {𝓓 S I : Type*} [MeasurableSpace 𝓓] [MeasurableSpace S] {x : ℝ≥0 → ℝ} {v : I → ℝ≥0} {l a : I → ℝ}

/-- What the gluing needs of the path and the intervals. -/
structure Lay (x : ℝ≥0 → ℝ) (v : I → ℝ≥0) (l a : I → ℝ) : Prop where
  good : IsGoodPath x
  nonneg : ∀ i, 0 ≤ l i
  pos : ∀ i, 0 < a i
  inj : Function.Injective v
  order : ∀ i j, v i < v j → l i + a i ≤ l j
  cover : ∀ r ∈ jumps x, ∃ i, lineTime x (l i) < r ∧ circleTime x r 0 < lineTime x (l i + a i)
  fill : ∀ y : ℝ, 0 ≤ y → HasSum (fun i => (lineTime x (min (l i + a i) y) : ℝ) - lineTime x (min (l i) y)) (lineTime x y)

namespace Lay

theorem mono (h : Lay x v l a) (i : I) : lineTime x (l i) ≤ lineTime x (l i + a i) :=
  S33P2.lineTime_mono h.good (le_add_of_nonneg_right (h.pos i).le)

theorem start (h : Lay x v l a) (i : I) :
    lineTime x (l i) = (∑' j, if v j < v i then ((segDur x (l j) (a j) : ℝ≥0) : ℝ≥0∞) else 0).toNNReal := by
  have h1 : HasSum (fun j => (((if v j < v i then segDur x (l j) (a j) else 0 : ℝ≥0)) : ℝ)) (lineTime x (l i)) := by
    refine (h.fill (l i) (h.nonneg i)).congr_fun fun j => ?_
    rcases lt_trichotomy (v j) (v i) with h2 | h2 | h2
    · have h3 := h.order j i h2
      rw [ite_eq_left h2, min_eq_left h3, min_eq_left ((le_add_of_nonneg_right (h.pos j).le).trans h3), segDur, NNReal.coe_sub (h.mono j)]
    · rw [ite_eq_right (h2 ▸ lt_irrefl _), h.inj h2, min_eq_right (le_add_of_nonneg_right (h.pos i).le), min_self, sub_self, NNReal.coe_zero]
    · have h3 : l i ≤ l j := (le_add_of_nonneg_right (h.pos i).le).trans (h.order i j h2)
      rw [ite_eq_right h2.not_gt, min_eq_right h3, min_eq_right (h3.trans (le_add_of_nonneg_right (h.pos j).le)), sub_self, NNReal.coe_zero]
  have h2 := (ENNReal.hasSum_coe.2 (NNReal.hasSum_coe.1 h1)).tsum_eq
  rw [← ENNReal.toNNReal_coe (lineTime x (l i)), ← h2]
  congr 1
  refine tsum_congr fun j => ?_
  split_ifs <;> rfl

theorem uniq (h : Lay x v l a) {r : ℝ≥0} {i j : I} (hi : lineTime x (l i) < r ∧ r < lineTime x (l i + a i))
    (hj : lineTime x (l j) < r ∧ r < lineTime x (l j + a j)) : i = j := by
  rcases lt_trichotomy (v i) (v j) with h1 | h1 | h1
  · exact absurd (hi.2.trans_le (S33P2.lineTime_mono h.good (h.order i j h1))) (not_lt.2 hj.1.le)
  · exact h.inj h1
  · exact absurd (hj.2.trans_le (S33P2.lineTime_mono h.good (h.order j i h1))) (not_lt.2 hi.1.le)

/-- `r ≤ τ_r(0)`. -/
theorem le_circle (h : Lay x v l a) {r : ℝ≥0} (hr : r ∈ jumps x) : r ≤ circleTime x r 0 := (S33P2.jump_inside h.good hr).2.1

theorem inside (h : Lay x v l a) {r : ℝ≥0} {i : I} (hr : r ∈ segJumps x (l i) (a i)) : circleTime x r 0 ≤ lineTime x (l i + a i) := by
  obtain ⟨j, h1, h2⟩ := h.cover r hr.1
  rw [h.uniq hr.2 ⟨h1, (h.le_circle hr.1).trans_lt h2⟩]
  exact h2.le

/-- Every jump lies over exactly one interval. -/
theorem sum_seg (h : Lay x v l a) (G : ℝ≥0 → ℝ≥0∞) : ∑' i, ∑' r : segJumps x (l i) (a i), G r = ∑' r : jumps x, G r := by
  have hb : Function.Bijective fun q : Σ i, segJumps x (l i) (a i) => (⟨q.2, q.2.2.1⟩ : jumps x) := by
    constructor
    · rintro ⟨i, r, hr⟩ ⟨j, s, hs⟩ he
      obtain rfl : r = s := congrArg Subtype.val he
      obtain rfl := h.uniq hr.2 hs.2
      rfl
    · rintro ⟨r, hr⟩
      obtain ⟨i, h1, h2⟩ := h.cover r hr
      exact ⟨⟨i, r, hr, h1, (h.le_circle hr).trans_lt h2⟩, rfl⟩
  rw [← (Equiv.ofBijective _ hb).tsum_eq, ENNReal.tsum_sigma']
  rfl

/-- **The gluing.** -/
theorem glue (h : Lay x v l a) {φ : 𝓓 → S} (hφ : Measurable φ) (D : ℝ≥0 → 𝓓) (w : I → ℝ) (δ : I → S)
    (hn : ∀ k, (Measure.sum fun i => Measure.dirac ((v i, w i, δ i, dn φ (backRec x D (l i) (a i))) : Pnt S)) (block0 S k) ≠ ⊤)
    {A : Set (ℝ≥0 × ℝ × S)} (hA : MeasurableSet A) :
    val A (Measure.sum fun i => Measure.dirac ((v i, w i, δ i, dn φ (backRec x D (l i) (a i))) : Pnt S)) =
      (∑' r : jumps x, A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞) (circleTime x r 0, jump x r, φ (D r))) +
        ∑' i, A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞) (lineTime x (l i + a i), w i, δ i) := by
  have hdn : ∀ i, dn φ (backRec x D (l i) (a i)) = (segDur x (l i) (a i), Measure.sum fun r : segJumps x (l i) (a i) =>
      Measure.dirac (lineTime x (l i + a i) - circleTime x r 0, jump x r, φ (D r))) := fun i => dn_sum φ hφ _ _ _ _
  have hlf : ∀ i, LFin (dn φ (backRec x D (l i) (a i))).2 := fun i => by
    rw [hdn]
    exact lfin_jumps h.good.cadlag (fun r hr => hr.1) (T := lineTime x (l i + a i)) (fun r hr => le_of_lt hr.2.2)
      (fun r => lineTime x (l i + a i) - circleTime x r 0) fun r => φ (D r)
  have hT : ∀ i, (dn φ (backRec x D (l i) (a i))).1 = segDur x (l i) (a i) := fun i => rfl
  rw [val_eq (fun i => ((v i, w i, δ i, dn φ (backRec x D (l i) (a i))) : Pnt S)) hn hlf hA (st := fun i => lineTime x (l i)) h.start, add_comm]
  have h1 : Measurable (A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞)) := _root_.measurable_one.indicator hA
  congr 1
  · rw [← h.sum_seg fun r => A.indicator 1 (circleTime x r 0, jump x r, φ (D r))]
    refine tsum_congr fun i => ?_
    simp only [hdn]
    rw [lintegral_sum_measure]
    refine tsum_congr fun r => ?_
    have hm : Measurable fun q : ℝ≥0 × ℝ × S => A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞) (lineTime x (l i) + (segDur x (l i) (a i) - q.1), q.2) :=
      h1.comp ((measurable_const.add (measurable_const.sub measurable_fst)).prodMk measurable_snd)
    rw [lintegral_dirac' _ hm]
    have e1 := h.inside r.2
    have e2 : lineTime x (l i) ≤ circleTime x r 0 := r.2.2.1.le.trans (h.le_circle r.2.1)
    have e : lineTime x (l i) + (segDur x (l i) (a i) - (lineTime x (l i + a i) - circleTime x r 0)) = circleTime x r 0 := by
      have e3 : segDur x (l i) (a i) - (lineTime x (l i + a i) - circleTime x r 0) = circleTime x r 0 - lineTime x (l i) := by
        rw [segDur]
        refine NNReal.coe_injective ?_
        rw [NNReal.coe_sub (tsub_le_tsub_left e2 _), NNReal.coe_sub (h.mono i), NNReal.coe_sub e1, NNReal.coe_sub e2]
        ring
      rw [e3, add_tsub_cancel_of_le e2]
    simp only [e]
  · refine tsum_congr fun i => ?_
    simp only [hT, segDur, add_tsub_cancel_of_le (h.mono i)]

end Lay

end MoT.S33P3B
