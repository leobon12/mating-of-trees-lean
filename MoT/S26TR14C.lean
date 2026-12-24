import MoT.S26TR14A
import MoT.S26TR14B
import MoT.S25FL9B
import MoT.S31B1H

/-!
# 26.Tr14, part C: for the two-sided motion the bad levels are null

Every time `t` with one-sided minima is seen from a rational cut next to it: forwards from a cut before `t`, or in the path read backwards from a
cut after `t`. The path read backwards is `isPlanarBM_reverse`, for a finite time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S26TR14

open MoT.Lev MoT.Sfc MoT.Pf.S02_C0

/-- The path from the cut `a`, forwards. -/
def fwd (z : ℝ → ℝ × ℝ) (a : ℝ) (u : ℝ≥0) : ℝ × ℝ := z (a + u) - z a

/-- The path from the cut `a + N`; until the time `N` it runs backwards, afterwards forwards again. -/
def bwd (z : ℝ → ℝ × ℝ) (a : ℝ) (N u : ℝ≥0) : ℝ × ℝ := -(fwd z a (max u N) - fwd z a (N - min u N))

theorem bwd_eq (z : ℝ → ℝ × ℝ) (a : ℝ) {N u : ℝ≥0} (h : u ≤ N) : bwd z a N u = z (a + N - u) - z (a + N) := by
  rw [bwd, max_eq_right h, min_eq_left h, fwd, fwd, NNReal.coe_sub h, add_sub_assoc]; abel

/-- The bad levels of the coordinate `b`, over all rational cuts. -/
def cutLevels (z : ℝ → ℝ × ℝ) (b : Bool) : Set ℝ :=
  (⋃ q : ℚ, (fun y => y - cr b (z q)) ⁻¹' oneSided b (fwd z q)) ∪
    ⋃ q : ℚ × ℕ, (fun y => y - cr b (z (q.1 + (q.2 : ℝ≥0)))) ⁻¹' oneSided b (bwd z q.1 q.2)

theorem exists_step {x : ℝ} (hx : 0 < x) : ∃ n, (stepAt n : ℝ) < x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  exact ⟨n, by simpa [stepAt] using hn⟩

/-- **A bad level is seen from a rational cut.** -/
theorem bad_subset (z : ℝ → ℝ × ℝ) (b : Bool) : Bad (fun u => cr b (z u)) (fun u => cr (!b) (z u)) ⊆ cutLevels z b := by
  rintro c ⟨t, q, p, hq, hp, hc, h1, h2⟩
  dsimp only at hc h1 h2
  rcases lt_or_gt_of_ne hq with hqt | hqt
  · -- a cut before `t`
    refine Or.inl ?_
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℚ, (if p < t then max p q else q) < r ∧ (r : ℝ) < t :=
      exists_rat_btwn (by split_ifs with h; exacts [max_lt h hqt, hqt])
    have hqr : q < r := lt_of_le_of_lt (by split_ifs; exacts [le_max_right _ _, le_rfl]) hr1
    obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = t - r := ⟨⟨t - r, by linarith⟩, rfl⟩
    have ev : (r : ℝ) + v = t := by rw [hv]; ring
    refine mem_iUnion.2 ⟨r, v, ?_, fun u hu => ?_, ?_⟩
    · simp only [fwd, map_sub, ev, hc]
    · have hu' : (u : ℝ) ≤ v := NNReal.coe_le_coe.2 hu
      simp only [fwd, map_sub, ev]
      refine sub_le_sub_right (h1 _ ?_) _
      rw [uIcc_of_ge hqt.le]; exact ⟨by linarith [u.2], by linarith⟩
    · rcases lt_or_gt_of_ne hp with hpt | hpt
      · refine Or.inl fun u hu => ?_
        have hu' : (u : ℝ) ≤ v := NNReal.coe_le_coe.2 hu
        have hpr : p < r := lt_of_le_of_lt (by rw [ite_eq_left hpt]; exact le_max_left _ _) hr1
        simp only [fwd, map_sub, ev]
        refine sub_le_sub_right (h2 _ ?_) _
        rw [uIcc_of_ge hpt.le]; exact ⟨by linarith [u.2], by linarith⟩
      · obtain ⟨n, hn⟩ := exists_step (sub_pos.2 hpt)
        refine Or.inr ⟨n, fun u hu => ?_⟩
        have hu' : (u : ℝ) ≤ stepAt n := NNReal.coe_le_coe.2 hu
        simp only [fwd, map_sub, ev, NNReal.coe_add, ← add_assoc]
        refine sub_le_sub_right (h2 _ ?_) _
        rw [uIcc_of_le hpt.le]; exact ⟨by linarith [u.2], by linarith⟩
  · -- a cut after `t`
    refine Or.inr ?_
    obtain ⟨m, hm1, hm2⟩ : ∃ r : ℚ, t < (r : ℝ) ∧ (r : ℝ) < if t < p then min p q else q :=
      exists_rat_btwn (by split_ifs with h; exacts [lt_min h hqt, hqt])
    have hqr : (m : ℝ) < q := lt_of_lt_of_le hm2 (by split_ifs; exacts [min_le_right _ _, le_rfl])
    obtain ⟨N, hN⟩ := exists_nat_ge (m - min p t + 1 : ℝ)
    obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = m - t := ⟨⟨m - t, by linarith⟩, rfl⟩
    have em : ((m - N : ℚ) : ℝ) + ((N : ℝ≥0) : ℝ) = m := by push_cast; ring
    have ev : (m : ℝ) - v = t := by rw [hv]; ring
    have hvN : v ≤ (N : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, hv]; push_cast; linarith [min_le_right p t]
    refine mem_iUnion.2 ⟨(m - N, N), v, ?_, fun u hu => ?_, ?_⟩
    · simp only [bwd_eq z _ hvN, map_sub, em, ev, hc]
    · have hu' : (u : ℝ) ≤ v := NNReal.coe_le_coe.2 hu
      simp only [bwd_eq z _ hvN, bwd_eq z _ (hu.trans hvN), map_sub, em, ev]
      refine sub_le_sub_right (h1 _ ?_) _
      rw [uIcc_of_le hqt.le]; exact ⟨by linarith, by linarith [u.2]⟩
    · rcases lt_or_gt_of_ne hp with hpt | hpt
      · obtain ⟨n, hn⟩ := exists_step (lt_min (sub_pos.2 hpt) one_pos)
        refine Or.inr ⟨n, fun u hu => ?_⟩
        have hu' : (u : ℝ) ≤ stepAt n := NNReal.coe_le_coe.2 hu
        have hn1 := hn.trans_le (min_le_left _ _)
        have huN : v + u ≤ (N : ℝ≥0) := by
          rw [← NNReal.coe_le_coe]; push_cast; rw [hv]; rw [min_eq_left hpt.le] at hN; linarith
        simp only [bwd_eq z _ hvN, bwd_eq z _ huN, map_sub, em, ev, NNReal.coe_add, ← sub_sub]
        refine sub_le_sub_right (h2 _ ?_) _
        rw [uIcc_of_ge hpt.le]; exact ⟨by linarith, by linarith [u.2]⟩
      · refine Or.inl fun u hu => ?_
        have hu' : (u : ℝ) ≤ v := NNReal.coe_le_coe.2 hu
        have hpr : (m : ℝ) < p := lt_of_lt_of_le hm2 (by rw [ite_eq_left hpt]; exact min_le_left _ _)
        simp only [bwd_eq z _ hvN, bwd_eq z _ (hu.trans hvN), map_sub, em, ev]
        refine sub_le_sub_right (h2 _ ?_) _
        rw [uIcc_of_le hpt.le]; exact ⟨by linarith, by linarith [u.2]⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {σ ρ : ℝ}

theorem ae_cuts {Z : ℝ → Ω → ℝ × ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : BrownianPair σ ρ Z P) (b : Bool) :
    ∀ᵐ x ∂P, volume (cutLevels (fun t => Z t x) b) = 0 := by
  have := hZ.prob
  have hf : ∀ a : ℝ, IsPlanarBM σ ρ (fun u x => fwd (fun t => Z t x) a u) P := fun a =>
    S31B1.planar_of_pair (S25FL9.pair_from hZ a) (abs_le.2 ⟨by linarith [hρ.1], hρ.2.le⟩)
  have hb : ∀ (a : ℝ) (N : ℝ≥0), IsPlanarBM σ ρ (fun u x => bwd (fun t => Z t x) a N u) P := fun a N =>
    isPlanarBM_neg (isPlanarBM_reverse (hf a) N)
  filter_upwards [ae_all_iff.2 fun q : ℚ => ae_levels hσ hρ (hf q) b,
    ae_all_iff.2 fun q : ℚ × ℕ => ae_levels hσ hρ (hb q.1 q.2) b] with x h1 h2
  have hs : ∀ (y : ℝ) {A : Set ℝ}, volume A = 0 → volume ((fun w => w - y) ⁻¹' A) = 0 := fun y A hA =>
    (measurePreserving_sub_right volume y).quasiMeasurePreserving.preimage_null hA
  exact measure_union_null (measure_iUnion_null fun q => hs _ (h1 q)) (measure_iUnion_null fun q => hs _ (h2 q))

/-- **Almost every level is good**, for both coordinates. -/
theorem ae_good {Z : ℝ → Ω → ℝ × ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : BrownianPair σ ρ Z P) :
    ∀ᵐ x ∂P, ∀ j : IGBlueprint.Side, volume ((minVals fun u => coord j (Z u x)) ∪
      Bad (fun u => coord j (Z u x)) fun u => coord j.opp (Z u x)) = 0 := by
  filter_upwards [ae_cuts hσ hρ hZ true, ae_cuts hσ hρ hZ false] with x h1 h2 j
  refine measure_union_null ((minVals_countable _).measure_zero _) ?_
  cases j
  · exact measure_mono_null (bad_subset (fun t => Z t x) true) h1
  · exact measure_mono_null (bad_subset (fun t => Z t x) false) h2

end MoT.S26TR14
