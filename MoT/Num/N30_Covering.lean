import MoT.Num.N30_Shrink
import MoT.Num.N30_TipWeyl

/-!
# The disks are covered by dyadic balls of the size of their distance to the boundary

`whitney`: the covering, by balls about the points of the dyadic lattices. `count_le`: the number of disjoint sets of large measure is bounded by the sum over the balls of
the truncated measures.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.N30

open MoT.S29N0

/-- The scales. -/
def rn (n : ℤ) : ℝ := 2 ^ n

theorem rn_pos (n : ℤ) : 0 < rn n := by unfold rn; positivity

/-- The points of the lattices. -/
def pt (i : ℤ × ℤ × ℤ) : ℂ := ⟨rn i.1 * i.2.1, rn i.1 * i.2.2⟩

theorem near_pt (n : ℤ) (w : ℂ) : ∃ k : ℤ × ℤ, ‖w - pt (n, k)‖ < rn n := by
  have hr := rn_pos n
  refine ⟨(round (w.re / rn n), round (w.im / rn n)), ?_⟩
  have h : ∀ x : ℝ, |x - rn n * round (x / rn n)| ≤ rn n / 2 := fun x => by
    have h1 := abs_sub_round (x / rn n)
    have h2 : x - rn n * round (x / rn n) = rn n * (x / rn n - round (x / rn n)) := by field_simp
    rw [h2, abs_mul, abs_of_pos hr]; nlinarith
  have h1 := h w.re
  have h2 := h w.im
  refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [pt, Complex.sub_re, Complex.sub_im]
  have h3 := sq_abs (w.re - rn n * round (w.re / rn n))
  have h4 := sq_abs (w.im - rn n * round (w.im / rn n))
  nlinarith [abs_nonneg (w.re - rn n * round (w.re / rn n)), abs_nonneg (w.im - rn n * round (w.im / rn n))]

theorem pt_disj (n : ℤ) {k l : ℤ × ℤ} (h : k ≠ l) : Disjoint (Metric.ball (pt (n, k)) (rn n / 2)) (Metric.ball (pt (n, l)) (rn n / 2)) := by
  have hr := rn_pos n
  refine Metric.ball_disjoint_ball ?_
  rw [add_halves, dist_eq_norm]
  have key : ∀ a b : ℤ, a ≠ b → rn n ≤ |rn n * a - rn n * b| := fun a b hab => by
    rw [← mul_sub, abs_mul, abs_of_pos hr]
    have : (1 : ℝ) ≤ |(a : ℝ) - b| := by
      have := Int.one_le_abs (sub_ne_zero.2 hab)
      exact_mod_cast this
    nlinarith
  by_cases h1 : k.1 = l.1
  · have h2 : k.2 ≠ l.2 := fun h2 => h (Prod.ext h1 h2)
    refine (key _ _ h2).trans ?_
    exact Complex.abs_im_le_norm (pt (n, k) - pt (n, l))
  · refine (key _ _ h1).trans ?_
    exact Complex.abs_re_le_norm (pt (n, k) - pt (n, l))

/-- **The covering.** -/
theorem whitney {a : Stage} {c : Curve} {U : Set ℂ} (h : Zip.Drives a c) (hU : IsComp (IGBlueprint.H \ range a.η) U)
    (hc : ∃ t, IsComp (IGBlueprint.H \ a.track t) U) (h1 : Zip.closeCap a U ≤ 1) {w : ℂ} (hw : w ∈ U) :
    ∃ i : ℤ × ℤ × ℤ, w ∈ Metric.ball (pt i) (rn i.1) ∧ Metric.ball (pt i) (rn i.1) ⊆ U ∧ 63 * rn i.1 ≤ (pt i).im ∧
      (∃ s : ℝ≥0, s ≤ 1 ∧ ‖pt i‖ ≤ ‖a.η s‖) ∧ ((pt i).im ≤ 129 * rn i.1 ∨ ∃ s : ℝ≥0, s ≤ 1 ∧ dist (pt i) (a.η s) < 129 * rn i.1) := by
  obtain ⟨hV, hd⟩ := comp_at h hU hc h1
  have hUo := open_comp h 1 hV
  have hne : U ≠ rest a 1 := fun e => (disjoint_left.1 hd) hw (e ▸ hw)
  have hK := track_compact h 1
  -- the farthest point
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_isMaxOn ⟨0, by simp⟩ (eta_cont h).norm.continuousOn
  have hball : U ⊆ Metric.closedBall 0 ‖a.η s₀‖ := by
    refine comp_ball ?_ hV (other_bounded h 1 hV hne)
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_closedBall_zero_iff]; exact hmax hs
  have hUH : U ⊆ IGBlueprint.H := by obtain ⟨z, -, rfl⟩ := hV; exact fun v hv => (connectedComponentIn_subset _ _ hv).1
  have hcl : IsClosed Uᶜ := hUo.isClosed_compl
  have hbd : ∀ v : ℂ, v.im ≤ 0 → v ∈ Uᶜ := fun v hv hvU => absurd (Lib.N11_1FinStpRim.mem_H.1 (hUH hvU)) (not_lt.2 hv)
  have hcne : (Uᶜ).Nonempty := ⟨0, hbd 0 (by simp)⟩
  -- the distance
  set d : ℂ → ℝ := fun v => Metric.infDist v Uᶜ with hdd
  have hdw : 0 < d w := (hcl.notMem_iff_infDist_pos hcne).1 fun h => h hw
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (show 0 < d w / 64 by positivity) (one_lt_two (α := ℝ))
  rw [zpow_add_one₀ two_ne_zero] at hn2
  have hr := rn_pos n
  have hn1 : rn n ≤ d w / 64 := hn1
  have hn2 : d w / 64 < rn n * 2 := hn2
  obtain ⟨k, hk⟩ := near_pt n w
  set z := pt (n, k) with hz
  have hwz : dist w z < rn n := by rw [dist_eq_norm]; exact hk
  have hlip : ∀ u v : ℂ, d u ≤ d v + dist u v := fun u v => Metric.infDist_le_infDist_add_dist
  have hdz1 : 63 * rn n < d z := by have := hlip w z; linarith
  have hdz2 : d z < 129 * rn n := by have := hlip z w; rw [dist_comm] at this; linarith
  have hsub : ∀ v, dist z v < d z → v ∈ U := fun v hv => by
    by_contra hvU
    exact absurd (Metric.infDist_le_dist_of_mem (x := z) (show v ∈ Uᶜ from hvU)) (not_le.2 hv)
  have hzU : z ∈ U := hsub z (by rw [dist_self]; linarith)
  have hzim : d z ≤ z.im := by
    have hz0 : 0 < z.im := Lib.N11_1FinStpRim.mem_H.1 (hUH hzU)
    refine (Metric.infDist_le_dist_of_mem (hbd (z.re : ℂ) (by simp))).trans_eq ?_
    have e : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hz0.le]
  refine ⟨(n, k), hwz, fun v hv => hsub v ?_, by show 63 * rn n ≤ z.im; linarith, ⟨s₀, hs₀.2, mem_closedBall_zero_iff.1 (hball hzU)⟩, ?_⟩
  · rw [dist_comm]; exact lt_trans hv (show rn n < d z by linarith)
  · -- the nearest boundary point
    obtain ⟨p, hp, hpd⟩ := hcl.exists_infDist_eq_dist hcne z
    have hpd : d z = dist z p := hpd
    have hd0 : 0 < d z := by linarith
    have hpcl : p ∈ closure U := by
      have h2 : p ∈ closure (Metric.ball z (d z)) := by
        rw [closure_ball z hd0.ne', Metric.mem_closedBall, dist_comm]; exact hpd.symm.le
      exact closure_mono (fun v hv => hsub v (by rw [dist_comm]; exact hv)) h2
    have hfr : p ∈ frontier U := ⟨hpcl, fun h3 => hp (interior_subset h3)⟩
    have hp2 : p ∉ IGBlueprint.H \ a.track 1 := by
      obtain ⟨u, -, hu⟩ := hV
      rw [hu] at hfr
      exact InteractingSLE.frontier_connectedComponentIn_subset_compl (Lib.N11_1FinStpRim.isOpen_H.sdiff hK.isClosed) u hfr
    by_cases hpH : p ∈ IGBlueprint.H
    · have hpK : p ∈ a.track 1 := by by_contra h4; exact hp2 ⟨hpH, h4⟩
      obtain ⟨s, hs, rfl⟩ := hpK
      exact Or.inr ⟨s, hs.2, by show dist z (a.η s) < 129 * rn n; linarith⟩
    · left
      have hp0 : p.im ≤ 0 := not_lt.1 hpH
      have h5 := (le_abs_self _).trans (Complex.abs_im_le_norm (z - p))
      rw [← dist_eq_norm, Complex.sub_im] at h5
      show z.im ≤ 129 * rn n
      linarith

theorem min_sum {ι : Type*} (f : ι → ℝ≥0∞) : min 1 (∑' i, f i) ≤ ∑' i, min 1 (f i) := by
  by_cases h : ∃ i, 1 ≤ f i
  · obtain ⟨i, hi⟩ := h
    refine (min_le_left _ _).trans (le_trans (le_of_eq (min_eq_left hi).symm) (ENNReal.le_tsum (f := fun i => min 1 (f i)) i))
  · push Not at h
    refine (min_le_right _ _).trans (ENNReal.tsum_le_tsum fun i => le_of_eq (min_eq_right (h i).le).symm)

/-- **Counting** disjoint sets of large measure by the pieces of their coverings. -/
theorem count_le {ι : Type*} [Countable ι] (S : ι → Set ℂ) (hS : ∀ i, (S i).Nonempty) (A : Set ι) {D : Set (Set ℂ)} (hf : D.Finite)
    (hD : D.PairwiseDisjoint id) (μ : Measure ℂ) {l : ℝ≥0∞} (hl : ∀ U ∈ D, 1 ≤ l * μ U)
    (hc : ∀ U ∈ D, ∀ w ∈ U, ∃ i ∈ A, w ∈ S i ∧ S i ⊆ U) :
    (D.ncard : ℝ≥0∞) ≤ ∑' i, A.indicator (fun i => min 1 (l * μ (S i))) i := by
  classical
  set f : ι → ℝ≥0∞ := A.indicator fun i => min 1 (l * μ (S i)) with hfd
  have h1 : ∀ U ∈ hf.toFinset, (1 : ℝ≥0∞) ≤ ∑' i, if S i ⊆ U then f i else 0 := by
    intro U hU
    have hU := hf.mem_toFinset.1 hU
    set B : Set ι := {i | i ∈ A ∧ S i ⊆ U}
    have h2 : U ⊆ ⋃ i, if i ∈ B then S i else ∅ := fun w hw => by
      obtain ⟨i, hi, hwi, hiU⟩ := hc U hU w hw
      exact mem_iUnion.2 ⟨i, by rw [ite_eq_left (show i ∈ B from ⟨hi, hiU⟩)]; exact hwi⟩
    have h3 : l * μ U ≤ ∑' i, l * μ (if i ∈ B then S i else ∅) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl ((measure_mono h2).trans (measure_iUnion_le _))
    calc (1 : ℝ≥0∞) ≤ min 1 (∑' i, l * μ (if i ∈ B then S i else ∅)) := le_min le_rfl ((hl U hU).trans h3)
      _ ≤ _ := min_sum _
      _ ≤ _ := ENNReal.tsum_le_tsum fun i => by
        by_cases hi : i ∈ B
        · rw [ite_eq_left hi, ite_eq_left hi.2, hfd, indicator_of_mem hi.1]
        · rw [ite_eq_right hi]; simp
  have h2 : (D.ncard : ℝ≥0∞) = ∑ U ∈ hf.toFinset, 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ncard_eq_toFinset_card _ hf]
  rw [h2]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hi : ∃ U ∈ hf.toFinset, S i ⊆ U
  · obtain ⟨U, hU, hiU⟩ := hi
    refine le_of_eq ?_
    rw [Finset.sum_eq_single U (fun V hV hVU => ?_) fun h => absurd hU h, ite_eq_left hiU]
    rw [ite_eq_right]
    intro hiV
    obtain ⟨w, hw⟩ := hS i
    exact disjoint_left.1 (hD (hf.mem_toFinset.1 hV) (hf.mem_toFinset.1 hU) hVU) (hiV hw) (hiU hw)
  · push Not at hi
    rw [Finset.sum_eq_zero fun U hU => ite_eq_right (hi U hU)]
    exact zero_le

end MoT.N30
