import MoT.S22G7BD

/-!
# 22.G7, the curve half (piece 22.G7b)

`S22G7BC.main_prob` gives for each `x` an event of stages with probability at least `c₂ x^q`. The event which is
Borel in `x` and the stage takes for `x ∈ (2^{-j}, 2·2^{-j}]` the event of the smaller point `2^{-j}`: a real point farther out lives longer.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.S22G7B

open MoT.Sk22

/-- **22.G7, the curve part.** For chordal `SLE_K`, `K ≥ 8`, there are a compact set `B ⊆ ℍ`, a radius `ρ` and `c₂ > 0`: for every `x < 1/4`, with
probability at least `c₂ x^q` the chord has filled a disk of radius `ρ` with centre in `B` while the points `±x` are not yet swallowed. The event is
Borel in `x` and the chord together. Text 30-gap 223-256. -/
theorem n22_G7b {K : ℝ} (hK : 8 ≤ K) :
    ∃ (B : Set ℂ) (ρ c₂ : ℝ) (E : Set (ℝ × Stage)), IsCompact B ∧ 0 < ρ ∧ (∀ z ∈ B, Metric.closedBall z ρ ⊆ QuantumZipper.H) ∧ 0 < c₂ ∧
      MeasurableSet E ∧
      (∀ᵐ X ∂stageLaw K .bare, ∀ x ∈ Ioo (0 : ℝ) (1 / 4), (x, X) ∈ E →
        ∃ s : ℝ≥0, alive X.realDriver s x ∧ ∃ z ∈ B, Metric.closedBall z ρ ⊆ X.hull s) ∧
      ∀ x ∈ Ioo (0 : ℝ) (1 / 4), c₂ * x ^ (K / 2 - 2) ≤ (stageLaw K .bare).real {X | (x, X) ∈ E} := by
  have hK0 : 0 < K := by linarith
  have hB := isBrownian_bm hK0
  have hP : IsProbabilityMeasure (stageLaw K .bare) := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨c, c₂, hc₂, H⟩ := main_prob (by linarith : (4 : ℝ) < K) hB (bm_meas K) (bm_cont K) (bm_zero K) (ae_fills hK)
  choose! G hGm hGp hGe using H
  set d : ℕ → ℝ := fun j => (1 / 2) ^ (j + 3) with hd
  have hd0 : ∀ j, 0 < d j := fun j => by positivity
  have hd1 : ∀ j, d j ∈ Ioo (0 : ℝ) (1 / 4) := fun j => ⟨hd0 j, by
    have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [hd, pow_add]; linarith⟩
  refine ⟨ctr c, rad c, c₂ * (1 / 2) ^ (K / 2 - 2), ⋃ j, Ioc (d j) (2 * d j) ×ˢ G (d j), isCompact_ctr c, rad_pos c,
    fun z hz => ctr_ball hz, by positivity, MeasurableSet.iUnion fun j => measurableSet_Ioc.prod (hGm _ (hd1 j)), ?_, ?_⟩
  · filter_upwards [ae_nice hK0] with a ha x hx hxE
    obtain ⟨j, hj, hjG⟩ := mem_iUnion.1 hxE
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := hGe _ (hd1 j) a hjG
    rw [driver_eq hK0 ha.1 ha.2.2.2.2] at h1 h2 hs
    have hW : Continuous a.realDriver := ha.2.2.2.1.comp continuous_real_toNNReal
    have hW0 : a.realDriver 0 = 0 := by
      show a.W (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero]; exact ha.2.2.2.2
    refine ⟨s, ⟨?_, ?_⟩, hs⟩
    · obtain ⟨T, hT, hv⟩ := Pf.S22_G2a.exists_sol_of_lt_swallow h1
      obtain ⟨v, hv⟩ := InteractingSLE.Theorem14.GW4Leaf.exists_isForwardSol_of_lt_of_isForwardSol hW hW0 (hd0 j) hj.1
        (s.coe_nonneg.trans hT.le) hv
      exact Pf.S22_G2a.ofReal_lt_swallowTime' s.coe_nonneg hT hv
    · obtain ⟨T, hT, hv⟩ := Pf.S22_G2a.exists_sol_of_lt_swallow h2
      obtain ⟨v, hv⟩ := InteractingSLE.Theorem14.GW4Leaf.exists_isForwardSol_of_lt_of_isForwardSol_neg hW hW0 (neg_lt_zero.2 (hd0 j)) (neg_lt_neg hj.1)
        (s.coe_nonneg.trans hT.le) hv
      exact Pf.S22_G2a.ofReal_lt_swallowTime' s.coe_nonneg hT hv
  · intro x hx
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hx.1 (by linarith [hx.2] : x ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hn3 : 2 < n + 1 := by
      by_contra h
      have : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2) ^ (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 h)
      norm_num at this hx
      linarith [hx.2]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hj : x ∈ Ioc (d j) (2 * d j) := ⟨hn1, hn2.trans (le_of_eq (by simp only [hd]; ring))⟩
    refine le_trans ?_ ((hGp _ (hd1 j)).trans (measureReal_mono fun a ha => mem_iUnion.2 ⟨j, hj, ha⟩))
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hx.1.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hj.2]) (by linarith)) hc₂.le

end MoT.S22G7B
