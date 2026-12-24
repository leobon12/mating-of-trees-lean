import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.Pf.S21_H4Def

/-!
# 26.F, deterministic part: links stay in the interval

A curve whose clock is an area visits an interior point of `η [a,b]` only during `[a,b]` (`visit_inside`): otherwise a whole interval of times outside
`[a,b]` would be mapped into `η [a,b]`, and the image of the longer interval would have no more area. So a chain of links of the plane (21.F4) over
such a point has all its times in `[a,b]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26F

open MoT.Sfc MoT.Pf.S21_H4

/-! ## Visits of interior points -/

/-- A continuous curve for which the area of `c [s,t]` is `k (t - s)` visits the interior points of `c [A,B]` only during `[A,B]`. -/
theorem visit_inside {μ : Measure ℂ} {c : Contour} {k : ℝ} (hk : 0 < k) (hc : Continuous c.η)
    (hμ : ∀ s t, s ≤ t → μ (c.interval s t) = ENNReal.ofReal (k * (t - s))) {A B u : ℝ} (hAB : A < B)
    (hu : c.η u ∈ interior (c.interval A B)) : u ∈ Icc A B := by
  by_contra hn
  have ho : IsOpen (c.η ⁻¹' interior (c.interval A B)) := isOpen_interior.preimage hc
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho u hu
  have key : ∀ v, |v - u| ≤ ε / 2 → ∃ w ∈ Icc A B, c.η w = c.η v := fun v hv => by
    have : v ∈ Metric.ball u ε := by rw [Metric.mem_ball, Real.dist_eq]; linarith
    exact (interior_subset (hb this) : c.η v ∈ c.interval A B)
  by_cases h : u < A
  · have e : c.interval (u - ε / 2) B = c.interval u B := by
      refine Subset.antisymm ?_ (image_mono (Icc_subset_Icc (by linarith) le_rfl))
      rintro _ ⟨v, hv, rfl⟩
      by_cases h1 : u ≤ v
      · exact ⟨v, ⟨h1, hv.2⟩, rfl⟩
      · obtain ⟨w, hw, e⟩ := key v (by rw [abs_le]; constructor <;> linarith [hv.1, not_le.1 h1])
        exact ⟨w, ⟨by linarith [hw.1], hw.2⟩, e⟩
    have h2 := hμ (u - ε / 2) B (by linarith)
    rw [e, hμ u B (by linarith), ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hk.le (by linarith)) (mul_nonneg hk.le (by linarith))] at h2
    have := mul_left_cancel₀ hk.ne' h2
    linarith
  · have h' : B < u := by
      by_contra h1; exact hn ⟨not_lt.1 h, not_lt.1 h1⟩
    have e : c.interval A (u + ε / 2) = c.interval A u := by
      refine Subset.antisymm ?_ (image_mono (Icc_subset_Icc le_rfl (by linarith)))
      rintro _ ⟨v, hv, rfl⟩
      by_cases h1 : v ≤ u
      · exact ⟨v, ⟨hv.1, h1⟩, rfl⟩
      · obtain ⟨w, hw, e⟩ := key v (by rw [abs_le]; constructor <;> linarith [hv.2, not_le.1 h1])
        exact ⟨w, ⟨hw.1, by linarith [hw.2]⟩, e⟩
    have h2 := hμ A (u + ε / 2) (by linarith)
    rw [e, hμ A u (by linarith), ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hk.le (by linarith)) (mul_nonneg hk.le (by linarith))] at h2
    have := mul_left_cancel₀ hk.ne' h2
    linarith

/-! ## The chart -/

/-- The Cayley map is injective on the closed half-plane. -/
theorem cayley_inj : InjOn IGBlueprint.cayley (closure half) := by
  have h0 : ∀ z : ℂ, pt z ∈ closure half → z + Complex.I ≠ 0 := fun z hz h => by
    have h1 := Lib.N6_3Fin.closure_half_coe hz
    have := congrArg Complex.im h
    simp at this; linarith
  have hne : ∀ z : ℂ, pt z ∈ closure half → IGBlueprint.cayley (pt z) ≠ 1 := fun z hz h => by
    have h1 : (z - Complex.I) / (z + Complex.I) = 1 := h
    rw [div_eq_one_iff_eq (h0 z hz)] at h1
    have := congrArg Complex.im h1
    simp at this; linarith
  intro p hp q hq h
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd h.symm (hne w hq)
  | coe z =>
    induction q using OnePoint.rec with
    | infty => exact absurd h (hne z hp)
    | coe w =>
      have h1 : (z - Complex.I) / (z + Complex.I) = (w - Complex.I) / (w + Complex.I) := h
      rw [div_eq_div_iff (h0 z hp) (h0 w hq)] at h1
      have h2 : Complex.I * (z - w) = 0 := by linear_combination h1 / 2
      have h3 := (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
      rw [sub_eq_zero.1 h3]

/-- A point of the closed half-plane which goes into the open disk is in the open half-plane. -/
theorem mem_half {p : Sph} (hp : p ∈ closure half) (h : ‖IGBlueprint.cayley p‖ < 1) : p ∈ half := by
  induction p using OnePoint.rec with
  | infty => exact absurd h (by simp [IGBlueprint.cayley])
  | coe z =>
    refine ⟨z, ?_, rfl⟩
    have h1 : 0 ≤ z.im := Lib.N6_3Fin.closure_half_coe hp
    refine lt_of_le_of_ne h1 fun h2 => ?_
    have h3 : ‖z - Complex.I‖ = ‖z + Complex.I‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, ← h2]
    have h4 : z + Complex.I ≠ 0 := fun h4 => by
      have := congrArg Complex.im h4
      simp at this; linarith
    have h5 : ‖(z - Complex.I) / (z + Complex.I)‖ < 1 := h
    rw [norm_div, h3, div_self (norm_ne_zero_iff.2 h4)] at h5
    exact lt_irrefl _ h5

/-! ## Chains -/

/-- A chain of at most `n` links as a sequence of times. -/
theorem chain_seq {z : C(ℝ, ℝ × ℝ)} : ∀ {n : ℕ} {s t : ℝ}, (s, t) ∈ chain z univ n →
    ∃ m ≤ n, ∃ p : ℕ → ℝ, p 0 = s ∧ p m = t ∧ ∀ j < m, (p j, p (j + 1)) ∈ link z univ
  | 0, s, t, h => ⟨0, le_rfl, fun _ => s, rfl, h.2, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, s, t, h => by
    rcases h with h | ⟨u, h1, h2⟩
    · obtain ⟨m, hm, p, hp⟩ := chain_seq h
      exact ⟨m, hm.trans n.le_succ, p, hp⟩
    · obtain ⟨m, hm, p, h0, h3, h4⟩ := chain_seq h1
      refine ⟨m + 1, Nat.succ_le_succ hm, fun j => if j ≤ m then p j else t, by simp [h0], by simp, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · simpa [hj.le, Nat.succ_le_of_lt hj] using h4 j hj
      · simpa [h3] using h2

end MoT.S26F
