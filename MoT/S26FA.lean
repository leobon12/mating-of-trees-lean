import MoT.Sk26Exp
import MoT.Pf.S21_H4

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

open MoT.Sfc MoT.Sk26 MoT.Pf.S21_H4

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

/-- The clock of the turned curve is a multiple of the area. -/
theorem area_turn {μ : Measure ℂ} {η : Contour} (hμ : MeasureTime μ η) (e : Side) {c : ℝ} (hc : 0 < c) (s t : ℝ) (hst : s ≤ t) :
    μ ((turnC e c η).interval s t) = ENNReal.ofReal ((c ^ 2)⁻¹ * (t - s)) := by
  have h2 : 0 < c ^ 2 := by positivity
  cases e with
  | left =>
    have e : (turnC .left c η).interval s t = η.interval (-(t / c ^ 2)) (-(s / c ^ 2)) := by
      ext p; constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨-(v / c ^ 2), ⟨neg_le_neg ((div_le_div_iff_of_pos_right h2).2 hv.2), neg_le_neg ((div_le_div_iff_of_pos_right h2).2 hv.1)⟩, ?_⟩
        simp only [turnC, retime, Function.comp, Side.sign]; congr 1; ring
      · rintro ⟨v, hv, rfl⟩
        have h3 : -(v * c ^ 2) ∈ Icc s t := by
          have h4 := (le_div_iff₀ h2).1 (neg_le.1 hv.1)
          have h5 := (div_le_iff₀ h2).1 (le_neg.1 hv.2)
          constructor <;> linarith
        refine ⟨_, h3, ?_⟩
        simp only [turnC, retime, Function.comp, Side.sign]; congr 1; field_simp
    rw [e, hμ _ _ (neg_le_neg ((div_le_div_iff_of_pos_right h2).2 hst))]
    congr 1; field_simp; ring
  | right =>
    have e : (turnC .right c η).interval s t = η.interval (s / c ^ 2) (t / c ^ 2) := by
      ext p; constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v / c ^ 2, ⟨(div_le_div_iff_of_pos_right h2).2 hv.1, (div_le_div_iff_of_pos_right h2).2 hv.2⟩, ?_⟩
        simp only [turnC, retime, Function.comp, Side.sign]; congr 1; ring
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v * c ^ 2, ⟨(div_le_iff₀ h2).1 hv.1, (le_div_iff₀ h2).1 hv.2⟩, ?_⟩
        simp only [turnC, retime, Function.comp, Side.sign]; congr 1; field_simp
    rw [e, hμ _ _ ((div_le_div_iff_of_pos_right h2).2 hst)]
    congr 1; field_simp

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

/-- Two times at which the curve of a timed disk is at one point are visits of one point of the plane; if the point is in the open disk, it is in
the interior of the image of the interval. -/
theorem same_point {γ : ℝ} {h : PlaneField} {η : Contour} {A B : ℝ} {q : TDisk} (hq : IsTimedDisk γ h η A B q) {s t : ℝ}
    (hs : s ∈ Icc 0 (B - A)) (ht : t ∈ Icc 0 (B - A)) (e : q.curve s = q.curve t) :
    η.η (A + s) = η.η (A + t) ∧ (‖q.curve s‖ < 1 → η.η (A + s) ∈ interior (η.interval A B)) := by
  obtain ⟨G, hG, -, hv⟩ := hq.chart
  have mem : ∀ u ∈ Icc 0 (B - A), q.2 u.toNNReal ∈ closure half ∧ G (q.2 u.toNNReal) = pt (η.η (A + u)) := fun u hu => by
    have h1 : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
    refine ⟨hq.onto ▸ mem_image_of_mem q.2 (by simpa [h1] using hu.2), ?_⟩
    have := hv u.toNNReal (by rw [h1]; exact hu.2)
    rwa [h1] at this
  have h1 : q.2 s.toNNReal = q.2 t.toNNReal := cayley_inj (mem s hs).1 (mem t ht).1 e
  refine ⟨OnePoint.coe_injective ((mem s hs).2.symm.trans ((congrArg G h1).trans (mem t ht).2)), fun hn => ?_⟩
  have h2 := hG.1.2.2.1.mapsTo (mem_half (mem s hs).1 hn)
  rw [(mem s hs).2] at h2
  obtain ⟨w, hw, h3⟩ := h2
  rw [← OnePoint.coe_injective h3]
  exact hw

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

/-- A link of `Z` is a link of the turned pair, at the turned times. -/
theorem link_turn {Z : ℝ → ℝ × ℝ} (e : Side) {c : ℝ} (hc : 0 < c) (A : ℝ) {i : Side} {x y : ℝ}
    (h : (e.sign * (A + x) / c ^ 2, e.sign * (A + y) / c ^ 2) ∈ treeRel fun v => coord i (Z v)) :
    ∃ j, (x, y) ∈ treeRel fun v => coord j (turnZ e c Z (A + v)) := by
  have h2 : 0 < c ^ 2 := by positivity
  have E : ∃ j, ∀ v, coord j (turnZ e c Z (A + v)) = c * coord i (Z (e.sign * (A + v) / c ^ 2)) := by
    cases e with
    | left =>
      refine ⟨i.opp, fun v => ?_⟩
      have : -((A + v) / c ^ 2) = (-1) * (A + v) / c ^ 2 := by ring
      cases i <;> simp [turnZ, coord, Side.select, Side.opp, Side.sign, this]
    | right => exact ⟨i, fun v => by cases i <;> simp [turnZ, coord, Side.select, Side.sign]⟩
  obtain ⟨j, hj⟩ := E
  refine ⟨j, ?_, fun u hu => ?_⟩
  · show coord j (turnZ e c Z (A + x)) = coord j (turnZ e c Z (A + y))
    rw [hj, hj]; exact congrArg _ h.1
  · show coord j (turnZ e c Z (A + x)) ≤ coord j (turnZ e c Z (A + u))
    rw [hj, hj]
    refine mul_le_mul_of_nonneg_left (h.2 _ ?_) hc.le
    have d : ∀ {a b : ℝ}, a ≤ b → a / c ^ 2 ≤ b / c ^ 2 := fun h => (div_le_div_iff_of_pos_right h2).2 h
    rw [mem_uIcc] at hu ⊢
    cases e with
    | left =>
      rcases hu with h | h
      · exact Or.inr ⟨d (by simp only [Side.sign]; linarith [h.2]), d (by simp only [Side.sign]; linarith [h.1])⟩
      · exact Or.inl ⟨d (by simp only [Side.sign]; linarith [h.2]), d (by simp only [Side.sign]; linarith [h.1])⟩
    | right =>
      rcases hu with h | h
      · exact Or.inl ⟨d (by simp only [Side.sign]; linarith [h.1]), d (by simp only [Side.sign]; linarith [h.2])⟩
      · exact Or.inr ⟨d (by simp only [Side.sign]; linarith [h.1]), d (by simp only [Side.sign]; linarith [h.2])⟩

/-! ## The two clauses for one disk -/

/-- **(F) of 24.L3 for one timed disk**, from 21.F4 for the sample: `hF` is the plane theorem, `hμ` the clock. -/
theorem fibre_bound {γ : ℝ} {μ : Measure ℂ} {η : Contour} (hη : Continuous η.η) (hμ : MeasureTime μ η) {z : C(ℝ, ℝ × ℝ)} {M : ℕ}
    (hF : ∀ s t, (η.η s = η.η t ↔ (s, t) ∈ linkRel z univ) ∧ (η.η s = η.η t ↔ (s, t) ∈ chain z univ M)) (e : Side) {c : ℝ} (hc : 0 < c)
    {h : PlaneField} {A B : ℝ} {q : TDisk} (hq : IsTimedDisk γ h (turnC e c η) A B q) :
    FibreBound M (fun v => turnZ e c z (A + v)) 0 (B - A) q.curve := by
  intro s hs t ht est hn
  obtain ⟨h1, h2⟩ := same_point hq hs ht est
  have h3 := h2 hn
  have hc2 : c ^ 2 ≠ 0 := by positivity
  have hcont : Continuous (turnC e c η).η := hη.comp (by fun_prop)
  obtain ⟨m, hm, p, p0, pm, hp⟩ := chain_seq ((hF _ _).2.1 h1)
  have hsgn : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]
  -- all times of the chain are visits of the same point
  have hv : ∀ j ≤ m, η.η (p j) = (turnC e c η).η (A + s) := by
    intro j
    induction j with
    | zero => intro _; rw [p0]; rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      exact ((hF _ _).1.2 (mem_iUnion.2 ⟨1, chain_one (hp j (by omega))⟩)).symm
  have back : ∀ x, e.sign * (A + (e.sign * c ^ 2 * x - A)) / c ^ 2 = x := fun x => by
    have : e.sign * (A + (e.sign * c ^ 2 * x - A)) = (e.sign * e.sign) * x * c ^ 2 := by ring
    rw [this, hsgn, one_mul, mul_div_cancel_right₀ _ hc2]
  have fwd : ∀ x, e.sign * c ^ 2 * (e.sign * (A + x) / c ^ 2) - A = x := fun x => by
    have : e.sign * c ^ 2 * (e.sign * (A + x) / c ^ 2) = (e.sign * e.sign) * (A + x) * (c ^ 2 / c ^ 2) := by ring
    rw [this, hsgn, div_self hc2]; ring
  refine ⟨m, by omega, fun j => e.sign * c ^ 2 * p j - A, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [p0]; exact fwd s
  · simp only [pm]; exact fwd t
  · have h4 : (turnC e c η).η (A + (e.sign * c ^ 2 * p j - A)) = (turnC e c η).η (A + s) := by
      rw [← hv j hj]; exact congrArg η.η (back _)
    have h5 := visit_inside (inv_pos.2 (by positivity : 0 < c ^ 2)) hcont (area_turn hμ e hc) hq.lt (h4 ▸ h3)
    constructor <;> linarith [h5.1, h5.2]
  · obtain ⟨-, -, i, hi⟩ := hp j hj
    exact link_turn e hc A (i := i) (by rw [back, back]; exact hi)

/-- **(N) of 24.L3 for one timed disk**: every point, the root included, is visited finitely often. -/
theorem fibre_finite {γ : ℝ} {η : Contour} {M : ℕ} (hF : ∀ p, (η.η ⁻¹' {p}).encard ≤ M) {h : PlaneField} {A B : ℝ} {q : TDisk}
    (hq : IsTimedDisk γ h η A B q) (y : ℂ) : {t ∈ Icc (0 : ℝ) (B - A) | q.curve t = y}.Finite := by
  rcases eq_empty_or_nonempty {t ∈ Icc (0 : ℝ) (B - A) | q.curve t = y} with h0 | ⟨s, hs, hsy⟩
  · rw [h0]; exact finite_empty
  · have h1 : (η.η ⁻¹' {η.η (A + s)}).Finite := finite_of_encard_le_coe (hF _)
    exact (h1.preimage (add_right_injective A).injOn).subset fun t ht => (same_point hq ht.1 hs (ht.2.trans hsy.symm)).1

end MoT.S26F
