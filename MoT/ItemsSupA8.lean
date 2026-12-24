import MoT.ItemsB

/-!
# Supplement to item 1.9, part 1: the lengths are genuine, each fixed time, and (1.8) in the words of the paper
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.Sfc MoT.Full

/-- `netLen` in words, also if the two walks are the same. -/
private theorem netLen_eq {γ : ℝ} {h : PlaneField} {A B : Curve} (m : IsLeast (A.tailPairs B) (A.merger B)) :
    netLen γ h A B = (wallLen γ h A (Icc 0 (A.merger B).1)).toReal - (wallLen γ h B (Icc 0 (A.merger B).2)).toReal := by
  unfold netLen
  split_ifs with e
  · subst e
    obtain ⟨m1, m2⟩ := m
    have h1 : (A.merger A).swap ∈ A.tailPairs A := ⟨m1.2.1, m1.1, m1.2.2.symm⟩
    have h2 := m2 h1
    rw [show (A.merger A).1 = (A.merger A).2 from le_antisymm h2.1 h2.2, sub_self]
  · rfl

/-- The variances and the covariance of a two-sided planar Brownian motion. -/
private theorem eq18 {Ω : Type} [MeasurableSpace Ω] {ρ : ℝ} {Z : ℝ → Ω → ℝ × ℝ} {P : Measure Ω} (h : BrownianPair 1 ρ Z P) (hr : |ρ| ≤ 1) (t : ℝ) :
    Var[fun x => (Z t x).1; P] = |t| ∧ Var[fun x => (Z t x).2; P] = |t| ∧ cov[fun x => (Z t x).1, fun x => (Z t x).2; P] = ρ * |t| := by
  have := h.prob
  have key (a b : ℝ) : Var[fun x => a * (Z t x).1 + b * (Z t x).2; P] = |t| * (a ^ 2 + 2 * ρ * a * b + b ^ 2) := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
      have e := h.variance hr a b h0
      rw [variance_congr (Y := fun x => a * (Z t x).1 + b * (Z t x).2)] at e
      · rw [e]; ring
      · filter_upwards [h.zero] with x hx; rw [hx]; simp
    · rw [abs_of_nonpos h0]
      have e := h.variance hr (-a) (-b) h0
      rw [variance_congr (Y := fun x => a * (Z t x).1 + b * (Z t x).2)] at e
      · rw [e]; ring
      · filter_upwards [h.zero] with x hx; rw [hx]; simp
  have g (a b : ℝ) : MemLp (fun x => a * (Z t x).1 + b * (Z t x).2) 2 P := by
    have hm : AEMeasurable (fun x => a * (Z t x).1 + b * (Z t x).2) P := ((h.meas t).fst.const_mul a).add ((h.meas t).snd.const_mul b)
    have gl : ∃ v : ℝ≥0, P.map (fun x => a * (Z t x).1 + b * (Z t x).2) = gaussianReal 0 v := by
      rcases le_total 0 t with h0 | h0
      · refine ⟨((t - 0) * (1 ^ 2 * (a ^ 2 + 2 * ρ * a * b + b ^ 2))).toNNReal, ?_⟩
        rw [← h.law 0 t h0 a b]
        refine Measure.map_congr ?_
        filter_upwards [h.zero] with x hx; rw [hx]; simp
      · refine ⟨((0 - t) * (1 ^ 2 * ((-a) ^ 2 + 2 * ρ * (-a) * (-b) + (-b) ^ 2))).toNNReal, ?_⟩
        rw [← h.law t 0 h0 (-a) (-b)]
        refine Measure.map_congr ?_
        filter_upwards [h.zero] with x hx; rw [hx]; simp
    obtain ⟨v, hv⟩ := gl
    have := memLp_id_gaussianReal (μ := 0) (v := v) 2
    rw [← hv] at this
    exact (memLp_map_measure_iff (by fun_prop) hm).1 this
  have a1 := key 1 0; have a2 := key 0 1; have a3 := key 1 1
  have g1 := g 1 0; have g2 := g 0 1
  simp only [one_mul, zero_mul, add_zero, zero_add] at a1 a2 a3 g1 g2
  have v := variance_fun_add g1 g2
  refine ⟨by rw [a1]; ring, by rw [a2]; ring, ?_⟩
  rw [a3, a1, a2] at v
  linarith

/-- **Theorem 1.9, what `L_t` and `R_t` are** (page 26 of the paper: "`L_t` is the length of the former boundary
segment (from `η'(t)` to the merging point) minus the length of the latter (from `η'(0)` to the merging point)"). Item 1.9 says that `(L, R)_t` is an `increment`. Here it is said that this is a
difference of genuine quantum lengths, at each fixed time `t ≠ 0`.

*In Lean:* the cone is in the normal embedding. Almost surely, for each side `i`, left or right, let `A` and `B` be the parts of side `i` of the
boundary of `η((-∞,t])` and of `η((-∞,0])`, walked from `η(t)` and from `η(0)` to infinity.
1. `A` starts at `η(t)` and ends at `∞`; the walks on the two sides together are the common boundary of past and future at the time `t`.
2. `wallLen` is the quantum length of `A`: in every conformal chart of either shore it is the boundary length `ν_h` of the field in this chart,
   the same from both sides (`IsCommonLength`). The same for `B`.
3. `A` and `B` run together after a first common point `merger`, and the lengths of the two pieces before it are finite.
4. `increment` is the length of `A` up to this point minus the length of `B` up to it, and this is the coordinate of `(L, R)_t`.

*Difference from the paper.* For other embeddings see `item_1_9_fixed_time`. -/
theorem item_1_9_genuine (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) (ht : t ≠ 0) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      Sfc.cut η t = (walk (γ ^ 2) η t .left).finiteTrace ∪ (walk (γ ^ 2) η t .right).finiteTrace ∧
      ∀ i, let A := walk (γ ^ 2) η t i; let B := walk (γ ^ 2) η 0 i
        A.start = pt (η.η t) ∧ A.finish = pole ∧
        IsCommonLength γ (h x) A (wallLen γ (h x) A) ∧ IsCommonLength γ (h x) B (wallLen γ (h x) B) ∧
        IsLeast (A.tailPairs B) (A.merger B) ∧
        wallLen γ (h x) A (Icc 0 (A.merger B).1) < ⊤ ∧ wallLen γ (h x) B (Icc 0 (A.merger B).2) < ⊤ ∧
        coord i (lengthPair γ (h x) η t) =
          (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal - (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal := by
  have hN := (MoT.Sk22.join1_10 γ hγ).choose_spec.2 P h ξ hC
  filter_upwards [(MoT.SkB.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun n => if n = 0 then t else 0) 0).1, hN.2.2 t] with x hx hinc
  obtain ⟨s, g⟩ := hx.exists
  intro η
  have h1 : t ∈ markTimes η (fun _ => 0) ∪ range (fun n : ℕ => if n = 0 then t else 0) ∪ range s := .inl (.inr ⟨0, by simp⟩)
  have h0 : (0 : ℝ) ∈ markTimes η (fun _ => 0) ∪ range (fun n : ℕ => if n = 0 then t else 0) ∪ range s := .inl (.inr ⟨1, by simp⟩)
  refine ⟨g.frontier t h1, fun i => ?_⟩
  intro A B
  have m := g.merge t h1 0 h0 ht i
  have cA := g.common t h1 i
  have cB := g.common 0 h0 i
  exact ⟨(g.ends t h1 i).1, (g.ends t h1 i).2.1, cA.1, cB.1, m, (measure_mono fun _ h => h.2).trans_lt (cA.2.2.2.1 _ m.1.1.2),
    (measure_mono fun _ h => h.2).trans_lt (cB.2.2.2.1 _ m.1.2.1.2), (hinc i).trans (netLen_eq m)⟩

/-- **Theorem 1.9 at each fixed time, for every embedding** (page 27 of the paper: "Let `L_t` (resp. `R_t`) denote the change
in the length of the left (resp. right) boundary of `η'` relative to time `0`"). Item 1.9 has this for the normal embedding, and
for other embeddings only for almost every `t`.

*In Lean:* `v` is the speed of `item_1_10`. For every embedding and every fixed `t` almost surely `(L, R)_t` is the change of the boundary lengths
(`increment`) computed after moving field and curve by `z ↦ m z`, for almost every complex number `m`.

*Difference from the paper.* The number `m` is there because the walks along the boundary are read from the curve by a map which is known to be
right for almost every curve of the law `curveLaw γ` only, and an embedding which depends on the curve can leave this set of curves. The
similarity `z ↦ m z` does not change the quantum surface. -/
theorem item_1_9_fixed_time (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : AnyCoupled γ P h ξ) (t : ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ m : ℂ, ∀ i,
      coord i (lengthPair γ (h x) (η x) t) = increment γ (similar γ m (h x, η x)).1 (similar γ m (h x, η x)).2 i 0 t :=
  have ⟨_, _, B⟩ := Full.item1_10_any γ hγ
  (B P h ξ hC).2.2.1 t

/-- **Theorem 1.9 and Remark 1.10, the formula (1.8)** (page 27 of the paper): "`var(L_t) = |t|`, `var(R_t) = |t|` and
`cov(L_t, R_t) = -cos(4π/κ') |t|`", up to a deterministic linear change of time.

*In Lean:* the variances and the covariance themselves, for every `t`, positive or negative, for every embedding, for all `κ' > 4`. The speed `v`
depends on `γ` only.

*Difference from the paper.* None. -/
theorem item_1_9_cov (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ v > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
      let Z := fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (v * t)
      ∀ t, Var[fun x => (Z t x).1; P] = |t| ∧ Var[fun x => (Z t x).2; P] = |t| ∧
        cov[fun x => (Z t x).1, fun x => (Z t x).2; P] = -Real.cos (4 * π / kappa' γ) * |t| := by
  obtain ⟨v, hv, H⟩ := item_1_10 γ hγ
  exact ⟨v, hv, fun P h ξ hC t => eq18 (H P h ξ hC).1 (by rw [abs_neg]; exact Real.abs_cos_le_one _) t⟩

end MoT.Items
