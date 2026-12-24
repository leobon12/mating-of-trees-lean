import MoT.LevGood

/-!
# Section 27: the forms of 27.F1, F3, F4, F5 and F7 which Sections 28 to 35 use (statements; the proofs are open)

`docs/reading/sections-27-28.md`, nodes F1 to F7; `paper/proof.tex`, Section 27.

Already typed elsewhere and not repeated here:
* F1(a) without marks: `jumps_isPoisson` (`LevOpen`); F1(b), one measurable function of the jumps: `recovery` (`LevGood`).
* F4: `ae_isGoodPath` (`LevGood`); here only `f4_sup_by_jumps`, which stands inside its proof and is used by 32.L1.
* F5: the right continuous (vertical), (fall), the pseudometric, the continuity and the isometric line and circles are fields of
  `IsGoodPath` and the theorems `IsGoodPath.core`, `IsGoodPath.disjoint` (`LevGood`).
* F7(b), the almost every height half of (c), and (a) without "off the line": `lemma_27_2`, `lemma_27_2_time` (`LevTree`);
  they are stated again below in the joint form the users take.
* F8: `jumpClock` (`LevGood`).

Points to check first:
1. Paths are regular only almost surely, so "stopping time" is stated as: there is a stopping time equal to the given random
   time almost surely.
2. `IsMarkedFilt` asks the marks up to time `t` to be known at time `t` only up to a null set, for the same reason;
   `f3_marked_filtration` says that such a filtration exists.
3. `bigJump`, `lineTime`, `circleTime` are infima with the value `0` on the empty set; the statements say that the sets are not
   empty where it matters.
4. `IsLevy` gives the `X t` only almost everywhere measurable, a filtration needs them measurable: `f3_marked_filtration` asks it.
5. `f4_sup_by_jumps` is about the process `X` with upward jumps: 32.L1 applies it to `X = -Y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec27

open MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

/-! ## Words -/

/-- The jump measure `c_p z^{-1-p} dz` on `z > 0`. -/
def levyUp (p : ℝ) : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun z => ENNReal.ofReal (cStable p * z ^ (-1 - p))

instance (p : ℝ) : SFinite (levyUp p) := by unfold levyUp; infer_instance

/-- The marks `D r` at the jump times of `X` are, given the path, independent with the laws `K (ΔX_r)`. -/
def HasMarks (K : Kernel ℝ 𝓓) (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → 𝓓) (P : Measure Ω) : Prop :=
  Measurable (fun q : ℝ≥0 × Ω => D q.1 q.2) ∧
    CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r))

/-- The time of the `n`-th (from `0`) jump of size larger than `ε`. -/
def bigJump (x : ℝ≥0 → ℝ) (ε : ℝ) : ℕ → ℝ≥0
  | 0 => sInf {r | r ∈ jumps x ∧ ε < jump x r}
  | n + 1 => sInf {r | bigJump x ε n < r ∧ r ∈ jumps x ∧ ε < jump x r}

/-- The marked path after the time `s`: the increments, and the points (time after `s`, size, mark) of its jumps. -/
def markedAfter (x : ℝ≥0 → ℝ) (d : ℝ≥0 → 𝓓) (s : ℝ≥0) : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) :=
  (fun u => x (s + u) - x s, markMeasure (jumps fun u => x (s + u) - x s) fun u => (jump x (s + u), d (s + u)))

/-- The points of the jumps up to the time `t`. -/
def markedUpTo (x : ℝ≥0 → ℝ) (d : ℝ≥0 → 𝓓) (t : ℝ≥0) : Measure (ℝ≥0 × ℝ × 𝓓) :=
  markMeasure (jumps x ∩ Iic t) fun r => (jump x r, d r)

/-- The marked path between the times `a ≤ b`, started at zero and stopped, with its duration. -/
def markedPiece (x : ℝ≥0 → ℝ) (d : ℝ≥0 → 𝓓) (a b : ℝ≥0) : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 :=
  (piece x a b, markMeasure (jumps (piece x a b)) (fun u => (jump x (a + u), d (a + u))), b - a)

/-- A filtration for the marked process: a filtration for `X`, which knows at time `t` the marks up to `t`, and for which
the marked path after `t` is independent of the past. -/
structure IsMarkedFilt (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → 𝓓) (P : Measure Ω) : Prop where
  incr : IsIncrFilt 𝓕 X P
  marks : ∀ t, ∃ g : Ω → Measure (ℝ≥0 × ℝ × 𝓓), Measurable[𝓕 t] g ∧
    g =ᵐ[P] fun ω => markedUpTo (path X ω) (fun r => D r ω) t
  indep : ∀ t, Indep (𝓕 t)
    (MeasurableSpace.comap (fun ω => markedAfter (path X ω) (fun r => D r ω) t) inferInstance) P

/-- The running supremum `sup_{[0,t]} x`. -/
def runSup (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := sSup (x '' Icc 0 t)

/-! ## 27.F1 -/

/-- **F1(a).** Times, sizes and marks of the jumps form a Poisson process with intensity `dt ⊗ c_p z^{-1-p} dz ⊗ K_z(dy)`. -/
theorem f1_marked_poisson (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) :
    IsPoisson (fun ω => markMeasure (jumps (path X ω)) fun r => (jump (path X ω) r, D r ω))
      (leb.prod (levyUp p ⊗ₘ K)) P := by
  sorry

/-- **F1(c).** The `n`-th jump of size larger than `ε` exists and is a stopping time. -/
theorem f1_bigJump_stopping (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    (∀ᵐ ω ∂P, bigJump (path X ω) ε n ∈ jumps (path X ω) ∧ ε < jump (path X ω) (bigJump (path X ω) ε n)) ∧
      ∃ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) ∧ τ =ᵐ[P] fun ω => bigJump (path X ω) ε n := by
  sorry

/-- **27.F1**: there is no negative jump. -/
theorem f1_no_negative_jumps (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ jump (path X ω) t := by
  sorry

/-! ## 27.F3 -/

/-- **F3(a).** A filtration for the marked process exists. -/
theorem f3_marked_filtration (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t))
    (hD : HasMarks K X D P) :
    ∃ 𝓕 : Filtration ℝ≥0 mΩ, IsMarkedFilt 𝓕 X D P := by
  sorry

/-- **F3(a).** Strong Markov property of the marked process at a finite stopping time. -/
theorem f3_strong_markov (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P)
    {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsMarkedFilt 𝓕 X D P) (S : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω))
        (fun ω => markedAfter (path X ω) (fun r => D r ω) 0) P P ∧
      Indep hS.measurableSpace
        (MeasurableSpace.comap (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω)) inferInstance) P := by
  sorry

/-- **F3(a).** The pieces of the marked path between the passages of increasing depths are independent. -/
theorem f3_pieces_indep (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) (y : ℕ → ℝ)
    (hy0 : y 0 = 0) (hy : StrictMono y) :
    iIndepFun (fun n ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) (y n))
      (lineTime (path X ω) (y (n + 1)))) P := by
  sorry

/-- **F3(a).** Two pieces of equal depth have the same law. -/
theorem f3_pieces_ident (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) (a a' d : ℝ)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hd : 0 ≤ d) :
    IdentDistrib
      (fun ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) a) (lineTime (path X ω) (a + d)))
      (fun ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) a') (lineTime (path X ω) (a' + d))) P P := by
  sorry

/-- **F3(b).** All passage times exist, and the path is continuous and exact there, for all depths at once. -/
theorem f3_passages (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, 0 ≤ y → {t | path X ω t < -y}.Nonempty ∧
      path X ω (lineTime (path X ω) y) = -y ∧ Function.leftLim (path X ω) (lineTime (path X ω) y) = -y := by
  sorry

/-- **F3(b), (c).** `y ↦ τ_y` is the stable subordinator with `E e^{-qτ_y} = e^{-y q^{1/p}}`. -/
theorem f3_lineTime_subordinator (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    IsStableSub (1 / p) 1 (fun (y : ℝ≥0) ω => (lineTime (path X ω) y : ℝ)) P := by
  sorry

/-- **F3(c).** It has no drift: it is the sum of its jumps. -/
theorem f3_lineTime_pure_jump (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ y : ℝ≥0,
      let T : ℝ≥0 → ℝ := fun v => (lineTime (path X ω) v : ℝ)
      HasSum (fun v : (jumps T ∩ Iic y : Set ℝ≥0) => jump T v) (T y) := by
  sorry

/-- **F3(d).** At an independent exponential time of rate `q` the depth reached is exponential of rate `q^{1/p}`. -/
theorem f3_depth_at_exp (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (q : ℝ) (hq : 0 < q) :
    HasLaw (fun z : Ω × ℝ => -infOn (path X z.1) 0 z.2.toNNReal) (expMeasure (q ^ (1 / p))) (P.prod (expMeasure q)) := by
  sorry

/-- **27.F3 (a) without marks**, for every filtration as in `IsIncrFilt`: the increments after a finite stopping time are
independent of the past and have the law of the path. -/
theorem f3_strong_markov_path (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω u => X (S ω + u) ω - X (S ω) ω) (path X) P P ∧
      Indep hS.measurableSpace
        (MeasurableSpace.comap (fun ω (u : ℝ≥0) => X (S ω + u) ω - X (S ω) ω) MeasurableSpace.pi) P := by
  sorry

/-- **The first passage below a level after a stopping time** is almost surely equal to a stopping time. The filtration is not
assumed right continuous, so this is a statement. The level may be chosen from the past. -/
theorem f3_passage_stopping (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (R : Ω → ℝ≥0) (hR : IsStoppingTime 𝓕 fun ω => (R ω : WithTop ℝ≥0)) (a : Ω → ℝ)
    (ha : Measurable[hR.measurableSpace] a) :
    (∀ᵐ ω ∂P, {t | R ω ≤ t ∧ path X ω t < a ω}.Nonempty) ∧
      ∃ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        τ =ᵐ[P] fun ω => sInf {t | R ω ≤ t ∧ path X ω t < a ω} := by
  sorry

/-- **27.F3 (c)**: both signs in every interval `[0,ε]`. -/
theorem f3_both_signs (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → (∃ t ≤ ε, X t ω < 0) ∧ ∃ t ≤ ε, 0 < X t ω := by
  sorry

/-- **27.F3 (c)**: immediately after every jump the path falls below its value at the jump. -/
theorem f3_fall (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), ∀ ε : ℝ≥0, 0 < ε → infOn (path X ω) r (r + ε) < X r ω := by
  sorry

/-- **27.F3 (d)**: `X_t` has a density for `t > 0`. -/
theorem f3_density (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) (ht : 0 < t) : P.map (X t) ≪ volume := by
  sorry

/-- **27.F3 (e)**: the path is unbounded above and below. -/
theorem f3_unbounded (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ¬ BddAbove (range (path X ω)) ∧ ¬ BddBelow (range (path X ω)) := by
  sorry

/-- **Inside the proof of 27.F4, used by 32.L1.** The running supremum moves only by jumps, for all `t` at once. -/
theorem f4_sup_by_jumps (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun r : (jumps (path X ω) ∩ Iic t : Set ℝ≥0) =>
        max (path X ω r - Function.leftLim (runSup (path X ω)) r) 0) (runSup (path X ω) t) := by
  sorry

/-! ## 27.F5: deterministic, every good path, all times at once -/

/-- **F5(a)**, the left limit form of (vertical); the right continuous form is `IsGoodPath.vertical`. -/
theorem f5_vertical_left {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (t : ℝ≥0) :
    HasSum (fun r : jumps x => if (r : ℝ≥0) < t then height x r t else 0) (Function.leftLim x t - infOn x 0 t) := by
  sorry

/-- **F5(b)**, (zeroX). -/
theorem f5_zero {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {s t : ℝ≥0} (hst : s < t) :
    loopDist x s t = 0 ↔ Function.leftLim x s = Function.leftLim x t ∧ Function.leftLim x t = infOn x s t := by
  sorry

/-- **F5(c)**, at a passage time of the line. -/
theorem f5_at_lineTime {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (y : ℝ) (hy : 0 ≤ y) :
    lineCoord x (lineTime x y) = y ∧ ∀ r ∈ jumps x, height x r (lineTime x y) = 0 := by
  sorry

/-- **F5(c)**, at a passage time of a circle: older heights and the line coordinate are those at `r`, later heights vanish. -/
theorem f5_at_circleTime {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) {h : ℝ}
    (hh : h ∈ Icc 0 (jump x r)) :
    height x r (circleTime x r h) = h ∧ lineCoord x (circleTime x r h) = lineCoord x r ∧
      (∀ r' ∈ jumps x, r' < r → height x r' (circleTime x r h) = height x r' r) ∧
      ∀ r' ∈ jumps x, r < r' → height x r' (circleTime x r h) = 0 := by
  sorry

/-- **F5(d)** (31.B2). The intervals `(x_t - inf_{[r,t]} x, x_t - x_{r-}]` of the circles in progress at `t` are disjoint
and come in the order of decreasing `r`; their lengths are the heights, whose sum is (vertical). -/
theorem f5_intervals_order {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {r r' t : ℝ≥0} (hr : r ∈ jumps x) (hr' : r' ∈ jumps x)
    (hrr' : r < r') (hr't : r' ≤ t) : x t - Function.leftLim x r' ≤ x t - infOn x r t := by
  sorry

/-! ## 27.F7 -/

/-- **F7(a).** A fixed positive time is the only visit of its point, and the point is off the line. -/
theorem f7_fixed_time (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ ω ∂P, (∀ s, contour (path X ω) s = contour (path X ω) t → s = t) ∧
      ∀ y : ℝ, 0 ≤ y → contour (path X ω) t ≠ linePt (path X ω) y := by
  sorry

/-- **F7(b).** The root of every circle is visited exactly twice. -/
theorem f7_roots (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), r ≠ circleTime (path X ω) r 0 ∧
      {s | contour (path X ω) s = contour (path X ω) r} = {r, circleTime (path X ω) r 0} := by
  sorry

/-- **F7(c).** On every circle, at almost every height there is one visit, and the point is off the line. -/
theorem f7_circle_points (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), ∀ᵐ h ∂(volume : Measure ℝ).restrict (Icc 0 (jump (path X ω) r)),
      (∀ s, contour (path X ω) s = circlePt (path X ω) r h → s = circleTime (path X ω) r h) ∧
        ∀ y : ℝ, 0 ≤ y → circlePt (path X ω) r h ≠ linePt (path X ω) y := by
  sorry

/-- **F7(d).** A fixed point of the line is visited once: `line_single` (`LevGood`). -/
theorem f7_line_point (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (y : ℝ) (hy : 0 < y) :
    ∀ᵐ ω ∂P, ∀ s, contour (path X ω) s = linePt (path X ω) y → s = lineTime (path X ω) y :=
  line_single hp hX hy

/-- **F7(e), first half.** At the times of a countable random set independent of `X` the points are visited once. -/
theorem f7_independent_times (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (C : ℕ → Ω → ℝ≥0)
    (hC : ∀ n, Measurable (C n)) (hind : IndepFun (path X) (fun ω n => C n ω) P) :
    ∀ᵐ ω ∂P, ∀ n, 0 < C n ω → ∀ s, contour (path X ω) s = contour (path X ω) (C n ω) → s = C n ω := by
  sorry

/-- **F7(e), second half** (29.N2(d)): the set of times at which the contour is on the line is Lebesgue null. -/
theorem f7_line_times_null (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, leb {t | ∃ y : ℝ, 0 ≤ y ∧ contour (path X ω) t = linePt (path X ω) y} = 0 := by
  sorry

/-- **F7(e), second half** (29.N2(d)): a countable random set independent of `X` misses these times. -/
theorem f7_independent_times_off_line (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (C : ℕ → Ω → ℝ≥0)
    (hC : ∀ n, Measurable (C n)) (hind : IndepFun (path X) (fun ω n => C n ω) P) :
    ∀ᵐ ω ∂P, ∀ n, 0 < C n ω → ∀ y : ℝ, 0 ≤ y → contour (path X ω) (C n ω) ≠ linePt (path X ω) y := by
  sorry

end MoT.Sec27
