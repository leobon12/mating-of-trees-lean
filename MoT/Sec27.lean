import MoT.LevRegenDef
import MoT.LevTreeDef

/-!
# Section 27: the forms of 27.F1, F3, F4, F5 and F7 which Sections 28 to 35 use (statements)

`paper/proof.tex`, Section 27.

Already typed elsewhere and not repeated here:
* F1(a) without marks: `Pf.S27_F1.jumps_isPoisson` (`LevOpen`); F1(b), one measurable function of the jumps: `Pf.S27_F1.recovery` (`LevGood`).
* F4: `S27F4.ae_isGoodPath` (`LevGood`); here only `S27F4.f4_sup_by_jumps`, which stands inside its proof and is used by 32.L1.
* F5: the right continuous (vertical), (fall), the pseudometric, the continuity and the isometric line and circles are fields of
  `IsGoodPath` and the theorems `IsGoodPath.core`, `IsGoodPath.disjoint` (`LevGood`).
* F7(b), the almost every height half of (c), and (a) without "off the line": `lemma_27_2`, `lemma_27_2_time` (`LevTree`);
  they are stated again below in the joint form the users take.
* F8: `S27F8.jumpClock` (`LevGood`).

Points to check first:
1. Paths are regular only almost surely, so "stopping time" is stated as: there is a stopping time equal to the given random
   time almost surely.
2. `IsMarkedFilt` asks the marks up to time `t` to be known at time `t` only up to a null set, for the same reason;
   `Pf.S27_F3.f3_marked_filtration` says that such a filtration exists.
3. `bigJump`, `lineTime`, `circleTime` are infima with the value `0` on the empty set; the statements say that the sets are not
   empty where it matters.
4. `IsLevy` gives the `X t` only almost everywhere measurable, a filtration needs them measurable: `Pf.S27_F3.f3_marked_filtration` asks it.
5. `S27F4.f4_sup_by_jumps` is about the process `X` with upward jumps: 32.L1 applies it to `X = -Y`.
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

end MoT.Sec27
