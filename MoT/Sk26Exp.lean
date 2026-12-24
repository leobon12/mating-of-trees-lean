import MoT.Sk26Def
import MoT.Sk24Def

/-!
# Section 26, words 2: the sample read in both orders and at all scales, curves of the closed disk, the coupled experiments

Text `39-transfer.tex` 61-92 (scales, reversed order), 111-179 (curves of the closed disk), 306-383 (coupling).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26

open MoT.Sfc MoT.Lev
open MoT.S02C9 (Mk)

/-! ## The sample in the order `e`, with lengths multiplied by `c` -/

/-- The curve run forwards (`right`) or backwards (`left`), with the clock multiplied by `c²`: `t ↦ η(± t/c²)`. -/
def turnC (e : Side) (c : ℝ) (η : Contour) : Contour := retime η fun t => e.sign * t / c ^ 2

/-- The pair of lengths of `turnC e c η`: `c Z(t/c²)`, or `c 𝔰 Z(-t/c²)` backwards, where the colours are exchanged (`eq:delta`). -/
def turnZ (e : Side) (c : ℝ) (z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ := c • e.select (z (-(t / c ^ 2))).swap (z (t / c ^ 2))

/-- The field with all lengths multiplied by `c`, all areas by `c²`: `h + (2/γ) log c`. -/
def scaleF (γ c : ℝ) (h : PlaneField) : PlaneField := shift h (2 / γ * Real.log c)

/-- The curve of a timed disk which begins at the time `s`, constant before (and after its lifetime). -/
def TDisk.late (q : TDisk) (s u : ℝ) : ℂ := q.curve (u - s)

/-! ## Curves of the closed disk (Lemma 26.2) -/

/-- `β` is a continuous curve of the closed unit disk on `[0,ζ]`, constant on `[0,σ]` and on `[τ,ζ]`, onto in `[σ,τ]`, with both ends on the
circle; almost every time of `[σ,τ]` is the only visit of its point; the times in the open disk are dense in `[σ,τ]`. -/
structure DiskCurve (ζ σ τ : ℝ) (β : ℝ → ℂ) : Prop where
  nonneg : 0 ≤ σ
  lt : σ < τ
  le : τ ≤ ζ
  cont : ContinuousOn β (Icc 0 ζ)
  onto : β '' Icc σ τ = closedBall 0 1
  before : ∀ t ∈ Icc 0 σ, β t = β σ
  after : ∀ t ∈ Icc τ ζ, β t = β τ
  first : ‖β σ‖ = 1
  last : ‖β τ‖ = 1
  once : ∀ᵐ t, t ∈ Icc σ τ → ∀ s ∈ Icc σ τ, β s = β t → s = t
  dense : Icc σ τ ⊆ closure {t ∈ Icc σ τ | ‖β t‖ < 1}

/-- Hypothesis (R) of 24.L3 for the end pieces `[0,c]` and `[d,ζ]`: each component of the open disk without the end pieces of `α` is mapped
conformally onto such a component for `β`, so that the curves correspond, with the same times. -/
def EndsMatch (ζ c d : ℝ) (α β : ℝ → ℂ) : Prop :=
  ∀ z ∈ ball (0 : ℂ) 1 \ α '' (Icc 0 c ∪ Icc d ζ), ∃ z' ∈ ball (0 : ℂ) 1 \ β '' (Icc 0 c ∪ Icc d ζ), ∃ φ : ℂ → ℂ,
    let C := connectedComponentIn (ball (0 : ℂ) 1 \ α '' (Icc 0 c ∪ Icc d ζ)) z
    let C' := connectedComponentIn (ball (0 : ℂ) 1 \ β '' (Icc 0 c ∪ Icc d ζ)) z'
    DifferentiableOn ℂ φ C ∧ BijOn φ C C' ∧ (∀ t ∈ Icc 0 ζ, α t ∈ C ↔ β t ∈ C') ∧ ∀ t ∈ Icc 0 ζ, α t ∈ C → φ (α t) = β t

/-- Hypothesis (F) of 24.L3: two times of `[σ,τ]` at which `β` is at one point of the open disk are joined by at most `6M` links of the pair `e` with
times in `[σ,τ]`. -/
def FibreBound (M : ℕ) (e : ℝ → ℝ × ℝ) (σ τ : ℝ) (β : ℝ → ℂ) : Prop :=
  ∀ s ∈ Icc σ τ, ∀ t ∈ Icc σ τ, β s = β t → ‖β s‖ < 1 →
    ∃ m ≤ 6 * M, ∃ p : ℕ → ℝ, p 0 = s ∧ p m = t ∧ (∀ q ≤ m, p q ∈ Icc σ τ) ∧
      ∀ q < m, ∃ c, (p q, p (q + 1)) ∈ treeRel fun v => coord c (e v)

/-! ## Centred data -/

/-- The half-plane chart of the unit disk with the root `x`, `|x| = 1`, at `∞`: `w ↦ i (x + w)/(x - w)`. For `x = 1` the inverse of `cayley`. -/
def rootAt (x w : ℂ) : ℂ := Complex.I * (x + w) / (x - w)

/-- **`N(μ, x)`**: the area `μ` of a disk with the root `x`, in the centred chart of the half-plane. -/
def centredArea (μ : Measure ℂ) (x : ℂ) : Measure ℂ :=
  (μ.map (rootAt x)).map (Pf.S24_N10.medianChart (μ.map (rootAt x)))

/-! ## The experiments under `ℙ°( · | Y > R)` -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- The local time of the simultaneous running minima, given by the count of gaps, index `1 - p/2 = 1 - 2/γ²`. A constant factor does not
change the law `ℙ°` or the tagged bead. -/
structure MinClock (γ : ℝ) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) : Prop where
  meas : ∀ t, AEMeasurable (ℓ t) P
  clock : ∀ᵐ x ∂P, IsClock (simMin (path Z x)) (path ℓ x)
  count : ∀ᵐ x ∂P, GapClock (1 - 2 / γ ^ 2) (simMin (path Z x)) (path ℓ x)

/-- The space of an experiment: sample, record time `T`, uniform variable of the tag. -/
abbrev Exper (Ω : Type) : Type := (Ω × ℝ≥0) × ℝ

/-- The law of the experiment: `ℙ°( · | Y > R)` with the independent uniform variable which gives the tag. -/
def expLaw (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ) : Measure (Exper Ω) :=
  cond (Sk24.tagExp P ℓ Z) {q | R < Sk24.bankY Z q.1}

/-- `e_n(u) = R⁻¹ 𝔰(Z_{T - R² u} - Z_T)`, constant for `u ≥ T/R²`. -/
def expPath (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ≥0) (q : Exper Ω) (u : ℝ≥0) : ℝ × ℝ :=
  (R : ℝ)⁻¹ • (Z (q.1.2 - R ^ 2 * u) q.1.1 - Z q.1.2 q.1.1).swap

/-- `σ_n = (T - d)/R²`: the reversed scaled time at which the tagged bead `(c,d)` begins. -/
def expStart (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ≥0) (q : Exper Ω) : ℝ≥0 := (q.1.2 - Sk24.tagClose ℓ Z q) / R ^ 2

/-- `τ_n = (T - c)/R²`: the reversed scaled time at which the tagged bead `(c,d)` ends. -/
def expStop (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ≥0) (q : Exper Ω) : ℝ≥0 := (q.1.2 - Sk24.tagOpen ℓ Z q) / R ^ 2

/-- `q'` is the timed disk of the tagged bead of the experiment `q`, read backwards, in units of length `R`: the root is the closing point of
the bead, the lifetime is `τ_n - σ_n`. Its curve in the time of `e_n` is `q'.late σ_n`. -/
def IsTagDisk (γ : ℝ) (h : Ω → PlaneField) (η : Ω → Contour) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ≥0) (q : Exper Ω)
    (q' : TDisk) : Prop :=
  IsTimedDisk γ (scaleF γ (R : ℝ)⁻¹ (h q.1.1)) (turnC .left (R : ℝ)⁻¹ (η q.1.1)) (-(Sk24.tagClose ℓ Z q / R ^ 2 : ℝ))
    (-(Sk24.tagOpen ℓ Z q / R ^ 2 : ℝ)) q'

/-- The space of the coupling: the sample with the label of its selected gap, and all experiments. -/
abbrev Joint (Ω : Type) : Type := (Ω × ℝ≥0) × (ℕ → Exper Ω)

/-- The mark `(e, ζ)` of the selected gap. -/
def selMark (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (w : Joint Ω) : Mk := gapMark (path ℓ w.1.1) (path Z w.1.1) w.1.2

/-- **The coupling on increasing windows**, `eq:window` with its additions. `ℓ` is the clock of the ancestor-free set, `m` that of the
simultaneous minima; `N` is the law `ℚ_{m,1}` of the sample with a selected jump of colour `L`. All statements but the first four are almost
sure, for each sample separately from some `n` on. -/
structure IsCoupling (P : Measure Ω) (N : Measure (Ω × ℝ≥0)) (ℓ m : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R un : ℕ → ℝ≥0)
    (Q : Measure (Joint Ω)) : Prop where
  prob : IsProbabilityMeasure Q
  scale : (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧ (∀ n, 0 < un n) ∧ Tendsto un atTop (𝓝 0)
  actual : Q.map Prod.fst = N
  exper : ∀ n, Q.map (fun w => w.2 n) = expLaw P m Z (R n)
  life : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, (w.2 n).1.2 / R n ^ 2 = (selMark ℓ Z w).2
  size : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, Sk24.bankY Z (w.2 n).1 / R n = coord .left ((selMark ℓ Z w).1 (selMark ℓ Z w).2)
  agree : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, EqOn (expPath Z (R n) (w.2 n)) (selMark ℓ Z w).1 (Icc (un n) ((selMark ℓ Z w).2 - un n))
  term : ∀ᵐ w ∂Q, ∀ ε > 0, ∀ᶠ n in atTop, ∀ u ∈ Icc ((selMark ℓ Z w).2 - un n) (selMark ℓ Z w).2,
    dist (expPath Z (R n) (w.2 n) u) ((selMark ℓ Z w).1 (selMark ℓ Z w).2) < ε
  /-- the tagged bead is a bead of the prefix -/
  bead : ∀ᵐ w ∂Q, ∀ n, IsGap (simMin (path Z (w.2 n).1.1)) (Sk24.tagOpen m Z (w.2 n)) (Sk24.tagClose m Z (w.2 n)) ∧
    Sk24.tagClose m Z (w.2 n) ≤ (w.2 n).1.2
  /-- the durations of the other beads are negligible -/
  start : ∀ᵐ w ∂Q, Tendsto (fun n => expStart m Z (R n) (w.2 n)) atTop (𝓝 0)
  stop : ∀ᵐ w ∂Q, Tendsto (fun n => expStop m Z (R n) (w.2 n)) atTop (𝓝 (selMark ℓ Z w).2)
  /-- so are the lengths of their right banks, and the whole left bank -/
  right : ∀ᵐ w ∂Q, Tendsto (fun n => (Sk24.bankY Z (w.2 n).1 - Sk24.tagY m Z (w.2 n)) / R n) atTop (𝓝 0)
  left : ∀ᵐ w ∂Q, Tendsto (fun n => Sk24.bankX Z (w.2 n).1 / R n) atTop (𝓝 0)

end MoT.Sk26
