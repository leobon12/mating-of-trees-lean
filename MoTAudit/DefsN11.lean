import Mathlib

/-! # Mating of trees: the definitions behind the statement of `MoTAudit.item_11_7`.

This file imports Mathlib only. The definitions below are copied, under their own names, from the files named in the
headings (`-- line N` is the line at which the declaration stands in that file): exactly the declarations which the
statement uses. Of the lines of declarations, 223 are definitions, structures and instances, and 0 belong to the 0
declarations beginning `theorem` or `lemma`, from which some definitions are built. The line `run_cmd` at the head of
each part empties a cache of Lean, so that the part is compiled like its file in the library, on its own.
-/

set_option autoImplicit false

/-! ### From `QuantumZipper/Common/Basic.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CommCStarAlgebra.toNormedCommRing CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory

namespace QuantumZipper

-- line 22
/-- The open upper half-plane `ℍ = {z : Im z > 0}`, as a subset of `ℂ`. -/
def H : Set ℂ := {z | 0 < z.im}

end QuantumZipper

end

end

/-! ### From `QuantumZipper/Loewner/Forward.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CommCStarAlgebra.toNormedCommRing CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory Set Filter Classical
open scoped Topology ENNReal NNReal

namespace QuantumZipper

-- line 27
/-- `IsForwardSol W z T u` says that `u : ℝ → ℂ` is a solution on `[0,T]` of the forward
centered flow `f_t = g_t − W_t` started at `f_0 = z`, i.e. `u` is continuous on `[0,T]`, never
vanishes there (so `z` has not yet been swallowed), and satisfies the centered integral
equation `u t = z - W t + ∫_0^t 2/u s ds`. -/
def IsForwardSol (W : ℝ → ℝ) (z : ℂ) (T : ℝ) (u : ℝ → ℂ) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Icc (0 : ℝ) T,
    u t ≠ 0 ∧ u t = z - W t + ∫ s in (0 : ℝ)..t, 2 / u s

-- line 35
/-- The swallowing time of `z` under the forward flow driven by `W`: the supremum, in `ℝ≥0∞`,
of the `T ≥ 0` such that a solution of the centered forward flow exists on `[0,T]`. -/
def swallowTime (W : ℝ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {T : ℝ | 0 ≤ T ∧ ∃ u, IsForwardSol W z T u})

-- line 40
/-- The forward hull at time `T`: the points of `ℍ` already swallowed by time `T`. -/
def fwdHull (W : ℝ → ℝ) (T : ℝ) : Set ℂ := {z ∈ H | swallowTime W z ≤ ENNReal.ofReal T}

end QuantumZipper

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsFilteredBrownianReal.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- `B` is a standard real Brownian motion with respect to the filtration `𝓕` ("a Brownian
motion `B` in their joint filtration", Specification p. 3 and Definition 2.1, p. 20): `B` is a
Brownian motion (Mathlib's `IsBrownianReal`: Brownian finite-dimensional laws and almost surely
continuous paths), it is `𝓕`-adapted, and each increment `B_t - B_s`, `s ≤ t`, is independent of
`𝓕_s`. -/
def IsFilteredBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsBrownianReal B P ∧ Adapted 𝓕 B ∧
    ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/AdaptedBefore.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- A real process `X` that is only defined before the random time `ζ` is adapted to `𝓕`
(Definition 2.1, p. 20, "continuous adapted processes", for processes that live on `[0, ζ)`):
for every `t` and Borel `A`, the event `{t < ζ, X_t ∈ A}` belongs to `𝓕_t`. This is adaptedness
of the process killed at `ζ` (with a cemetery state); taking `A = univ` shows `{t < ζ} ∈ 𝓕_t`. -/
def AdaptedBefore {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ)
    (ζ : Ω → ℝ≥0∞) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ (t : ℝ≥0) (A : Set ℝ), MeasurableSet A →
    MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω ∧ X t ω ∈ A}

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/ForceWord_ThresholdCondition.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- The continuation-threshold condition at a state `(w, vL, vR)` of a force word with weights `(ρL; ρR)`
(Specification p. 3, display defining `T_*`; Definition 2.1, p. 20): for some side `q ∈ {L, R}`,
`∑_{i : v^{i,q} = w} ρ^{i,q} ≤ -2`. An empty sum is `0`, so it does not trigger. -/
def ForceWord.ThresholdCondition {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (w : ℝ)
    (vL : Fin nL → ℝ) (vR : Fin nR → ℝ) : Prop :=
  (∑ i ∈ Finset.univ.filter (fun i => vL i = w), ρL i) ≤ -2 ∨
    (∑ i ∈ Finset.univ.filter (fun i => vR i = w), ρR i) ≤ -2

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsIntegratedSLEPath.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 24
/-- The deterministic (pathwise) part of an integrated `SLE_a(ρ)` driving evolution with
lifetime `ζ`, for the force word with positions `(xL; xR)` and weights `(ρL; ρR)` (Specification p. 3,
(1.10)–(1.11) and the paragraph after them; Definition 2.1, pp. 20; Aux. lemma 3, p. 24 for the reading of the
threshold as a maximal lifetime). Paths are indexed by `ℝ≥0`; time integrals are interval integrals over `ℝ` of
`s ↦ f s.toNNReal`. The conjuncts, in order:

* `w 0 = 0`, `vL i 0 = x_{i,L}`, `vR i 0 = x_{i,R}`;
* `w`, `vL i`, `vR i` are continuous on `[0, ζ)`;
* for `t < ζ`: the side ordering, absolute integrability of every reciprocal gap on `[0, t]`, and
  the integrated equations (1.10)–(1.11) (the value of `x⁻¹` at `0` is Lean's `0`; the source
  allows any value on the Lebesgue-null collision sets);
* every collision set `{s < ζ : w s = v^{i,q} s}` is Lebesgue-null;
* the threshold condition fails at every `t < ζ` (`ζ ≤ T_*`);
* maximality (`ζ = T_*`): if `ζ = 0` the seed `(0, x)` satisfies the threshold condition, and if
  `0 < ζ < ∞` every continuous limit of the state at `ζ⁻` satisfies it. -/
def IsIntegratedSLEPath (a : ℝ) {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (w : ℝ≥0 → ℝ) (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ) (b : ℝ≥0 → ℝ)
    (ζ : ℝ≥0∞) : Prop :=
  -- w_zero
  w 0 = 0 ∧
  -- vL_zero
  (∀ i, vL i 0 = xL i) ∧
  -- vR_zero
  (∀ i, vR i 0 = xR i) ∧
  -- continuousOn_w
  ContinuousOn w {t | (t : ℝ≥0∞) < ζ} ∧
  -- continuousOn_vL
  (∀ i, ContinuousOn (vL i) {t | (t : ℝ≥0∞) < ζ}) ∧
  -- continuousOn_vR
  (∀ i, ContinuousOn (vR i) {t | (t : ℝ≥0∞) < ζ}) ∧
  -- antitone_vL
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → Antitone fun i => vL i t) ∧
  -- vL_le_w
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i, vL i t ≤ w t) ∧
  -- w_le_vR
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i, w t ≤ vR i t) ∧
  -- monotone_vR
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → Monotone fun i => vR i t) ∧
  -- integrable_gapL
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i,
    IntervalIntegrable (fun s : ℝ => (w s.toNNReal - vL i s.toNNReal)⁻¹) volume 0 t) ∧
  -- integrable_gapR
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i,
    IntervalIntegrable (fun s : ℝ => (w s.toNNReal - vR i s.toNNReal)⁻¹) volume 0 t) ∧
  -- w_eq
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
    w t = Real.sqrt a * b t
      + (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (w s.toNNReal - vL i s.toNNReal))
      + (∑ i, ∫ s in (0 : ℝ)..t, ρR i / (w s.toNNReal - vR i s.toNNReal))) ∧
  -- vL_eq
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i,
    vL i t = xL i + ∫ s in (0 : ℝ)..t, 2 / (vL i s.toNNReal - w s.toNNReal)) ∧
  -- vR_eq
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i,
    vR i t = xR i + ∫ s in (0 : ℝ)..t, 2 / (vR i s.toNNReal - w s.toNNReal)) ∧
  -- volume_collisionL
  (∀ i,
    volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = vL i s.toNNReal} = 0) ∧
  -- volume_collisionR
  (∀ i,
    volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = vR i s.toNNReal} = 0) ∧
  -- not_threshold
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
    ¬ ForceWord.ThresholdCondition ρL ρR (w t) (fun i => vL i t) (fun i => vR i t)) ∧
  -- threshold_of_eq_zero
  (ζ = 0 → ForceWord.ThresholdCondition ρL ρR 0 xL xR) ∧
  -- threshold_of_tendsto
  ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = ζ →
    ∀ (w₀ : ℝ) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ),
      Tendsto (fun t => (w t, fun i => vL i t, fun i => vR i t)) (𝓝[<] T)
        (𝓝 (w₀, vL₀, vR₀)) →
      ForceWord.ThresholdCondition ρL ρR w₀ vL₀ vR₀

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsIntegratedSLEEvolution.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 26
/-- An integrated `SLE_a(ρ)` driving evolution for the force word with positions `(xL; xR)` and weights
`(ρL; ρR)` on the filtered probability space `(Ω, 𝓕, P)`, with lifetime `ζ` (Specification p. 3; Definition 2.1,
p. 20): a Brownian motion `B` in the filtration, coordinates `W`, `V^{i,q}` that are adapted on `[0, ζ)`, and almost
surely the pathwise conditions `IsIntegratedSLEPath`. The lifetime `ζ` is the continuation
threshold `T_*`. -/
def IsIntegratedSLEEvolution (a : ℝ) {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ)
    (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) : Prop :=
  -- brownian
  IsFilteredBrownianReal 𝓕 B P ∧
  -- adapted_W
  AdaptedBefore 𝓕 ζ W ∧
  -- adapted_VL
  (∀ i, AdaptedBefore 𝓕 ζ (VL i)) ∧
  -- adapted_VR
  (∀ i, AdaptedBefore 𝓕 ζ (VR i)) ∧
  -- ae_path
  ∀ᵐ ω ∂P, IsIntegratedSLEPath a xL xR ρL ρR (fun t => W t ω) (fun i t => VL i t ω)
    (fun i t => VR i t ω) (fun t => B t ω) (ζ ω)

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsFilling.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- `K` is the filling of `A` in `ℍ`: `ℍ \ K` is the unbounded connected component of `ℍ \ A`
(Specification p. 3, "Loewner maps, hulls and clocks": "`K_t` is the filling of its range through
`t`"; Section 2.1, p. 18). For bounded `A` there is exactly one unbounded component. -/
def IsFilling (K A : Set ℂ) : Prop :=
  (∃ z ∈ QuantumZipper.H \ K,
      connectedComponentIn (QuantumZipper.H \ A) z = QuantumZipper.H \ K) ∧
    ¬ Bornology.IsBounded (QuantumZipper.H \ K)

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsGeneratingTrace.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 24
/-- `η` is a continuous generating trace on `[0, T]` (on `[0, ∞)` when `T = ∞`) of the chordal
Loewner chain (1.6) driven by `w` (Specification p. 3, "Loewner maps, hulls and clocks"; Theorem
1.3, p. 4): `η 0 = 0`, `η` is continuous on `{t | t ≤ T}`, and for every `t < T` the filled hull
`K_t = QuantumZipper.fwdHull w t` (the points of `ℍ` swallowed by time `t`) is the filling of
`η([0, t])`. No hull is asserted at `t = T` itself. -/
def IsGeneratingTrace (w : ℝ≥0 → ℝ) (T : ℝ≥0∞) (η : ℝ≥0 → ℂ) : Prop :=
  η 0 = 0 ∧ ContinuousOn η {t | (t : ℝ≥0∞) ≤ T} ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < T →
      IsFilling (QuantumZipper.fwdHull (fun s : ℝ => w s.toNNReal) t) (η '' Set.Icc 0 t)

end InteractingSLE

end

end

/-! ### From `IGBlueprint/Laws.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]

-- line 18
/-- An observation with the specified law, allowing restriction to an event first. -/
def HasLawOn (P : Measure Ω) (F : Ω → X) (μ : Measure X) : Prop :=
  AEMeasurable F P ∧ P.map F = μ

-- line 44
/-- The observation sigma field. -/
@[instance_reducible] def observed (F : Ω → X) : MeasurableSpace Ω :=
  MeasurableSpace.comap F inferInstance

-- line 81
/-- Existence of a joint probability with a given collection of observations.
A convenient way of binding the sample space once, including its measurable structure. -/
-- line 83
structure Experiment where
-- line 84
  space : Type
-- line 85
  sigma : MeasurableSpace space
-- line 86
  law : @Measure space sigma

attribute [instance] Experiment.sigma

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Curves.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 13
abbrev Sph := OnePoint ℂ
-- line 14
def pole : Sph := OnePoint.infty
-- line 15
def pt (z : ℂ) : Sph := OnePoint.some z

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Geometry.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 34
inductive Side | left | right
-- line 35
deriving Inhabited, DecidableEq

namespace Side

-- line 48
def select {α : Type} (s : Side) (l r : α) := if s = left then l else r

end Side

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Chordal.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 32
abbrev Marks := List (ℝ × ℝ)

-- line 34
structure Word where
-- line 35
  left : Marks
-- line 36
  right : Marks
deriving Inhabited

namespace Word

-- line 43
def atSide (w : Word) (s : Side) := s.select w.left w.right

-- line 45
def xL (w : Word) (i : Fin w.left.length) : ℝ := (w.left.get i).1
-- line 46
def xR (w : Word) (i : Fin w.right.length) : ℝ := (w.right.get i).1
-- line 47
def ρL (w : Word) (i : Fin w.left.length) : ℝ := (w.left.get i).2
-- line 48
def ρR (w : Word) (i : Fin w.right.length) : ℝ := (w.right.get i).2

-- line 84
def adjacent (l r : ℝ) : Word := ⟨[(0,l)],[(0,r)]⟩

end Word

-- line 89
/-- The infinite arrays are padded with zeros after the last mark.
Unobserved values at or beyond lifetime play no role until completion. -/
-- line 91
structure Drive where
-- line 92
  W : ℝ≥0 → ℝ
-- line 93
  V : Side → ℕ → ℝ≥0 → ℝ
-- line 94
  life : ℝ≥0∞
deriving Inhabited

namespace Drive

-- line 99
/-- On continuous paths the observation is exactly the usual Borel one.
Record continuity too, since preterminal variables can take arbitrary
values outside their lifetimes. This makes continuous support measurable
even on the ambient space of all functions. -/
instance instMeasurableSpace : MeasurableSpace Drive := observed fun a : Drive =>
  (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)))

-- line 106
def left (a : Drive) (w : Word) (i : Fin w.left.length) := a.V .left i.val
-- line 107
def right (a : Drive) (w : Word) (i : Fin w.right.length) := a.V .right i.val

-- line 114
def frozen (a : Drive) (w : Word) : Prop :=
  Continuous a.W ∧ (∀ s i, Continuous (a.V s i)) ∧
  (∀ s i, (w.atSide s).length ≤ i → a.V s i = fun _ => 0) ∧
  ∀ t : ℝ≥0, a.life ≤ (t : ℝ≥0∞) →
    a.W t = a.W a.life.toNNReal ∧ ∀ s i, a.V s i t = a.V s i a.life.toNNReal

end Drive

-- line 147
structure Stage extends Drive where
-- line 148
  η : ℝ≥0 → ℂ
deriving Inhabited

namespace Stage
-- line 152
instance instMeasurableSpace : MeasurableSpace Stage := observed fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))

-- line 154
def generated (a : Stage) : Prop :=
  InteractingSLE.IsGeneratingTrace a.W a.life a.η ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → 0 ≤ (a.η t).im) ∧
  (∀ t : ℝ≥0, a.life ≤ (t : ℝ≥0∞) → a.η t = a.η a.life.toNNReal) ∧
  (a.life = ⊤ → Tendsto (pt ∘ a.η) atTop (𝓝 pole))

end Stage

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

-- line 176
/-- Exactly the IG I filtered integral equations including killing. -/
def Evolves (q : ℝ) (w : Word) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : Ω → Drive) (B : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ InteractingSLE.IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR
    P F (fun t ω => (X ω).W t) (fun i t ω => (X ω).left w i t)
    (fun i t ω => (X ω).right w i t) B (Drive.life ∘ X)

-- line 183
def Runs (q : ℝ) (w : Word) (P : Measure Ω) (X : Ω → Stage) : Prop :=
  Measurable X ∧ (∃ F B, Evolves q w P F (Stage.toDrive ∘ X) B) ∧
  ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated

-- line 187
def IsStageLaw (q : ℝ) (w : Word) (μ : Measure Stage) : Prop :=
  ∃ (e : Experiment) (X : e.space → Stage), Runs q w e.law X ∧ HasLawOn e.law X μ

-- line 190
def stageLaw (q : ℝ) (w : Word) : Measure Stage := Classical.epsilon (IsStageLaw q w)

end IGBlueprint

end

end

/-! ### From `MoT/S11GDef.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.S11G

-- line 27
/-- The rescaled chord `c/ε` in its own capacity time `u ∈ [0, ∞]`: at `u < ∞` it is at `η(ε² u)/ε`, and at
`u = ∞` it is at the point `∞` of the sphere. -/
def zoom (a : Stage) (ε : ℝ) (u : ℝ≥0∞) : Sph :=
  if u = ⊤ then pole else pt (a.η (ε ^ 2 * u.toReal).toNNReal / ε)

end MoT.S11G

end

end

/-! ### From `MoT/Num/N11_7.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.Num

-- line 13
/-- The chord `SLE_k(ρ; 0)` in `ℍ` from `0` to `∞`, `k = γ²`: driver, force points and trace in capacity time. -/
abbrev rhoLaw (γ ρ : ℝ) : Measure Stage := stageLaw (γ ^ 2) (.adjacent ρ 0)

end MoT.Num

end

end
