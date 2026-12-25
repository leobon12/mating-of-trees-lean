import Mathlib

/-! # Mating of trees: the definitions behind the statements 23.5, 23.6 and of Remark 1.12.

This file imports Mathlib only. The definitions below are copied, under their own names, from the files named in the
headings (`-- line N` is the line at which the declaration stands in that file): exactly the declarations which the
statements use.

Of the lines of declarations, 1340 are definitions, structures and instances, and 1 belong to the 1 declarations beginning
`theorem` or `lemma`, whose proofs the kernel checks; each is marked `existence proof: a reader may skip it`. The line
`run_cmd` at the head of each part empties a cache of Lean, so that the part is compiled like its file in the library.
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

-- line 28 (existence proof: a reader may skip it)
theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

-- line 34
/-- The LQG constant `Q = 2/γ + γ/2`. -/
def Qc (γ : ℝ) : ℝ := 2 / γ + γ / 2

-- line 37
/-- The imaginary-geometry constant `χ = 2/√κ − √κ/2`. -/
def chiC (κ : ℝ) : ℝ := 2 / Real.sqrt κ - Real.sqrt κ / 2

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

/-! ### From `LQGMetric/Statement/Field.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CommCStarAlgebra.toNormedCommRing CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal

namespace LQGMetric

-- line 35
/-- `𝓓(U)`: real smooth test functions with compact support in the open set `U` (mathlib). -/
abbrev TestOn (U : TopologicalSpace.Opens ℂ) : Type := 𝓓(U, ℝ)
-- line 37
/-- `𝒟'(U)`: mathlib `Distribution` (continuous linear functionals on `𝓓(U)`). -/
abbrev DistOn (U : TopologicalSpace.Opens ℂ) : Type := 𝓓'(U, ℝ)
-- line 39
/-- the cylinder σ-algebra on `𝒟'(U)`: generated by the pairings `h ↦ ⟨h, φ⟩`. (D2, F1) -/
instance DistOn.measurableSpace (U : TopologicalSpace.Opens ℂ) : MeasurableSpace (DistOn U) :=
  MeasurableSpace.comap (fun (h : DistOn U) (φ : TestOn U) => h φ) MeasurableSpace.pi

end LQGMetric

end

end

/-! ### From `QuantumZipper/GFF/Defs.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace QuantumZipper

variable {Ω : Type*} [MeasurableSpace Ω]

-- line 62
/-- Dirichlet energy of `f` on `D`, in the paper's `(f,f)_∇` normalization. -/
def dirichletEnergyOn (D : Set ℂ) (f : ℂ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ z in D, ‖fderiv ℝ f z‖ ^ 2

-- line 66
/-- Squared dual Dirichlet norm of the functional `f ↦ ∫ f dμ` on the test space `V`: this is
`Var⟨h,μ⟩` for `h = Σ αᵢ fᵢ` an orthonormal (in `(·,·)_∇`) expansion over `V`, the paper's
`Σ αᵢ fᵢ` definition of the GFF (Sheffield §1.2, §3). -/
def dualNormSq (D : Set ℂ) (V : Set (ℂ → ℝ)) (μ : Measure ℂ) : ℝ≥0∞ :=
  ⨆ f ∈ {f ∈ V | 0 < dirichletEnergyOn D f},
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2 / dirichletEnergyOn D f)

-- line 73
/-- Covariance associated to the dual Dirichlet norm, by polarization. -/
def dualCov (D : Set ℂ) (V : Set (ℂ → ℝ)) (μ ν : Measure ℂ) : ℝ :=
  ((dualNormSq D V (μ + ν)).toReal - (dualNormSq D V μ).toReal - (dualNormSq D V ν).toReal) / 2

-- line 77
/-- Smooth, compactly supported test functions with support in the open set `U`: the test
space for the zero-boundary GFF on `U`. -/
def zeroSpace (U : Set ℂ) : Set (ℂ → ℝ) :=
  {f : ℂ → ℝ | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ U}

-- line 89
/-- Admissibility class indexing `IsZeroBoundaryGFFOn`/`IsMixedGFF`: finite measures with
compact support in `closure D` and finite dual `V`-norm. -/
def IsAdmissibleDual (D : Set ℂ) (V : Set (ℂ → ℝ)) (μ : Measure ℂ) : Prop :=
  IsFiniteMeasure μ ∧ (∃ K, IsCompact K ∧ K ⊆ closure D ∧ μ Kᶜ = 0) ∧ dualNormSq D V μ < ⊤

end QuantumZipper

end

end

/-! ### From `QuantumZipper/Field/Sample.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CommCStarAlgebra.toNormedCommRing CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory Filter
open scoped Real Topology

namespace QuantumZipper

-- line 49
/-- The uniform probability measure on the circle `∂B(z,ε)` of radius `ε` centred at `z`: the
pushforward of Lebesgue measure on `[0, 2π)` under `circleMap z ε`, normalized to total
mass `1` by `(2π)⁻¹`. (For `ε ≤ 0` this reduces to the Dirac mass at `z`.) -/
def circleUnif (z : ℂ) (ε : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ • (volume.restrict (Set.Ico 0 (2 * π))).map (circleMap z ε)

end QuantumZipper

end

end

/-! ### From `QuantumZipper/LQG/Measures.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CommCStarAlgebra.toNormedCommRing CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory Filter
open scoped CompactlySupported Topology

namespace QuantumZipper

-- line 45
/-- Vague convergence of a sequence of measures on `ℂ` to a limit concentrated on the open set
`U`, finite on compact subsets of `U`: convergence of integrals against every continuous,
compactly supported test function whose support lies in `U`. -/
def IsVagueLimitOn (U : Set ℂ) (μs : ℕ → Measure ℂ) (μ : Measure ℂ) : Prop :=
  μ Uᶜ = 0 ∧ (∀ K, IsCompact K → K ⊆ U → μ K < ⊤) ∧
    ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Tendsto (fun k => ∫ z, f z ∂(μs k)) atTop (𝓝 (∫ z, f z ∂μ))

end QuantumZipper

end

end

/-! ### From `QuantumZipper/LQG/Local.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CommCStarAlgebra.toNormedCommRing CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace QuantumZipper

-- line 26
/-- Vague convergence on the open set `I ⊆ ℝ`, for fields constrained only on a subdomain
(A17): the limit `ν` is concentrated on `I`, finite on compact subsets of `I`, and the integrals
of every continuous test function with compact support inside `I` converge. This is the
real-line analogue of `IsVagueLimitOn`. -/
def IsVagueLimitOnR (I : Set ℝ) (νs : ℕ → Measure ℝ) (ν : Measure ℝ) : Prop :=
  ν Iᶜ = 0 ∧ (∀ K, IsCompact K → K ⊆ I → ν K < ⊤) ∧
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ I →
      Tendsto (fun k => ∫ t, f t ∂(νs k)) atTop (𝓝 (∫ t, f t ∂ν))

end QuantumZipper

end

end

/-! ### From `QuantumZipper/Statements/Thm11.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QuantumZipper

-- line 29
/-- The measure `ρ⁺(z) dz` of the positive part of a test function (as in `pairTest`). -/
noncomputable def testMeasPos (ρ : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (ρ z)

-- line 33
/-- The measure `ρ⁻(z) dz` of the negative part of a test function (as in `pairTest`). -/
noncomputable def testMeasNeg (ρ : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (-ρ z)

-- line 37
/-- `Cov(⟨h,ρ⟩, ⟨h,σ⟩)` for `h` a zero-boundary GFF on the open set `U`: the dual Dirichlet
covariance `dualCov U (zeroSpace U)` of `IsZeroBoundaryGFFOn U`, expanded bilinearly on the
signed measures `ρ⁺ − ρ⁻` and `σ⁺ − σ⁻`. -/
noncomputable def zeroGFFTestCov (U : Set ℂ) (ρ σ : ℂ → ℝ) : ℝ :=
  dualCov U (zeroSpace U) (testMeasPos ρ) (testMeasPos σ)
    - dualCov U (zeroSpace U) (testMeasPos ρ) (testMeasNeg σ)
    - dualCov U (zeroSpace U) (testMeasNeg ρ) (testMeasPos σ)
    + dualCov U (zeroSpace U) (testMeasNeg ρ) (testMeasNeg σ)

end QuantumZipper

end

/-! ### From `LQGMetric/Field/ZeroBoundary.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory TopologicalSpace Set
open scoped ENNReal

namespace LQGMetric

open QuantumZipper

variable {Ω : Type*} [MeasurableSpace Ω]

-- line 48
/-- The zero-boundary GFF on the open set `U`, as a law statement on a process indexed by
`𝓓(U)`: measurable, centred Gaussian, with covariance the dual Dirichlet form
`zeroGFFTestCov U φ ψ = ⟨φ, ψ⟩_{H⁻¹(U)}` (D-ZB1). -/
-- line 51
structure IsZBGFFProcess (U : Opens ℂ) (X : TestOn U → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ φ, Measurable (X φ)
  gaussian : IsGaussianProcess X P
  centered : ∀ φ, ∫ ω, X φ ω ∂P = 0
  covariance_eq : ∀ φ ψ, cov[X φ, X ψ; P] = zeroGFFTestCov U φ ψ

-- line 63
/-- Every `φ ∈ 𝓓(U)` has `φ⁺dz` and `φ⁻dz` in QZ's admissible class for `U` (finite
`H⁻¹(U)`-norm). True whenever `ℂ ∖ U` is non-polar; proved here for `U ⊆ ℍ`. -/
def ZBAdmissible (U : Opens ℂ) : Prop :=
  ∀ φ : TestOn U, IsAdmissibleDual U (zeroSpace U) (testMeasPos φ) ∧
    IsAdmissibleDual U (zeroSpace U) (testMeasNeg φ)

end LQGMetric

end

end

/-! ### From `InteractingSLE/Frozen/Spec/sleLambda.lean` -/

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
/-- `λ(a) = π / √a` (Specification p. 2, "Parameters and angle labels"). The companion
`χ(a) = 2 / √a - √a / 2` is reused: `QuantumZipper.chiC` (`QuantumZipper/Common/Basic.lean:38`). -/
def sleLambda (a : ℝ) : ℝ := Real.pi / Real.sqrt a

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/upperHalfPlaneOpens.lean` -/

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
/-- The upper half-plane `ℍ = {z : 0 < Im z}` as an open subset of `ℂ`
(`QuantumZipper.H`), the domain of the fields of Theorems 1.1–1.2. -/
def upperHalfPlaneOpens : Opens ℂ := ⟨QuantumZipper.H, QuantumZipper.isOpen_H⟩

end InteractingSLE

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

/-! ### From `InteractingSLE/Frozen/Spec/forceBoundaryData.lean` -/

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
/-- The force-word boundary data of Theorem 1.1 (p. 9) for the weights `(ρL; ρR)` at a state whose centred
force-point positions are `vL i = V̂^{i+1,L}`, `vR i = V̂^{i+1,R}`: with `λ = π/√κ`,
`−λ (1 + ∑_{i=0}^{j} ρ^{i,L})` on `[V̂^{j+1,L}, V̂^{j,L})` and `λ (1 + ∑_{i=0}^{j} ρ^{i,R})` on
`[V̂^{j,R}, V̂^{j+1,R})` (`V̂^{0,q} = 0`, `V̂^{k+1,L} = −∞`, `V̂^{ℓ+1,R} = ∞`, `ρ^{0,q} = 0`).
For `x < 0` the left marks strictly to the right of `x` are exactly the marks `1, …, j` of the
interval containing `x`; for `x ≥ 0` the right marks at or to the left of `x` are the marks
`1, …, j`. Intervals of zero length contribute no point. -/
def forceBoundaryData (κ : ℝ) {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (vL : Fin nL → ℝ)
    (vR : Fin nR → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then
    -(Real.pi / Real.sqrt κ) * (1 + ∑ i ∈ Finset.univ.filter (fun i => x < vL i), ρL i)
  else
    (Real.pi / Real.sqrt κ) * (1 + ∑ i ∈ Finset.univ.filter (fun i => vR i ≤ x), ρR i)

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/forceJumpSet.lean` -/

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
/-- The finite set of possible jump points of `forceBoundaryData`: `0` and the force points. -/
def forceJumpSet {nL nR : ℕ} (vL : Fin nL → ℝ) (vR : Fin nR → ℝ) : Set ℝ :=
  insert 0 (Set.range vL ∪ Set.range vR)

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

-- line 26
/-- Equality of joint measures on rectangles. No restriction on values of K
outside the law of the conditioning data. -/
def Given (P : Measure Ω) (F : Ω → X) (G : Ω → Y) (K : X → Measure Y) : Prop :=
  AEMeasurable F P ∧ AEMeasurable G P ∧ AEMeasurable K (P.map F) ∧
  (∀ᵐ x ∂P.map F, IsProbabilityMeasure (K x)) ∧
  ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
    P {ω | F ω ∈ A ∧ G ω ∈ B} = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P

-- line 39
/-- Each input in the indicated set, including inputs of measure zero.
The map has a Borel extension. -/
def ProbKernelOn (D : Set X) (K : X → Measure Y) : Prop :=
  (∃ L : X → Measure Y, Measurable L ∧ EqOn L K D) ∧ ∀ x ∈ D, IsProbabilityMeasure (K x)

-- line 44
/-- The observation sigma field. -/
@[instance_reducible] def observed (F : Ω → X) : MeasurableSpace Ω :=
  MeasurableSpace.comap F inferInstance

-- line 48
/-- Events equal modulo P to some event in m. -/
def Known (P : Measure Ω) (m : MeasurableSpace Ω) (A : Set Ω) : Prop :=
  ∃ B : Set Ω, MeasurableSet[m] B ∧ (∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B)

-- line 54
def Coupling (J : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop :=
  J.map Prod.fst = μ ∧ J.map Prod.snd = ν

-- line 57
def normalize (μ : Measure X) : Measure X := (μ univ)⁻¹ • μ

-- line 59
def weight (μ : Measure X) (w : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (w x))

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
-- line 16
def realPt (x : ℝ) : Sph := pt x
-- line 17
def value (p : Sph) : ℂ := p.elim 0 id
-- line 18
def atInfinity (f : ℂ → ℂ) : Sph → Sph := OnePoint.map f

-- line 22
/-- Great-circle distance under stereographic projection to the unit sphere. -/
def sdist (x y : Sph) : ℝ :=
  let g := fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2)
  2 * Real.arcsin (x.elim (y.elim 0 (fun w => 1 / g w))
    (fun z => y.elim (1 / g z) (fun w => ‖z - w‖ / (g z * g w))))

-- line 32
abbrev RawCurve := C(unitInterval, Sph)

-- line 34
def matchCost (f g : RawCurve) : ℝ :=
  sInf {r | ∃ e : unitInterval ≃o unitInterval,
    r = sSup (range fun u => sdist (f u) (g (e u)))}

-- line 38
def Curve := Quot (fun f g : RawCurve => matchCost f g = 0)

namespace Curve

-- line 42
def ofRaw : RawCurve → Curve := Quot.mk (fun f g : RawCurve => matchCost f g = 0)

-- line 44
instance instInhabited : Inhabited Curve := ⟨ofRaw default⟩

-- line 46
/-- Invalid inputs are never used to represent a trace. -/
def ofFun (f : ℝ → Sph) : Curve :=
  ofRaw (Classical.epsilon (fun p : RawCurve => ∀ u, p u = f u))

-- line 50
def const (z : Sph) : Curve := ofFun fun _ => z

-- line 52
def fd (a b : Curve) : ℝ := matchCost (Quot.out a) (Quot.out b)

-- line 54
/-- Borel structure for the uniform Fréchet metric. -/
instance instMeasurableSpace : MeasurableSpace Curve :=
  MeasurableSpace.generateFrom {A | ∃ a r, A = {b | fd a b < r}}

-- line 58
/-- Prefix variation above the mesh, invariant under nondecreasing changes of clock. -/
def truncatedVariation (p : RawCurve) (t : unitInterval) (δ : ℝ) : ℝ :=
  sSup {r | ∃ (n : ℕ) (u : ℕ → unitInterval), Monotone u ∧ u 0 = 0 ∧ u n = t ∧
    r = ∑ i ∈ Finset.range n, max (sdist (p (u i)) (p (u (i+1))) - δ) 0}

-- line 63
def clock (p : RawCurve) (t : unitInterval) : ℝ :=
  ∑' n : ℕ, let δ := (1/2 : ℝ) ^ (n+1)
            let v := truncatedVariation p t δ
            δ * v / (1 + v)

-- line 68
/-- The unique constant clock-speed representative, also for a singleton.
The arbitrary representatives in fd occur only under an invariant. -/
def rep (c : Curve) : RawCurve :=
  Classical.epsilon fun p => ofRaw p = c ∧ ∀ t, clock p t = (t : ℝ) * clock p 1

-- line 73
def run (c : Curve) (t : ℝ) : Sph :=
  if h : t ∈ unitInterval then c.rep ⟨t,h⟩ else if t < 0 then c.rep 0 else c.rep 1

-- line 76
def start (c : Curve) := c.run 0
-- line 77
def finish (c : Curve) := c.run 1
-- line 78
def trace (c : Curve) := c.run '' unitInterval

-- line 80
def finiteTrace (c : Curve) : Set ℂ := pt ⁻¹' c.trace

-- line 87
def part (c : Curve) (a b : ℝ) : Curve := ofFun fun s => c.run (a + (b-a)*s)

-- line 89
def rev (c : Curve) : Curve := c.part 1 0

-- line 91
def map (c : Curve) (f : Sph → Sph) : Curve := ofFun (f ∘ c.run)

-- line 93
/-- A join is used only on incident traversals. A pause at the join is invisible. -/
def join (a b : Curve) : Curve :=
  ofFun fun t => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1)

end Curve

-- line 132
/-- Local uniform convergence on a curve clock through changes of speed. -/
def directedLimit {ι : Type} (L : Filter ι) (c : ι → Curve) (a : Curve) : Prop :=
  Tendsto (fun i => (c i).fd a) L (𝓝 0)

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

-- line 14
abbrev Region := Set Sph
-- line 15
abbrev SphereMap := Sph → Sph

-- line 17
def D := Metric.ball (0 : ℂ) 1

-- line 19
def H := QuantumZipper.H
-- line 20
def disc : Region := pt '' D
-- line 21
def half : Region := pt '' H

-- line 23
def cis (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)
-- line 24
def cpt (u : ℝ) := pt (cis u)

-- line 27
def translate (a : ℂ) : SphereMap := atInfinity (fun z => z + a)

-- line 29
def invert : SphereMap := fun x =>
  x.elim (pt 0) (fun z => if z = 0 then pole else pt z⁻¹)

-- line 34
inductive Side | left | right
-- line 35
deriving Inhabited, DecidableEq

namespace Side

-- line 48
def select {α : Type} (s : Side) (l r : α) := if s = left then l else r

end Side

-- line 57
def IsRegion {X : Type} [TopologicalSpace X] (U : Set X) : Prop :=
  IsOpen U ∧ IsConnected U

-- line 60
def IsComp {X : Type} [TopologicalSpace X] (A U : Set X) : Prop :=
  ∃ z ∈ A, U = connectedComponentIn A z

-- line 63
def componentsOf {X : Type} [TopologicalSpace X] (A : Set X) : Set (Set X) :=
  {U | IsComp A U}

-- line 66
def localCoord (f : SphereMap) : ℂ → ℂ := value ∘ f ∘ pt

-- line 68
/-- A continuous bijection holomorphic away from the isolated poles. Removable
singularities of the reciprocal give the same definition in the infinity chart. -/
def IsUniformization (f : SphereMap) (U V : Region) : Prop :=
  IsRegion U ∧ IsRegion V ∧ BijOn f U V ∧ ContinuousOn f U ∧
  ∀ z, pt z ∈ U → f (pt z) ≠ pole → DifferentiableAt ℂ (localCoord f) z

-- line 74
def Extended (f : SphereMap) (U V : Region) : Prop :=
  IsUniformization f U V ∧ ContinuousOn f (closure U)

-- line 90
def InverseOn (f : SphereMap) (U : Region) : SphereMap :=
  fun y => Classical.epsilon (fun x => x ∈ U ∧ f x = y)

-- line 95
def ArgOf (x : ℝ) (z : ℂ) : Prop := z ≠ 0 ∧ z = (‖z‖ : ℂ) * cis x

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

-- line 16
abbrev lam := InteractingSLE.sleLambda
-- line 17
abbrev chi := QuantumZipper.chiC

-- line 19
def period (k : ℝ) := 2 * π * chi k

-- line 21
def crit (q : ℝ) := q/2 - 4

-- line 23
def flowing (k : ℝ) : Prop := 0 < k ∧ k < 4

-- line 26
instance optionSigma {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom (insert {none} {B | ∃ A : Set α, MeasurableSet A ∧ B = some '' A})

-- line 29
instance listSigma {α : Type} [MeasurableSpace α] : MeasurableSpace (List α) :=
  MeasurableSpace.comap (fun l : List α => fun i : ℕ => l[i]?) inferInstance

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

-- line 75
def heights (w : Word) (q : ℝ) :=
  InteractingSLE.forceBoundaryData q w.ρL w.ρR w.xL w.xR

-- line 78
def marks (w : Word) := InteractingSLE.forceJumpSet w.xL w.xR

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

-- line 160
def endPoint (a : Stage) := if a.life = ⊤ then pole else pt (a.η a.life.toNNReal)

-- line 162
def fromTime (a : Stage) (u : ℝ) :=
  if u < 1 then pt (a.η (u / (1-u)).toNNReal) else a.endPoint

-- line 165
def path (a : Stage) := Curve.ofFun a.fromTime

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

-- line 195
def chordal (q : ℝ) (w : Word) := (stageLaw q w).map Stage.path

-- line 197
def adjLaw (q l r : ℝ) := chordal q (.adjacent l r)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Fields.lean` -/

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

-- line 15
abbrev Window := TopologicalSpace.Opens ℂ
-- line 16
abbrev Fld := LQGMetric.DistOn
-- line 17
abbrev Test := LQGMetric.TestOn
-- line 18
abbrev hWin := InteractingSLE.upperHalfPlaneOpens
-- line 19
abbrev HField := Fld hWin

-- line 21
abbrev PlaneField := Fld ⊤
-- line 22
abbrev PlaneTest := Test ⊤

-- line 24
def win (U : Set ℂ) : Window := ⟨interior U, isOpen_interior⟩
-- line 25
def dWin : Window := win D
-- line 26
def points (U : Window) : Set ℂ := U

variable {U V : Window} {Ω : Type} [mΩ : MeasurableSpace Ω]

-- line 35
def asTest (U : Window) (g : ℂ → ℝ) : Test U :=
  Classical.epsilon fun φ => ∀ z, φ z = g z

-- line 38
def restrictField (V : Window) (h : Fld U) : Fld V :=
  Classical.epsilon fun k => ∀ φ : Test V, k φ = h (asTest U φ)

-- line 41
/-- Distribution of a locally integrable function on U. -/
def regular (U : Window) (g : ℂ → ℝ) : Fld U :=
  Classical.epsilon fun h => ∀ φ : Test U, h φ = ∫ z, g z * φ z

-- line 45
def shift (h : Fld U) (c : ℝ) : Fld U := h + regular U (fun _ => c)

-- line 47
def smooth (f : ℂ → ℝ) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

-- line 49
def Harmonic (U : Set ℂ) (u : ℂ → ℝ) := InnerProductSpace.HarmonicOnNhd u U

-- line 51
def Represents (h : Fld U) (A : Set ℂ) (g : ℂ → ℝ) : Prop :=
  ∀ φ : Test U, tsupport φ ⊆ A → h φ = ∫ z, g z * φ z

-- line 54
def HarmonicDist (h : Fld U) (A : Set ℂ) : Prop :=
  ∃ g, Harmonic A g ∧ Represents h A g

-- line 61
/-- Pull h on U back through f from V to U and add g on V.
The test ψ on U is the area-Jacobian transform of φ. -/
def PullAdd (f : ℂ → ℂ) (g : ℂ → ℝ) (h : Fld U) (k : Fld V) : Prop :=
  ∀ φ : Test V, ∃ ψ : Test U, tsupport ψ ⊆ f '' points V ∧
    (∀ z ∈ points V, ψ (f z) * ‖deriv f z‖^2 = φ z) ∧
    k φ = h ψ + ∫ z, g z * φ z

-- line 68
def pullAdd (V : Window) (f : ℂ → ℂ) (g : ℂ → ℝ) (h : Fld U) : Fld V :=
  Classical.epsilon (PullAdd f g h)

-- line 75
def GFF (P : Measure Ω) (h : Ω → Fld U) (m : ℂ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Measurable h ∧
  LQGMetric.IsZBGFFProcess U (fun φ ω => h ω φ - ∫ z, m z * φ z) P

-- line 79
def gffLaw (U : Window) (m : ℂ → ℝ) : Measure (Fld U) :=
  Classical.epsilon fun P => GFF P id m

-- line 87
abbrev greenCov := QuantumZipper.zeroGFFTestCov
-- line 88
abbrev energy := QuantumZipper.dirichletEnergyOn

-- line 90
def dirPair (U : Set ℂ) (f g : ℂ → ℝ) : ℝ :=
  (energy U (f + g) - energy U f - energy U g) / 2

-- line 93
def d2 (f : ℂ → ℝ) (v z : ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ f w v) z v

-- line 96
def negLap (f : ℂ → ℝ) (z : ℂ) : ℝ := -(d2 f 1 z + d2 f Complex.I z) / (2*π)

-- line 100
def charGaussian (m v : ℝ) := Complex.exp (Complex.I * (m : ℂ) - (v : ℂ)/2)

-- line 102
/-- This includes tests whose support meets the observed set. -/
def GreenGiven (P : Measure Ω) (G : MeasurableSpace Ω) (h M : Ω → Fld U)
    (A : Ω → Set ℂ) : Prop :=
  letI := mΩ
  AEMeasurable M P ∧ (∀ B : Set (Fld U), MeasurableSet B → Known P G (M ⁻¹' B)) ∧
  ∀ φ : Test U, condExp G P (fun ω => cis (h ω φ)) =ᵐ[P]
    fun ω => charGaussian (M ω φ) (greenCov (A ω) φ φ)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Couplings.lean` -/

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

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

-- line 71
def against (f g : ℂ → ℝ) : ℝ := ∫ z, f z * g z

-- line 73
/-- Predictable moving averages, initially 0. Mesh 1/(n+1), horizon n+1.
At a stop τ take each Brownian increment up to τ. -/
def predictableSum (p : Ω → ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ :=
  let δ := ((n : ℝ)+1)⁻¹
  let Δ := fun i : ℕ => (i : ℝ) * δ
  let b := fun i => B (min (τ ω) (↑(Δ i).toNNReal : ℝ≥0∞)).toNNReal ω
  ∑ i ∈ Finset.range ((n+1)^2),
    ((∫ t in (Δ (i-1))..(Δ i), p ω t.toNNReal) / δ) * (b (i+1) - b i)

-- line 83
/-- The sign in (2) is negative. Bracket tested by polarization. -/
def FieldMartAt {U : Window} (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0∞)
    (p : Ω → ℝ≥0 → ℂ → ℝ) (m : ℂ → ℝ) (A : Ω → Set ℂ) (M : Ω → Fld U) : Prop :=
  (∀ φ : Test U, TendstoInMeasure P
    (predictableSum (fun ω t => against (p ω t) φ) B τ) atTop
    (fun ω => against m φ - M ω φ)) ∧
  ∀ φ ψ : Test U, ∀ᵐ ω ∂P,
    (∫ t in (0 : ℝ)..(τ ω).toReal, against (p ω t.toNNReal) φ * against (p ω t.toNNReal) ψ) =
      greenCov (points U) φ ψ - greenCov (A ω) φ ψ

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Radial.lean` -/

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

-- line 15
abbrev Angle := ℝ≥0 → ℝ

-- line 17
structure CircleWord where
-- line 18
  w : ℝ
-- line 19
  data : List (ℝ × ℝ × ℤ)
deriving Inhabited

namespace CircleWord

-- line 24
instance instMeasurableSpace : MeasurableSpace CircleWord := observed fun a : CircleWord => (a.w,a.data)

-- line 26
abbrev Idx (a : CircleWord) := Fin a.data.length
-- line 27
def v (a : CircleWord) (i : a.Idx) := (a.data.get i).1
-- line 28
def ρ (a : CircleWord) (i : a.Idx) := (a.data.get i).2.1
-- line 29
def turns (a : CircleWord) (i : a.Idx) := (a.data.get i).2.2
-- line 30
def offset (a : CircleWord) (i : a.Idx) := 2*π*(a.turns i : ℝ)
-- line 31
def gap (a : CircleWord) (i : a.Idx) := a.v i + a.offset i - a.w
-- line 32
def total (a : CircleWord) := ∑ i, a.ρ i

-- line 34
def ordered (a : CircleWord) :=
  Monotone a.gap ∧ ∀ i, a.gap i ∈ Icc 0 (2*π)

-- line 37
def atGap (a : CircleWord) (x : ℝ) :=
  ∑ i : a.Idx, if a.gap i = x then a.ρ i else 0

-- line 40
def killed (a : CircleWord) := a.atGap 0 ≤ -2 ∨ a.atGap (2*π) ≤ -2

-- line 44
/-- On inverting the exterior coordinates, the raw force v is at or
below the driver w. Its position in the cut order is v+2π. -/
def reciprocal (w v ρ : ℝ) : CircleWord := ⟨w,[(v,ρ,1)]⟩

end CircleWord

-- line 50
def radQ (z : ℂ) := (1+z)/(1-z)

-- line 52
def DiskSol (W : Angle) (t : ℝ≥0) (z : ℂ) (y : ℝ → ℂ) :=
  y 0 = z ∧ MapsTo y (Icc 0 (t : ℝ)) D ∧
    ∀ u ∈ Icc (0 : ℝ) t, HasDerivWithinAt y
      (y u * radQ (y u * cis (-W u.toNNReal))) (Icc 0 (t : ℝ)) u

-- line 57
def radialDomain (W : Angle) (t : ℝ≥0) := {z | ∃ y, DiskSol W t z y}

-- line 59
def radialMap (W : Angle) (t : ℝ≥0) (z : ℂ) :=
  (Classical.epsilon (DiskSol W t z)) t

-- line 62
/-- Values on the circle are limits from the disk, indexed by access. -/
def radialInv (W : Angle) (t : ℝ≥0) (v : ℂ) :=
  let f := fun y => Classical.epsilon fun z => z ∈ radialDomain W t ∧ radialMap W t z = y
  if v ∈ D then f v else limUnder (𝓝[D] v) f

-- line 67
def radialTip (W : Angle) (t : ℝ≥0) := radialInv W t (cis (W t))

-- line 69
def diskGenerated (W : Angle) (t : ℝ≥0) :=
  let f := radialInv W t
  let g := radialMap W t
  let U := radialDomain W t
  ContinuousOn f (closure D) ∧ DifferentiableOn ℂ f D ∧ BijOn f D U ∧ InvOn g f D U ∧
  deriv g 0 = (Real.exp t : ℂ) ∧
  U = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0

-- line 77
def noCollisionTime (X : Angle) (t : ℝ≥0) :=
  (∀ᵐ u ∂volume.restrict (Icc 0 (t : ℝ)), X u.toNNReal ∈ Ioo 0 (2*π)) ∧
  IntervalIntegrable (fun u : ℝ => (X u.toNNReal)⁻¹) volume 0 t ∧
  IntervalIntegrable (fun u : ℝ => (2*π - X u.toNNReal)⁻¹) volume 0 t

-- line 82
def cotInt (X : Angle) (t : ℝ≥0) := ∫ u in (0 : ℝ)..t, Real.cot (X u.toNNReal/2)

-- line 84
structure Radial where
-- line 85
  W : Angle
-- line 86
  V : ℕ → Angle
-- line 87
  life : ℝ≥0∞
deriving Inhabited

namespace Radial

-- line 92
instance instMeasurableSpace : MeasurableSpace Radial := observed fun r : Radial =>
  (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))

-- line 95
def tip (r : Radial) := radialTip r.W
-- line 96
def trace (r : Radial) (t : ℝ≥0) := r.tip '' Icc 0 t
-- line 97
def dom (r : Radial) := radialDomain r.W
-- line 98
def g (r : Radial) := radialMap r.W
-- line 99
def inv (r : Radial) := radialInv r.W

-- line 105
def rest (r : Radial) (s : ℝ≥0) : Radial :=
  ⟨fun t => r.W (s+t),fun i t => r.V i (s+t),r.life - s⟩

-- line 108
def atCut (r : Radial) (a : CircleWord) (t : ℝ≥0) : CircleWord :=
  ⟨r.W t, List.ofFn fun i : a.Idx => (r.V i.val t,a.ρ i,a.turns i)⟩

-- line 111
def gap (r : Radial) (a : CircleWord) (i : a.Idx) : Angle :=
  fun t => r.V i.val t + a.offset i - r.W t

-- line 114
def frozen (r : Radial) (a : CircleWord) :=
  Continuous r.W ∧ (∀ i, Continuous (r.V i)) ∧
  (∀ i, a.data.length ≤ i → r.V i = fun _ => 0) ∧
  ∀ t : ℝ≥0, r.life ≤ (t : ℝ≥0∞) →
    r.W t = r.W r.life.toNNReal ∧ ∀ i, r.V i t = r.V i r.life.toNNReal

-- line 120
/-- Angular velocity qμ. With X = V-W this convention uses minus
the Brownian motion of the gap equation. -/
def solves (r : Radial) (q μ : ℝ) (a : CircleWord) (B : Angle) :=
  r.frozen a ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life →
    (r.atCut a t).ordered ∧ ((r.atCut a t).killed ↔ (t : ℝ≥0∞) = r.life) ∧
    (∀ i, noCollisionTime (r.gap a i) t ∧
      r.V i.val t = a.v i + cotInt (r.gap a i) t) ∧
    r.W t = a.w + Real.sqrt q * B t + q*μ*t -
      (∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) t)/2)

-- line 131
def past (r : Radial) (t : ℝ≥0) :=
  (fun s => r.W (min t s), fun i s => r.V i (min t s),
   if r.life ≤ (t : ℝ≥0∞) then r.life else ⊤)

end Radial

-- line 142
def RadialSDE {Ω : Type} [mΩ : MeasurableSpace Ω] (q μ : ℝ) (a : CircleWord)
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ) :=
  IsProbabilityMeasure P ∧ Measurable X ∧ InteractingSLE.IsFilteredBrownianReal F B P ∧
  Adapted F (fun t ω => (X ω).past t) ∧
  ∀ᵐ ω ∂P, (X ω).solves q μ a (fun t => B t ω)

-- line 148
def RadialLaw (q μ : ℝ) (a : CircleWord) (ν : Measure Radial) :=
  ∃ (e : Experiment) (F : Filtration ℝ≥0 e.sigma) (X : e.space → Radial) (B : ℝ≥0 → e.space → ℝ),
    RadialSDE q μ a e.law F X B ∧ HasLawOn e.law X ν

-- line 152
def radial (q μ : ℝ) (a : CircleWord) := Classical.epsilon (RadialLaw q μ a)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/RadialMarkov.lean` -/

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
-- line 10
/-- A finite stopping time for the completed natural filtration. H is
the type of the entire retained history at a deterministic time. -/
def RecordStop {Ω H ι : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace ι] [LE ι] (P : Measure Ω) (past : Ω → ι → H) (τ : Ω → ι) :=
  AEMeasurable τ P ∧ ∀ t, Known P (observed (fun ω => past ω t)) {ω | τ ω ≤ t}

-- line 23
def Radial.record (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  (t,r.past t,r.atCut a t)

-- line 40
/-- Law-free equation driven by a fixed Brownian sample in the
force-minus-driver sign. Includes both non-sticky endpoint conditions. -/
def GapEq (q ρ μ : ℝ) (B X : Angle) :=
  Continuous X ∧ X 0 ∈ Icc 0 (2*π) ∧
  ∀ t, X t ∈ Icc 0 (2*π) ∧ noCollisionTime X t ∧
    X t = X 0 + Real.sqrt q * B t - q*μ*t + (ρ+2)/2 * cotInt X t

-- line 47
def gapDensity (q ρ μ x : ℝ) :=
  Real.exp (-2*μ*x) * Real.sin (x/2) ^ (2*(ρ+2)/q)

-- line 50
def gapLaw (q ρ μ : ℝ) :=
  normalize (weight (volume.restrict (Ioo 0 (2*π))) (gapDensity q ρ μ))

end IGBlueprint

end

end

/-! ### From `IGBlueprint/PlaneGrowth.lean` -/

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

-- line 15
def fullTurn := 2 * π

-- line 17
def unboundedComp (K : Set ℂ) : Region :=
  connectedComponentIn (pt '' K)ᶜ pole

-- line 20
def reciprocalDisk (K : Set ℂ) (t : ℝ) (f : SphereMap) :=
  Extended f disc (unboundedComp K) ∧ f (pt 0) = pole ∧
    deriv (localCoord (invert ∘ f)) 0 = (Real.exp (-t) : ℂ)

-- line 24
def exteriorInverse (K : Set ℂ) (t : ℝ) :=
  Classical.epsilon fun f => reciprocalDisk K t f ∧ ∀ z ∉ closure disc, f z = pole

-- line 27
def fracTurn (w : ℝ) := (cis w).arg

-- line 29
structure PlaneRay where
-- line 30
  U : ℝ → ℝ
-- line 31
  X : ℝ → ℝ
-- line 32
  η : ℝ → ℂ
deriving Inhabited

namespace PlaneRay

-- line 37
instance instMeasurableSpace : MeasurableSpace PlaneRay := observed fun a : PlaneRay =>
  (a.U,a.X,a.η,decide (Continuous a.U ∧ Continuous a.η),decide (Continuous a.X))

-- line 40
def V (a : PlaneRay) (t : ℝ) := a.U t + a.X t
-- line 41
def trace (a : PlaneRay) (t : ℝ) := insert 0 (a.η '' Iic t)
-- line 42
def domain (a : PlaneRay) (t : ℝ) := unboundedComp (a.trace t)
-- line 43
def inv (a : PlaneRay) (t : ℝ) := exteriorInverse (a.trace t) t
-- line 44
def j (a : PlaneRay) (t : ℝ) := InverseOn (a.inv t) disc

-- line 46
def past (a : PlaneRay) (t : ℝ) :=
  fun s => let u := min s t
           (cis (a.U u),a.X u,a.η u)

-- line 54
def absolute (a : PlaneRay) (t : ℝ) : PlaneRay :=
  ⟨a.U ∘ min t,a.X ∘ min t,a.η ∘ min t⟩

-- line 57
def w (a : PlaneRay) (t : ℝ) := -fracTurn (a.U t)
-- line 58
def v (a : PlaneRay) (t : ℝ) := a.w t - a.X t

-- line 60
def initial (a : PlaneRay) (ρ t : ℝ) := CircleWord.reciprocal (a.w t) (a.v t) ρ

-- line 62
/-- Continue into the reciprocal chart with both exterior angles
negated and a common shift to normalize the starting driver. -/
def inward (a : PlaneRay) (s : ℝ) : Radial :=
  let u := fun t : ℝ≥0 => a.w s - (a.U (s+t) - a.U s)
  ⟨u,fun i t => if i = 0 then u t - a.X (s+t) else 0,⊤⟩

-- line 68
def atTip (a : PlaneRay) (s : ℝ) :=
  reciprocalDisk (a.trace s) s (a.inv s) ∧
    a.inv s (cpt (a.w s)) = pt (a.η s)

-- line 72
def step (a : PlaneRay) (s : ℝ) (t : ℝ≥0) :=
  let r := a.inward s
  diskGenerated r.W t ∧ a.inv s (pt (r.tip t)) = pt (a.η (s+t)) ∧
  ∀ z ∈ closure D, a.inv (s+t) (pt z) = a.inv s (pt (r.inv t z))

-- line 77
/-- No equation is imposed here on the separator X. -/
def geometricTo (a : PlaneRay) (T : ℝ) :=
  Tendsto a.η atBot (𝓝 0) ∧ ContinuousOn a.U (Iic T) ∧ ContinuousOn a.η (Iic T) ∧
  ∀ s ≤ T, a.X s ∈ Icc 0 fullTurn ∧ a.atTip s ∧
    ContinuousOn (a.inward s).tip {t : ℝ≥0 | s+t ≤ T} ∧
    ∀ t : ℝ≥0, s+t ≤ T → a.step s t

-- line 84
def generated (a : PlaneRay) := ∀ T, a.geometricTo T

-- line 90
def prefixTo (a : PlaneRay) (s : ℝ) :=
  Curve.ofFun fun t => if t ≤ 0 then pt 0 else pt (a.η (s + Real.log t))

-- line 96
def phase (a : PlaneRay) (ρ t : ℝ) := cis (a.U t + ρ * a.X t/(ρ+2))

-- line 98
def viewedAt (a : PlaneRay) (t : ℝ) : PlaneRay :=
  ⟨fun s => fracTurn (a.U t) + (a.U (s+t) - a.U t),
   fun s => a.X (s+t), fun s => (Real.exp (-t) : ℂ)*a.η (s+t)⟩

-- line 102
def record (a : PlaneRay) (ρ t : ℝ) := (t,a.past t,a.initial ρ t)

end PlaneRay

-- line 106
def uniformPhase := (normalize (volume.restrict (Ico (0 : ℝ) fullTurn))).map cis

-- line 108
def PlaneRestart (q ρ μ : ℝ) (P : Measure PlaneRay) (τ : PlaneRay → ℝ) :=
  Given P (fun a => a.record ρ (τ a)) (fun a => a.inward (τ a)) (fun z => radial q (-μ) z.2.2)

-- line 111
/-- The stationary entrance law. Initial phases are uniform independently
of the current gap. The innovation after any deterministic cut is the
radial Brownian innovation with sign of angular drift reversed. -/
def PlaneLaw (q ρ μ : ℝ) (P : Measure PlaneRay) :=
  IsProbabilityMeasure P ∧ (∀ᵐ a ∂P, a.generated ∧ Continuous a.X ∧ a.U 0 = fracTurn (a.U 0)) ∧
  ∀ t : ℝ, P.map (fun a => a.viewedAt t) = P ∧
    HasLawOn P (fun a => (a.phase ρ t,a.X t)) (uniformPhase.prod (gapLaw q ρ μ)) ∧
    PlaneRestart q ρ μ P (fun _ => t)

-- line 120
def wpLaw (q ρ μ : ℝ) := Classical.epsilon (PlaneLaw q ρ μ)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/DiskMean.lean` -/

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

-- line 14
abbrev DiskField := Fld dWin
-- line 15
abbrev DiskTest := Test dWin
-- line 16
abbrev DiskPair := Radial × DiskField

-- line 18
/-- The completed observation inside the ambient sigma field. Allows
evaluation of paths at stops which have only a completed version. -/
@[instance_reducible] def readSigma {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) (F : Ω → H) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet A ∧ Known P (observed F) A}

-- line 24
def insertion (a b : ℝ) (z : ℂ) := a * z.arg + b * Real.log ‖z‖

-- line 26
def addSing {U : Window} (a b : ℝ) (c : ℂ) (h : Fld U) :=
  h + regular U (fun z => insertion a b (z-c))

-- line 29
/-- Analytic branch specified at a base point. -/
def logAt (A : Set ℂ) (f : ℂ → ℂ) (z : ℂ) (v : ℂ) : ℂ → ℂ :=
  Classical.epsilon fun g => DifferentiableOn ℂ g A ∧ g z = v ∧
    ∀ x ∈ A, Complex.exp (g x) = f x

-- line 34
def logRatio (A : Set ℂ) (f : ℂ → ℂ) (t : ℝ) :=
  logAt A (fun z => if z = 0 then deriv f 0 else f z / z) 0 (t : ℂ)

-- line 37
def logDeriv (A : Set ℂ) (f : ℂ → ℂ) (t : ℝ) := logAt A (deriv f) 0 (t : ℂ)

namespace CircleWord

-- line 41
def strength (a : CircleWord) (q : ℝ) := chi q + (2+a.total)/(2*Real.sqrt q)

-- line 43
def harmonic (a : CircleWord) (q C : ℝ) (z : ℂ) :=
  C - (a.w + (∑ i, a.ρ i * a.v i)/2)/Real.sqrt q -
    2/Real.sqrt q * (1-z*cis (-a.w)).arg -
    ∑ i, a.ρ i/Real.sqrt q * (1-z*cis (-a.v i)).arg

-- line 60
def absolute (a : CircleWord) (q b : ℝ) := addSing (U := dWin) (a.strength q) b 0

end CircleWord

namespace Radial

-- line 66
def residual (r : Radial) (t : ℝ≥0) := D \ r.trace t

-- line 68
def poisson (r : Radial) (t : ℝ≥0) (z : ℂ) :=
  if z ∈ r.dom t then (radQ (r.g t z * cis (-r.W t))).re else 0

-- line 71
def innovation (r : Radial) (a : CircleWord) (q b : ℝ) (t : ℝ≥0) :=
  (r.W t - a.w + (∑ i, a.ρ i * cotInt (r.gap a i) t)/2) / Real.sqrt q - b*t

-- line 74
def survivorMean (r : Radial) (a : CircleWord) (q b C : ℝ) (t : ℝ≥0) (z : ℂ) :=
  let l := logRatio (r.dom t) (r.g t) t z
  let d := logDeriv (r.dom t) (r.g t) t z
  (r.atCut a t).harmonic q C (r.g t z) + a.strength q * l.im - chi q * d.im + b*l.re

-- line 79
/-- Pull the regular field back into the new disk, keeping the same
insertion on the disk sheet and both derivative logarithms real at zero. -/
def rechart (r : Radial) (α σ b : ℝ) (t : ℝ≥0) (h : DiskField) :=
  pullAdd dWin (r.inv t)
    (fun z => let l := logRatio D (r.inv t) (-(t : ℝ)) z
              let d := logDeriv D (r.inv t) (-(t : ℝ)) z
              α*l.im - σ*d.im + b*l.re) h

-- line 87
def sealedMeans (r : Radial) (a : CircleWord) (q b C : ℝ) (M : ℝ≥0 → DiskField) :=
  ∀ t : ℝ≥0, (t : ℝ≥0∞) < r.life →
    Represents (M t) (r.dom t) (r.survivorMean a q b C t) ∧
    HarmonicDist (M t) (r.residual t) ∧
    ∀ s < t, ∀ φ : DiskTest, tsupport φ ⊆ r.residual s \ r.dom s → M s φ = M t φ

end Radial

end IGBlueprint

end

end

/-! ### From `IGBlueprint/QuotientField.lean` -/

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

variable {U V : Window} {r : ℝ}

-- line 15
def fieldCongr (r : ℝ) (h k : Fld U) := ∃ j : ℤ, k = shift h (j*r)
-- line 16
def ModField (U : Window) (r : ℝ) := Quot (fieldCongr (U := U) r)
-- line 17
def reduceField (r : ℝ) : Fld U → ModField U r := Quot.mk (fieldCongr r)

-- line 19
abbrev WPField (r : ℝ) := ModField ⊤ r

-- line 22
def mass (φ : Test U) := ∫ z, φ z
-- line 23
def unitTest (U : Window) : Test U := Classical.epsilon fun φ => mass φ = 1
-- line 24
def resonant (r : ℝ) (φ : Test U) := ∃ n : ℤ, r * mass φ = 2*π*n

namespace ModField
-- line 27
instance instMeasurableSpace : MeasurableSpace (ModField U r) :=
  MeasurableSpace.map (reduceField r) inferInstance

-- line 31
def rep (h : ModField U r) : Fld U :=
  Classical.epsilon fun g => reduceField r g = h ∧
    (r ≠ 0 → g (unitTest U) ∈ Ico 0 |r|)

-- line 35
def character (h : ModField U r) (φ : Test U) := cis (h.rep φ)

-- line 41
def inChart (h : ModField U r) (V : Window) (f : ℂ → ℂ) (g : ℂ → ℝ) :=
  reduceField r (pullAdd V f g h.rep)

end ModField

-- line 46
def planeCov (φ ψ : PlaneTest) :=
  ∫ z, ∫ w, -Real.log ‖z-w‖ * φ z * ψ w

-- line 49
/-- Whole-plane free field with uniform constant modulo r. Nonzero
allowed masses vanish by phase integration. Real linear combinations
of tests are allowed whenever their combined mass is resonant. -/
def IsWPField (P : Measure (WPField r)) :=
  IsProbabilityMeasure P ∧ ∀ φ : PlaneTest, resonant r φ →
    (∫ h, h.character φ ∂P) = if mass φ = 0 then charGaussian 0 (planeCov φ φ) else 0

-- line 56
def wpField (r : ℝ) : Measure (WPField r) := Classical.epsilon IsWPField

-- line 58
/-- M is any one lift of the conditional mean chosen from the observed
history. Only its reduction enters the conditional law. -/
def ModGreenGiven {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (G : MeasurableSpace Ω) (h : Ω → ModField U r)
    (M : Ω → Fld U) (A : Ω → Set ℂ) :=
  letI := mΩ
  AEMeasurable M P ∧ (∀ B, MeasurableSet B → Known P G (M ⁻¹' B)) ∧
    ∀ φ : Test U, resonant r φ →
      condExp G P (fun ω => (h ω).character φ) =ᵐ[P]
        fun ω => charGaussian (M ω φ) (greenCov (A ω) φ φ)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Seeds.lean` -/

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

-- line 14
structure Seed where
-- line 15
  q : ℝ
-- line 16
  ρ : ℝ
-- line 17
  b : ℝ
deriving Inhabited

namespace Seed

-- line 22
def good (p : Seed) := 0 < p.q ∧ -2 < p.ρ
-- line 23
def σ (p : Seed) := chi p.q
-- line 24
def r (p : Seed) := (p.ρ+2)*lam p.q
-- line 25
def A (p : Seed) := p.r / fullTurn - p.σ
-- line 26
def a (p : Seed) := 2*p.σ + p.A
-- line 27
def C (p : Seed) := π*p.σ/2 - p.ρ*π/(2*Real.sqrt p.q)
-- line 28
def μ (p : Seed) := -p.b/Real.sqrt p.q

-- line 31
def rayLaw (p : Seed) := wpLaw p.q p.ρ p.μ

-- line 33
def flow (k α β : ℝ) : Seed := ⟨k,2-k+fullTurn*α/lam k,β⟩

end Seed

-- line 38
def punctured := win (D \ {0})
-- line 39
abbrev PlanePair (p : Seed) := PlaneRay × WPField p.r

namespace PlaneRay

-- line 43
def exterior (e : PlaneRay) (s : ℝ) := pt ⁻¹' e.domain s
-- line 44
def outside (e : PlaneRay) (s : ℝ) := (e.trace s)ᶜ
-- line 45
def lifted (e : PlaneRay) (ρ s : ℝ) :=
  CircleWord.reciprocal (-e.U s) (-e.V s) ρ

-- line 48
def normalized (e : PlaneRay) := e.U 0 = fracTurn (e.U 0)

-- line 51
/-- Normalized logarithm on an exterior domain. -/
def extLog (e : PlaneRay) (s : ℝ) (f : ℂ → ℂ) :=
  Classical.epsilon fun g => DifferentiableOn ℂ g (e.exterior s) ∧
    Tendsto g (cocompact ℂ) (𝓝 0) ∧ ∀ z ∈ e.exterior s, Complex.exp (g z) = f z

-- line 56
def jCoord (e : PlaneRay) (s : ℝ) := localCoord (e.j s)

-- line 58
/-- The correction between the two *regular* fields. -/
def chartTerm (e : PlaneRay) (p : Seed) (s : ℝ) (z : ℂ) :=
  let Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s)
  let L := e.extLog s (fun x => -x^2 * deriv (e.jCoord s) x / Real.exp s)
  p.a*(Q z).im - p.σ*(L z).im + p.b*(Q z).re + p.b*s - π*p.σ

-- line 64
/-- Lift by the continuous exterior driver U, so that a positive
turn of U adds exactly r. -/
def extMean (e : PlaneRay) (p : Seed) (s : ℝ) (z : ℂ) :=
  (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + e.chartTerm p s z

-- line 69
def loss (e : PlaneRay) (z : ℂ) := sSup {s | z ∈ e.exterior s}

-- line 71
def mean (e : PlaneRay) (p : Seed) (s : ℝ) (z : ℂ) :=
  if z ∈ e.exterior s then e.extMean p s z
  else limUnder (𝓝[<] (e.loss z)) (fun t => e.extMean p t z)

-- line 75
def hasBanks (e : PlaneRay) (p : Seed) (s : ℝ) :=
  Harmonic (e.outside s) (e.mean p s) ∧ ∀ z ∈ e.outside s \ e.exterior s,
    Tendsto (fun t => e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 (e.mean p s z))

-- line 79
/-- Infinity has no test in the physical plane. Compare the restart
by restriction to the punctured disk. -/
def rechart (e : PlaneRay) (p : Seed) (s : ℝ) (h : WPField p.r) :=
  let f := localCoord (e.inv s)
  h.inChart punctured f (fun z => -e.chartTerm p s (f z))

end PlaneRay

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Marks.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField PolynormableSpace.continuousSMul

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace PlaneRay

-- line 16
def cut (e : PlaneRay) (s : ℝ) := fullTurn - e.X s

-- line 18
/-- Angles x and y measured in (0,2π) relative to the disk driver at
the two ends. g is the absolute angle in the lifted disk. -/
def oldPoint (e : PlaneRay) (s t x y : ℝ) :=
  ∃ g : ℝ → ℝ, g s + e.U s = x ∧ g t + e.U t = y ∧
    ∀ u ∈ Icc s t, g u + e.U u ∈ Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u + e.U u)/2)) (Icc s t) u

-- line 25
/-- No bank label changes on an exposed open interval. The derivative
angle there equals the transported angle minus the original angle. -/
def coherentTo (e : PlaneRay) (T : ℝ) :=
  ∀ s t, s < t → t ≤ T → ∀ x y, e.oldPoint s t x y →
    (x < e.cut s → y < e.cut t) ∧ (e.cut s < x → e.cut t < y)

-- line 31
/-- The separator follows its image or, upon loss, the extreme at
the indicated end of the still exposed interval. Only windows with
an old interval are used. -/
def passiveTo (e : PlaneRay) (T : ℝ) :=
  e.coherentTo T ∧ ∀ s t, s < t → t ≤ T →
    let S := {y | ∃ x, e.oldPoint s t x y}
    S.Nonempty → e.cut t ∈ closure S ∧
      (∀ y, e.oldPoint s t (e.cut s) y → e.cut t = y)

-- line 40
def admissibleTo (e : PlaneRay) (T : ℝ) :=
  e.geometricTo T ∧ e.coherentTo T

-- line 43
def canonicalTo (e : PlaneRay) (T : ℝ) :=
  e.geometricTo T ∧ e.passiveTo T

-- line 46
def admissible (e : PlaneRay) := e.normalized ∧ ∀ T, e.admissibleTo T
-- line 47
def canonical (e : PlaneRay) := e.normalized ∧ ∀ T, e.canonicalTo T

end PlaneRay

-- line 51
/-- Use a constant dummy gap if the zero-weight mark was never recorded. -/
def PlanePrescription (p : Seed) (J : Measure (PlanePair p)) :=
  IsProbabilityMeasure J ∧ IsWPField (J.map Prod.snd) ∧
  (∀ᵐ x ∂J, x.1.admissible) ∧
  ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
    let H := fun x : PlanePair p => x.1.record p.ρ (τ x.1)
    ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, x.1.hasBanks p (τ x.1) ∧
        ∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1))
          (fun z => x.1.mean p (τ x.1) z + n*p.r)) ∧
      ModGreenGiven J (readSigma J H) Prod.snd M (fun x => x.1.outside (τ x.1))

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S21Radial.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
-- line 11
/-- The joint kernel indexed by an ordered lifted state. Each fiber
uses one version of the ambient mean for all the indicated stops. -/
def DiskKernels (q b C : ℝ) (L : CircleWord → Measure DiskPair) :=
  ProbKernelOn {a | a.ordered} L ∧
  ∀ a : CircleWord, a.ordered →
    let P := L a
    let μ := b/Real.sqrt q
    Coupling P (radial q μ a) (gffLaw dWin (a.harmonic q C)) ∧
    GFF P (fun x => a.absolute q b x.2) (a.harmonic q C + insertion (a.strength q) b) ∧
    ∃ M : Radial → ℝ≥0 → DiskField,
      (∀ᵐ r ∂radial q μ a, r.sealedMeans a q b C (M r)) ∧
      ∀ τ : Radial → ℝ≥0, RecordStop (radial q μ a) Radial.past τ →
        let ν := P.restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life}
        let H := fun x : DiskPair => x.1.record a (τ x.1)
        let A := fun x : DiskPair => x.1.residual (τ x.1)
        let m := fun x : DiskPair => M x.1 (τ x.1)
        GreenGiven ν (readSigma ν H) Prod.snd m A ∧
        FieldMartAt ν (fun t x => x.1.innovation a q b t)
          (fun x => τ x.1) (fun x => x.1.poisson) (a.harmonic q C) A m ∧
        Given ν H (fun x => (x.1.rest (τ x.1),
          x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2)) (fun z => L z.2.2)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Windows.lean` -/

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

-- line 100
def Greenian (U : Window) : Prop :=
  (points U).Nonempty ∧ LQGMetric.ZBAdmissible U

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S21Entrance.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
-- line 15
def diskReduction (r : ℝ) (x : DiskPair) :=
  (x.1,reduceField r (restrictField punctured x.2))

-- line 18
def ExteriorRestart (p : Seed) (J : Measure (PlanePair p)) :=
  ∃ L, DiskKernels p.q p.b p.C L ∧
    ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
      Given J (fun x => x.1.record p.ρ (τ x.1))
        (fun x => (x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2))
        (fun z => (L z.2.2).map (diskReduction p.r))

-- line 25
def IsEntrance (p : Seed) (J : Measure (PlanePair p)) :=
  Coupling J p.rayLaw (wpField p.r) ∧ PlanePrescription p J ∧
  (∀ᵐ x ∂J, x.1.canonical) ∧ ExteriorRestart p J

-- line 29
def entrance (p : Seed) := Classical.epsilon (IsEntrance p)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/DiskWindow.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 13
def CircleWord.legal (a : CircleWord) :=
  a.ordered ∧ ∀ x ∈ Icc (0 : ℝ) fullTurn,
    -2 < (∑ i : a.Idx, if a.gap i ≤ x then a.ρ i else 0) ∧
    -2 < (∑ i : a.Idx, if x ≤ a.gap i then a.ρ i else 0)

-- line 30
def halfDisk (r : ℝ) := H ∩ Metric.ball (0 : ℂ) r
-- line 31
def hCap (r : ℝ) := win (halfDisk r)

-- line 34
/-- Opening and chart data. a is the lifted disk word, z the image
of the target in H, and x the chosen anchoring point. -/
-- line 36
structure Opening where
-- line 37
  a : CircleWord
-- line 38
  z : ℂ
-- line 39
  R : ℝ
-- line 40
  x : ℝ
deriving Inhabited

namespace Opening

-- line 45
def poleImage (o : Opening) := cis o.a.w * star o.z / o.z

-- line 47
def f (o : Opening) (w : ℂ) := o.poleImage * (w-o.z) / (w-star o.z)
-- line 48
def inv (o : Opening) (v : ℂ) := (v*star o.z - o.poleImage*o.z) / (v-o.poleImage)

-- line 50
def pivot (o : Opening) :=
  Classical.epsilon fun y => y ∈ Ioo 0 fullTurn ∧ cis (o.a.w+y) = o.poleImage

-- line 53
def location (o : Opening) (i : o.a.Idx) := (o.inv (cis (o.a.v i))).re

-- line 55
def word (o : Opening) : Word :=
  let l := List.ofFn (fun i : o.a.Idx => i)
  let mark := fun i => (o.location i,o.a.ρ i)
  ⟨(l.reverse.filter fun i => o.pivot < o.a.gap i).map mark,
   (l.filter fun i => o.a.gap i < o.pivot).map mark⟩

-- line 61
def valid (o : Opening) :=
  o.a.legal ∧ 0 < o.R ∧ 8*o.R < o.z.im ∧
  (∀ i, cis (o.a.v i) ≠ o.poleImage) ∧
  |o.x| ∈ Ioo (3*o.R/2) (2*o.R) ∧ o.x ∉ o.word.marks

-- line 66
def unforced (o : Opening) :=
  ∀ i, (o.a.gap i < o.pivot → o.x < 0) ∧ (o.pivot < o.a.gap i → 0 < o.x)

-- line 69
/-- The two argument lifts are based at the tip. -/
def lift (o : Opening) :=
  logAt (Metric.ball (0 : ℂ) (3*o.R)) o.f 0 (o.a.w * Complex.I)

-- line 73
def dlift (o : Opening) :=
  logAt (Metric.ball (0 : ℂ) (3*o.R)) (deriv o.f) 0
    (Real.log ‖deriv o.f 0‖ + (o.a.w + π/2)*Complex.I)

-- line 77
def correction (o : Opening) (q b : ℝ) (w : ℂ) :=
  o.a.strength q * (o.lift w).im + b * (o.lift w).re - chi q * (o.dlift w).im

end Opening

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S24WindowData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
-- line 10
/-- Shrinking transverse averages. The n-th test only needs to be
supported in the cap for all sufficiently large n. -/
def smoothReal (f : ℝ → ℝ) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

-- line 14
def bumpIn (A : Set ℝ) :=
  Classical.epsilon fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧
    tsupport f ⊆ A ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1

-- line 18
def bankTest (U : Window) (ψ : ℝ → ℝ) (n : ℕ) :=
  let d := (2 : ℝ)^n
  asTest U (fun z => ψ z.re * d * bumpIn (Ioo (1/2) 1) (d*z.im))

namespace Opening

-- line 24
def interval (o : Opening) :=
  let δ := Classical.epsilon fun d : ℝ => 0 < d ∧
    ∀ y ∈ Icc (o.x-d) (o.x+d), |y| ∈ Ioo (3*o.R/2) (2*o.R) ∧ y ∉ o.word.marks
  Ioo (o.x-δ) (o.x+δ)

-- line 29
def reads (o : Opening) (q : ℝ) (h : Fld (hCap (2*o.R))) :=
  Tendsto (fun n => h (bankTest _ (bumpIn o.interval) n)) atTop (𝓝 (o.word.heights q o.x))

end Opening

end IGBlueprint

end

end

/-! ### From `IGBlueprint/CompactExits.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 14
def insideCompactly (V U : Window) :=
  IsCompact (closure (points V)) ∧ closure (points V) ⊆ points U

-- line 20
def exitWindow (V U : Window) :=
  0 ∈ points V ∧ IsConnected (points V) ∧ insideCompactly V U

-- line 23
def plateau (K : Set ℂ) (U : Window) (φ : ℂ → ℝ) (c : ℝ) :=
  smooth φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ points U ∧
  ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ EqOn φ (fun _ => c) V

-- line 27
abbrev ExitPair (U : Window) := PlaneRay × Fld U

namespace PlaneRay

-- line 31
def exitTime (e : PlaneRay) (V : Window) := sInf {s | e.η s ∉ points V}
-- line 32
def exitRay (e : PlaneRay) (V : Window) := e.absolute (e.exitTime V)
-- line 33
def exitPath (e : PlaneRay) (V : Window) := e.prefixTo (e.exitTime V)

-- line 35
def stoppedAt (e : PlaneRay) (V : Window) :=
  let t := e.exitTime V
  e.η t ∉ points V ∧ (∀ s < t, e.η s ∈ points V) ∧ e.exitRay V = e

-- line 46
/-- Ground only the smooth source away from the trace. negLap
uses the opposite sign to the source in the cutoff formula. -/
def sourceTerm (e : PlaneRay) (p : Seed) (s : ℝ) (m ψ : ℂ → ℝ) : ℂ → ℝ :=
  (e.outside s).indicator (fun z => -negLap (ψ * (e.mean p s - m)) z)

-- line 51
/-- Off the trace this formula tests the prescribed mean. It makes
no assumption on the missing distribution on a drawn interior. -/
def grounded (e : PlaneRay) (p : Seed) {U : Window} (m : ℂ → ℝ) (s : ℝ) (M : Fld U) :=
  let A := points U \ e.trace s
  e.hasBanks p s ∧ ∀ ψ, plateau (e.trace s) U ψ 1 →
    ∀ φ : Test U, tsupport φ ⊆ A →
      M φ = against (m + ψ*(e.mean p s - m)) φ + greenCov A (e.sourceTerm p s m ψ) φ

end PlaneRay

variable {U : Window}

-- line 65
def exitStop (V : Window) (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) :=
  RecordStop (J.map Prod.fst) PlaneRay.absolute τ ∧ ∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V

-- line 68
def ExitPrescription (p : Seed) (m : ℂ → ℝ) (V : Window) (J : Measure (ExitPair U)) :=
  GFF J Prod.snd m ∧
  (∀ᵐ x ∂J, let t := x.1.exitTime V;
             x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t)) ∧
  ∀ τ, exitStop V J τ →
    let H := fun x : ExitPair U => (τ x.1,x.1.absolute (τ x.1))
    ∃ M : ExitPair U → Fld U,
      (∀ᵐ x ∂J, x.1.grounded p m (τ x.1) (M x)) ∧
      GreenGiven J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))

-- line 78
def exitJoint (p : Seed) (m : ℂ → ℝ) (V U : Window) : Measure (ExitPair U) :=
  Classical.epsilon (ExitPrescription p m V)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S22Data.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 13
abbrev Ray := ℕ → PlaneRay
-- line 14
abbrev OpenPath := ℕ → Curve

-- line 16
def Exhausts (U : Window) (V : ℕ → Window) :=
  (∀ i, exitWindow (V i) U ∧ insideCompactly (V i) (V (i+1))) ∧
  ⋃ i, points (V i) = points U

-- line 20
def exhauster (U : Window) := Classical.epsilon (Exhausts U)

-- line 22
def Ray.code (U : Window) (e : Ray) : OpenPath :=
  fun i => (e i).exitPath (exhauster U i)

-- line 30
def Ray.consistent (V : ℕ → Window) (e : Ray) :=
  ∀ i, (e i).stoppedAt (V i) ∧ (e (i+1)).exitRay (V i) = e i

-- line 33
abbrev MaxPair (U : Window) := Ray × Fld U

-- line 35
def Maximal (p : Seed) (U : Window) (m : ℂ → ℝ) (V : ℕ → Window) (J : Measure (MaxPair U)) :=
  IsProbabilityMeasure J ∧ (∀ᵐ x ∂J, Ray.consistent V x.1) ∧
    ∀ i, HasLawOn J (fun x => (x.1 i,x.2)) (exitJoint p m (V i) U)

-- line 39
def maximal (p : Seed) (U : Window) (m : ℂ → ℝ) :=
  Classical.epsilon (Maximal p U m (exhauster U))

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Gauges.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 14
inductive Gauge
-- line 15
  | absolute
-- line 16
  | constants
-- line 17
  | turns (r : ℝ)
deriving Inhabited

namespace Gauge

-- line 22
def plane : Gauge → Prop
  | absolute => False
  | constants => True
  | turns r => 0 < r

variable {U : Window}

-- line 29
def pin (g : Gauge) (h : Fld U) : Fld U :=
  match g with
  | absolute => h
  | constants => shift h (-h (unitTest U))
  | turns r => (reduceField r h).rep

-- line 35
def localize (g : Gauge) (V : Window) (h : Fld U) := g.pin (restrictField V h)

-- line 40
def planeLaw (g : Gauge) (V : Window) :=
  let r := match g with | turns r => r | _ => 1
  (wpField r).map (fun h => g.localize V h.rep)

end Gauge

-- line 52
structure Background where
-- line 53
  U : Window
-- line 54
  m : ℂ → ℝ
-- line 55
  gauge : Gauge

namespace Background

-- line 60
def plane (r : ℝ) : Background := ⟨⊤,fun _ => 0,.turns r⟩

-- line 62
def valid (b : Background) :=
  (Greenian b.U ∧ b.U ≠ ⊤ ∧ Harmonic (points b.U) b.m ∧ b.gauge = .absolute) ∨
  (b.U = ⊤ ∧ b.m = 0 ∧ b.gauge.plane)

-- line 66
def law (b : Background) : Measure (Fld b.U) :=
  if b.U = ⊤ then b.gauge.planeLaw b.U else gffLaw b.U b.m

end Background

end IGBlueprint

end

end

/-! ### From `IGBlueprint/RayFamilies.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 15
def around (U : Window) (z : ℂ) :=
  if U = ⊤ then ⊤ else win {w | w+z ∈ points U}

-- line 18
def moveField {U : Window} (V : Window) (z : ℂ) (c : ℝ) (h : Fld U) :=
  pullAdd V (fun w => w+z) (fun _ => c) h

-- line 21
def PlaneRay.addIndex (e : PlaneRay) (i : ℤ) : PlaneRay :=
  ⟨fun s => e.U s + i*fullTurn, e.X, e.η⟩

-- line 24
def PlaneRay.sequence (e : PlaneRay) : Ray :=
  fun i => e.exitRay (exhauster ⊤ i)

-- line 27
/-- Read the bank at time zero of the two-sided clock in the actual
representative. A change by r in that field changes the lift by one. -/
def PlaneRay.aligned (e : PlaneRay) (p : Seed) (h : PlaneField) :=
  let f := localCoord (e.inv 0)
  let k := pullAdd punctured f (fun z => -e.chartTerm p 0 (f z)) h
  let a := e.lifted p.ρ 0
  (∃ o : Opening, o.a = a ∧ o.valid ∧ o.unforced) ∧
  ∀ o : Opening, o.a = a → o.valid → o.unforced →
    o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) k)

-- line 37
def Background.fits (b : Background) (p : Seed) :=
  b.valid ∧ IsConnected (points b.U) ∧ (b.U = ⊤ → b.gauge = .turns p.r)

variable {Ω ι : Type} [MeasurableSpace Ω]

-- line 42
def RaySample (b : Background) (p : Seed) (P : Measure Ω) (z : ℂ) (θ : ℝ)
    (h : Ω → Fld b.U) (γ : Ω → Ray) :=
  z ∈ points b.U ∧ AEMeasurable γ P ∧
  let c := θ*p.σ
  if b.U = ⊤ then
    let H := fun x => moveField ⊤ z c (h x)
    ∃ e : Ω → PlaneRay,
      HasLawOn P (fun x => (e x,reduceField p.r (H x))) (entrance p) ∧
      ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (H x) ∧
        γ x = ((e x).addIndex i).sequence
  else
    let V := around b.U z
    HasLawOn P (fun x => (γ x,moveField V z c (h x)))
      (maximal p V (fun w => b.m (w+z)+c))

namespace Ray

-- line 68
def endTime (U : Window) (γ : Ray) (n : ℕ) := (γ n).exitTime (exhauster U n)

-- line 70
def live (U : Window) (γ : Ray) (t : ℝ) := ∃ n, t ≤ endTime U γ n

-- line 72
def atClock (U : Window) (γ : Ray) (t : ℝ) :=
  (γ (sInf {n | t ≤ endTime U γ n})).absolute t

-- line 81
def geometry (U : Window) (z : ℂ) (γ : Ray) : OpenPath :=
  fun i => (code (around U z) γ i).map (translate z)

-- line 87
def limitPath (U : Window) (z : ℂ) (γ : Ray) :=
  Classical.epsilon fun c : Curve => directedLimit atTop (geometry U z γ) c

end Ray

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Capacity.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 76
def SameField {ι Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld b.U) (γ : Ω → ι → Ray) :=
  flowing k ∧ b.fits (.flow k 0 0) ∧ IsProbabilityMeasure P ∧ HasLawOn P h b.law ∧
  ∀ i, RaySample b (.flow k 0 0) P (z i) (θ i) h (fun x => γ x i)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Traversals.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 14
def deck (j : ℤ) (w : ℂ) := w + fullTurn * j * Complex.I

-- line 16
def PlaneRay.tipLog (e : PlaneRay) (t : ℝ) :=
  let ξ := cis (-e.U t)
  let B := fun z => if z = 0 then (1 : ℂ) else
    (Real.exp (-t) : ℂ) * z * localCoord (e.inv t) z
  (t : ℂ) + limUnder (𝓝[D] ξ) (logAt D B 0 0) + e.U t * Complex.I

-- line 22
def Ray.logPath (U : Window) (γ : Ray) (t : ℝ) := (atClock U γ t).tipLog t

-- line 24
def secantDomain (I : Set ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 < p.2}

-- line 26
def liftedSecants (I : Set ℝ) (v : ℝ → ℂ) (a : ℝ → ℝ → ℝ) :=
  ContinuousOn (Function.uncurry a) (secantDomain I) ∧
    ∀ p ∈ secantDomain I, ArgOf (a p.1 p.2) (v p.2 - v p.1)

-- line 30
/-- Normalization on a simple log-plane traversal. -/
def logSecants (I : Set ℝ) (v : ℝ → ℂ) :=
  Classical.epsilon fun a => liftedSecants I v a ∧
    ∀ t ∈ I, ∀ᶠ s in atBot, a s t = (v t - v s).arg

-- line 40
structure Passage where
  I : Set ℝ
-- line 42
  pos : ℝ → ℂ
  arg : ℝ → ℝ → ℝ
  offset : ℝ

namespace Passage

-- line 64
def logLine (U : Window) (γ : Ray) (p : Seed) (θ : ℝ) (j : ℤ) : Passage :=
  let I := {t | Ray.live U γ t}
  let v := deck j ∘ Ray.logPath U γ
  ⟨I,v,logSecants I v,-θ*p.σ - j*p.r⟩

end Passage

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S28GraphData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace Curve

-- line 20
def tailPairs (a b : Curve) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ a.part p.1 1 = b.part p.2 1}

-- line 23
def merger (a b : Curve) := Classical.epsilon (IsLeast (a.tailPairs b))

-- line 30
def joinPath (a b : Curve) :=
  if a.start = b.start then const a.start else
    let t := a.merger b
    (a.part 0 t.1).join (b.part 0 t.2).rev

end Curve

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S29LiftsData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Passage

-- line 16
/-- A proper log line has bounded height in bounded real slabs.
Use the upper and lower ends of a fixed vertical as test points. -/
def above (a : Passage) : Set ℂ :=
  {z | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)}

-- line 21
def below (a : Passage) : Set ℂ :=
  {z | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)}

end Passage

-- line 29
def sheets (p : Seed) (θ : ℝ) (γ : Ray) := Passage.logLine ⊤ γ p θ

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Lenses.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace Passage

-- line 34
def gapRegion (a c : Passage) := a.above ∩ c.below

end Passage

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S31NetsData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 16
def planeBranch (z : ℂ) (γ : Ray) := Ray.limitPath ⊤ z γ

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S31BanksData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

-- line 47
def ordinarySample (P : Measure Ω) (b : Background) (k : ℝ)
    (z : ℂ) (θ : ℝ) (h : Ω → Fld b.U) (a : Ω → Ray) :=
  b.fits (.flow k 0 0) ∧ HasLawOn P h b.law ∧ RaySample b (.flow k 0 0) P z θ h a

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S31WindingData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Curve

-- line 12
def winds (c : Curve) (z : ℂ) (n : ℤ) :=
  c.start = c.finish ∧ pole ∉ c.trace ∧
  ∃ a : ℝ → ℝ, ContinuousOn a unitInterval ∧
    (∀ t ∈ unitInterval, ArgOf (a t) (value (c.run t) - z)) ∧ a 1 - a 0 = n*fullTurn

-- line 17
def indexAt (c : Curve) (z : ℂ) := Classical.epsilon (c.winds z)

-- line 19
/-- Lift starting in the open gap, and follow the bordering line
in its positive direction on a terminal interval. -/
def attaches (c : Curve) (z : ℂ) (p : ℤ → Passage) (i : Fin 2) :=
  ∃ l : ℝ → ℂ, ContinuousOn l (Ico 0 1) ∧ l 0 ∈ (p 0).gapRegion (p 1) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (l s)+z) = c.run s ∧
      l s ∈ closure (p 0).above ∩ closure (p 1).below) ∧
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ (t : ℝ) (τ : ℝ → ℝ),
      StrictMonoOn τ (Ico s 1) ∧ BijOn τ (Ico s 1) (Ici t) ∧
      ∀ v ∈ Ico s 1, l v = (p i.val).pos (τ v)

end Curve

variable {ι Ω : Type} [MeasurableSpace Ω]

-- line 33
def planeSamples (k θ : ℝ) (P : Measure Ω) (z : ι → ℂ)
    (h : Ω → PlaneField) (γ : Ω → ι → Ray) :=
  SameField (.plane (period k)) k P z (fun _ => θ) h γ

-- line 37
def branches (z : ι → ℂ) (γ : ι → Ray) (i : ι) := planeBranch (z i) (γ i)

-- line 39
def treeJoin (z : ι → ℂ) (γ : ι → Ray) (i j : ι) :=
  (branches z γ i).joinPath (branches z γ j)

-- line 42
def walkAround (z : ι → ℂ) (L R : ι → Ray) (i j : ι) :=
  (treeJoin z L i j).join (treeJoin z R j i)

-- line 45
def attachesTo (k θ : ℝ) (z : ι → ℂ) (L : ι → Ray) (i j : ι) :=
  (branches z L i).attaches (z j) (sheets (.flow k 0 0) θ (L j))

-- line 48
def port (k θ : ℝ) (z : ι → ℂ) (L : ι → Ray) (i j : ι) :=
  Classical.epsilon (attachesTo k θ z L i j)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S32OrderData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 13
abbrev SeedList := ℕ → ℂ
-- line 14
abbrev Tree := ℕ → Ray
-- line 15
abbrev LeafOrder := ℕ → ℕ → Prop

-- line 17
def distinctDense (z : SeedList) := DenseRange z ∧ Function.Injective z

-- line 19
def WholeTrees {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (z : SeedList) (h : Ω → PlaneField) (L R : Ω → Tree) :=
  distinctDense z ∧ planeSamples k (π/2) P z h L ∧ planeSamples k (-π/2) P z h R

-- line 23
def leftOrder (k : ℝ) (z : SeedList) (L : Tree) : LeafOrder :=
  fun i j => i ≠ j ∧ port k (π/2) z L i j = 0

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S32ContourData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
-- line 10
structure Contour where
-- line 11
  η : ℝ → ℂ
-- line 12
deriving Inhabited

namespace Contour

-- line 16
instance instMeasurableSpace : MeasurableSpace Contour := observed fun c : Contour => (c.η,decide (Continuous c.η))

-- line 18
def proper (c : Contour) :=
  Continuous c.η ∧ Tendsto (pt ∘ c.η) atBot (𝓝 pole) ∧ Tendsto (pt ∘ c.η) atTop (𝓝 pole)

-- line 21
def interval (c : Contour) (s t : ℝ) := c.η '' Icc s t

-- line 23
def areaTime (c : Contour) :=
  ∀ s t, s ≤ t → volume (c.interval s t) = ENNReal.ofReal (t-s)

-- line 26
def atArea (c : Contour) := c.proper ∧ Function.Surjective c.η ∧ c.areaTime

-- line 28
def through (c : Contour) (w : ℂ) := sInf (c.η ⁻¹' {w})

-- line 30
def centered (c : Contour) := c.through 0 = 0

-- line 32
def atMark (c : Contour) (w : ℂ) := c.η ⁻¹' ({w} : Set ℂ) = {c.through w}

-- line 34
def ordered (c : Contour) (z : SeedList) (r : LeafOrder) :=
  Continuous c.η ∧ ∃ T : ℕ → ℝ, DenseRange T ∧ Function.Injective T ∧
    (∀ i j, r i j ↔ T i < T j) ∧ ∀ i, c.η (T i) = z i

-- line 38
/-- Dense embeddings into ℝ model completion with endpoints omitted. -/
def uniqueExtension (c : Contour) (z : SeedList) (r : LeafOrder) :=
  c.ordered z r ∧
  (∀ T : ℕ → ℝ, DenseRange T → Function.Injective T → (∀ i j, r i j ↔ T i < T j) →
    ∃! a : Contour, Continuous a.η ∧ ∀ i, a.η (T i) = z i) ∧
  ∀ a : Contour, a.ordered z r →
    (∃ τ : ℝ ≃o ℝ, a.η = c.η ∘ τ) ∧
      (a.areaTime → ∃ u : ℝ, ∀ t, a.η t = c.η (t+u))

-- line 47
def markedImage (c : Contour) (z : SeedList) (L R : Tree) (i j : ℕ) :=
  let B := c.interval (c.through (z i)) (c.through (z j))
  let W := walkAround z L R i j
  B = closure (interior B) ∧ frontier B ⊆ W.finiteTrace ∧
    ∀ w ∉ W.finiteTrace, W.winds w (W.indexAt w) ∧ (w ∈ B ↔ W.indexAt w ≠ 0)

-- line 53
def realizes (c : Contour) (k : ℝ) (z : SeedList) (L R : Tree) :=
  let r := leftOrder k z L
  c.atArea ∧ c.centered ∧ c.uniqueExtension z r ∧ (∀ i, c.atMark (z i)) ∧
    ∀ i j, r i j → c.markedImage z L R i j

end Contour

-- line 60
/-- One field function for all prescribed dense lists. Time
translation is fixed by the first visit to the origin. -/
def ContourVersion (k : ℝ) (F : WPField (period k) → Contour) :=
  Measurable F ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : SeedList)
    (h : Ω → PlaneField) (L R : Ω → Tree), WholeTrees k P z h L R →
    ∀ᵐ x ∂P, (F (reduceField (period k) (h x))).realizes k z (L x) (R x)

-- line 68
def planeContour (k : ℝ) := Classical.epsilon (ContourVersion k)

-- line 70
def contourLaw (k : ℝ) := (wpField (period k)).map (planeContour k)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S34CellsData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {Ω : Type} [MeasurableSpace Ω]

-- line 15
def ordinaryContour (k : ℝ) (h : PlaneField) := planeContour k (reduceField (period k) h)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S76QuantumData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 14
def radialMollifier (z : ℂ) :=
  if ‖z‖ < 1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0

end IGBlueprint

end

end

/-! ### From `MoT/SfcCurve.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

-- line 23
/-- The law of the whole-plane space-filling SLE of parameter `16/γ²` from `∞` to `∞`, in Lebesgue area time, with the
first visit of the origin at time zero. -/
def curveLaw (γ : ℝ) : Measure Contour := contourLaw (γ ^ 2)

-- line 27
/-- Re-rooting at the time `t`: "shifting time by `t` and translating the new root to zero", `η(· + t) - η(t)`. -/
def reroot (c : Contour) (t : ℝ) : Contour := ⟨fun s => c.η (t + s) - c.η t⟩

-- line 30
/-- Change of clock. -/
def retime (c : Contour) (τ : ℝ → ℝ) : Contour := ⟨c.η ∘ τ⟩

-- line 33
/-- Rotation about the origin. -/
def rotate (θ : ℝ) (c : Contour) : Contour := ⟨fun t => cis θ * c.η t⟩

-- line 52
/-- The signed `μ`-mass of the curve between the times `0` and `t`. -/
def clock (μ : Measure ℂ) (c : Contour) (t : ℝ) : ℝ :=
  if 0 ≤ t then (μ (c.interval 0 t)).toReal else -(μ (c.interval t 0)).toReal

-- line 56
/-- The curve parametrized by `μ`, with the time zero kept: the "reparametrized according to area" of 1.9. Meaningful when
`clock μ c` is a bijection of the line, see `clocked_unique`. -/
def clocked (μ : Measure ℂ) (c : Contour) : Contour := retime c (Function.invFun (clock μ c))

-- line 62
/-- The two walks at the origin as one Borel function of the curve: left, that is the flow line of angle `π/2` from `0`,
and right, that of angle `-π/2`, both directed from `0` to `∞`. By `IGBlueprint.n32_3` the curve determines them. -/
def WalkVersion (k : ℝ) (F : Contour → Curve × Curve) : Prop :=
  Measurable F ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (L R : Ω → Ray), IsProbabilityMeasure P →
    ordinarySample P (.plane (period k)) k 0 (π / 2) h L →
    ordinarySample P (.plane (period k)) k 0 (-π / 2) h R →
    ∀ᵐ x ∂P, F (ordinaryContour k (h x)) = (planeBranch 0 (L x), planeBranch 0 (R x))

-- line 71
def rootWalks (k : ℝ) : Contour → Curve × Curve := Classical.epsilon (WalkVersion k)

-- line 73
/-- The directed frontier walk of colour `i` at the time `t`, from `η(t)` to `∞`. The curve may have any increasing clock: it
is re-rooted at `t` and put into area time before the walks are read. The colours are those of the rays of the field `H`
(`left` for the angle `π/2`), "the physical left and right labels of the outward future". A function on almost all curves, so
to be used at prescribed times and at Lebesgue almost every time. The walks at all times are in `SfcTree`. -/
def walk (k : ℝ) (c : Contour) (t : ℝ) (i : Side) : Curve :=
  let W := rootWalks k (clocked volume (reroot c t))
  (i.select W.1 W.2).map (translate (c.η t))

end MoT.Sfc

end

end

/-! ### From `MoT/SrfBase.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 20
/-- `Q = 2/γ + γ/2`. Text, page 2; DMS after (1.2). -/
def Q (γ : ℝ) : ℝ := QuantumZipper.Qc γ

-- line 23
/-- The logarithmic correction `Q log |f'|` of DMS (1.3). -/
def corr (γ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ := Q γ * Real.log ‖deriv f z‖

-- line 26
/-- Coordinate change: `f` maps `V` conformally into `U`, and `chg γ V f h = h ∘ f + Q log |f'|` is a
field on `V`. Text §3: `f^* h = h ∘ f + Q log |f'|`; DMS (1.3). -/
def chg (γ : ℝ) {U : Window} (V : Window) (f : ℂ → ℂ) (h : Fld U) : Fld V :=
  pullAdd V f (corr γ f) h

end MoT

end

end

/-! ### From `MoT/SfcSides.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

-- line 75
/-- `u` reads the arc `J` of the real line as times of the directed curve `A`, on the shore of side `i`: `F` is a conformal
chart of a component of the complement of `A`, continuous up to the boundary. The upper half-plane lies on the left of the
line, so on the left shore `u` is increasing and on the right shore decreasing. -/
-- line 78
structure ShoreChart (A : Curve) (i : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ) : Prop where
  comp : ∃ U ∈ componentsOf A.traceᶜ, Extended F half U
  isOpen : IsOpen J
  conn : J.OrdConnected
  cont : ContinuousOn u J
  mono : i.select (StrictMonoOn u J) (StrictAntiOn u J)
  maps : MapsTo u J (Ioo 0 1)
  value : ∀ x ∈ J, F (realPt x) = A.run (u x)

-- line 87
/-- The times of `A` which are seen from the open side `i`. -/
def seen (A : Curve) (i : Side) : Set ℝ := {t | ∃ F J u, ShoreChart A i F J u ∧ t ∈ u '' J}

end MoT.Sfc

end

end

/-! ### From `MoT/SfcTree.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint (Side)

namespace MoT.Sfc

-- line 19
/-- The coordinate of colour `i` of a pair: `left` first, `right` second. -/
def coord (i : Side) (p : ℝ × ℝ) : ℝ := i.select p.1 p.2

end MoT.Sfc

end

end

/-! ### From `MoT/SrfMeas.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 24
/-- The smooth radial density on the disk of radius `1/2` (text: "a smooth probability density,
supported compactly in the open unit disk (radial)"). -/
def bulkBump (z : ℂ) : ℝ := radialMollifier (2 * z) / ∫ w : ℂ, radialMollifier (2 * w)

-- line 28
/-- The same around `i/2` with radius `1/4` (text: "or compactly in the upper half of the disk for an
edge", "symmetric in its horizontal coordinate"). -/
def edgeBump (z : ℂ) : ℝ :=
  radialMollifier (4 * (z - Complex.I / 2)) / ∫ w : ℂ, radialMollifier (4 * (w - Complex.I / 2))

-- line 33
/-- `I_φ`: "the double integral of `-log|x-y|` for the corresponding probability". -/
def logEnergy (ρ : ℂ → ℝ) : ℝ := ∫ z, ∫ w, -Real.log ‖z - w‖ * ρ z * ρ w

-- line 36
/-- "Use its even symmetrization when computing log energy." -/
def evenPart (ρ : ℂ → ℝ) (z : ℂ) : ℝ := (ρ z + ρ (star z)) / 2

-- line 39
/-- The density `ρ` moved to `x` at scale `e^{-s}`. -/
def atScale (ρ : ℂ → ℝ) (x : ℂ) (s : ℝ) (w : ℂ) : ℝ :=
  Real.exp s ^ 2 * ρ ((Real.exp s : ℂ) * (w - x))

-- line 51
/-- `ε^{k/4} exp ((γ/2) h_ε(x)) · exp (-(k/4) I)` with `ε = e^{-s}`: DMS (1.2). -/
def lenDens (γ : ℝ) (h : HField) (s x : ℝ) : ℝ :=
  Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * h (asTest hWin (atScale edgeBump x s)))

-- line 61
def lenApp (γ : ℝ) (h : HField) (n : ℕ) : Measure ℝ :=
  volume.withDensity fun x =>
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x)

-- line 67
def lenSeq (γ : ℝ) (h : HField) (j : ℕ) : Measure ℝ := lenApp γ h (2 ^ j)

-- line 73
/-- Quantum length `ν_h` on the open part `I` of the real line, for a field on `ℍ`. -/
def qLenOn (γ : ℝ) (I : Set ℝ) (h : HField) : Measure ℝ :=
  if H : ∃ ν, QuantumZipper.IsVagueLimitOnR I (lenSeq γ h) ν then H.choose else 0

end MoT

end

end

/-! ### From `MoT/SfcLength.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

-- line 26
/-- `m` is the quantum length of the directed curve `A`, measured from its open side `i`, as a measure on the time of `A`: in
every shore chart it is the length on the line of the field in this chart, and the times not seen from this side have no
mass ("its length on the open sides after cutting at that ray, giving the omitted times zero mass"). -/
def IsShoreLength (γ : ℝ) (h : PlaneField) (A : Curve) (i : Side) (m : Measure ℝ) : Prop :=
  m (seen A i)ᶜ = 0 ∧ ∀ F J u, ShoreChart A i F J u →
    m.restrict (u '' J) = ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J).map u

-- line 33
/-- One measure is the length from both sides. -/
def IsCommonLength (γ : ℝ) (h : PlaneField) (A : Curve) (m : Measure ℝ) : Prop := ∀ i, IsShoreLength γ h A i m

end MoT.Sfc

end

end

/-! ### From `MoT/Num/N23_ContDef.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.N23

-- line 18
/-- `d = 1 + γ²/8`, the dimension of the frontier rays. -/
def dim (γ : ℝ) : ℝ := 1 + γ ^ 2 / 8

-- line 21
/-- `Cont_d(S) = c`: the area of the closed `ε`-neighbourhood of `S`, times `ε^{d-2}`, tends to `c` as `ε ↓ 0`. -/
def HasContent (d : ℝ) (S : Set ℂ) (c : ℝ≥0∞) : Prop :=
  Tendsto (fun ε : ℝ => volume (Metric.cthickening ε S) * ENNReal.ofReal (ε ^ (d - 2))) (𝓝[>] 0) (𝓝 c)

-- line 25
/-- The point of `ℂ` at the time `t` of the curve (`0` if the curve is at `∞`). -/
def point (A : Curve) (t : ℝ) : ℂ := value (A.run t)

-- line 28
/-- The points of `ℂ` which the curve visits between the times `s` and `t`. -/
def arc (A : Curve) (s t : ℝ) : Set ℂ := pt ⁻¹' (A.run '' Icc s t)

-- line 31
/-- `m` is the natural occupation measure of the directed curve `A`, on the times `(0,1)` of its traversal: every compact
interval of interior times has a finite `d`-content, equal to its `m`-mass; `m` has no atoms and charges every nondegenerate
interval. -/
-- line 34
structure IsContentMeasure (d : ℝ) (A : Curve) (m : Measure ℝ) : Prop where
  supp : m (Ioo 0 1)ᶜ = 0
  content : ∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → HasContent d (arc A s t) (m (Icc s t))
  finite : ∀ s t : ℝ, 0 < s → t < 1 → m (Icc s t) ≠ ∞
  diffuse : ∀ t : ℝ, m {t} = 0
  full : ∀ s t : ℝ, 0 < s → s < t → t < 1 → 0 < m (Icc s t)

end MoT.N23

end

end

/-! ### From `MoT/S03F1Def.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

-- line 25
/-- The kernel of the whole plane, `-log|z-w|`. -/
def kerC (z w : ℂ) : ℝ := -Real.log ‖z - w‖

variable {Ω : Type} [MeasurableSpace Ω]

-- line 88
/-- Potential `∫ K(z,w) σ(dw)` of a measure. -/
def pot (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) (z : ℂ) : ℝ := ∫ w, K z w ∂σ

-- line 94
/-- `K_σ`: "subtract the `σ` average in each variable and add back the double average". -/
def pinKer (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) (z w : ℂ) : ℝ :=
  K z w - pot K σ z - pot K σ w + ∫ u, pot K σ u ∂σ

-- line 111
/-- The unit circle law. -/
def circ : Measure ℂ := QuantumZipper.circleUnif 0 1

end MoT.S03F1

end

end

/-! ### From `MoT/SrfLaws.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 34
/-- The centered Gaussian field on `U` with covariance kernel `G`. -/
def IsGaussField (U : Window) (G : ℂ → ℂ → ℝ) (P : Measure (Fld U)) : Prop :=
  IsProbabilityMeasure P ∧ ∀ φ : Test U,
    ∫ h, cis (h φ) ∂P = charGaussian 0 (∫ z, ∫ w, G z w * φ z * φ w)

-- line 39
/-- Its law (existence for `latH`, `latC` is an open obligation in `SrfOpen.lean`; without it this
would be a point mass). -/
def gaussField (U : Window) (G : ℂ → ℂ → ℝ) : Measure (Fld U) :=
  if H : ∃ P, IsGaussField U G P then H.choose else Measure.dirac 0

end MoT

end

end

/-! ### From `MoT/Num/N23_5Def.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

-- line 21
/-- `ε^{k/8} exp((γ/2) h_ε(z)) · exp(-(k/8) I)` with `ε = e^{-s}`; zero where the disk of radius `ε` leaves `ℍ`. -/
def chaosDens (γ : ℝ) (h : PlaneField) (s : ℝ) (z : ℂ) : ℝ :=
  if Metric.closedBall z (Real.exp (-s)) ⊆ IGBlueprint.H then
    Real.exp (-(γ ^ 2 / 8) * (s + logEnergy bulkBump)) * Real.exp (γ / 2 * h (asTest ⊤ (atScale bulkBump z s)))
  else 0

-- line 27
/-- The approximations of the chaos with base measure `ρ`: the densities averaged over `n < s < 2n` with weight `1/n`,
`n = 2^j`. -/
def chaosSeq (γ : ℝ) (h : PlaneField) (ρ : Measure ℂ) (j : ℕ) : Measure ℂ :=
  ρ.withDensity fun z =>
    ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * ((2 ^ j : ℕ) : ℝ)), chaosDens γ h s z)

-- line 33
/-- The law of the whole-plane free field, pinned on the unit circle. -/
def planeGFF : Measure PlaneField := gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)

end MoT.N23

end

end

/-! ### From `MoT/Num/N23_6Def.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.N23

-- line 17
/-- `r` is an increasing parametrization of the ray `A` by `[0,∞)`, starting at zero. -/
def IsRayParam (A : Curve) (r : ℝ → ℂ) : Prop :=
  ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) ∧ StrictMonoOn φ (Ici 0) ∧ φ 0 = 0 ∧ Tendsto φ atTop (𝓝 1) ∧
    ∀ s, 0 ≤ s → pt (r s) = A.run (φ s)

-- line 22
/-- `z` is the net Minkowski length of colour `i` between the times `0` and `t` of `c`. With `A` the ray from `c.η t` and `B`
the ray from the origin: in all increasing parametrizations the truncated differences `A((e,∞)) \ B` and `B((e,∞)) \ A` have
finite contents, and the difference of these tends to `z` as `e ↓ 0`; both rays carry content measures, and `z` is the
difference of the masses up to the merger of the two rays. -/
def IsNetContent (γ : ℝ) (c : Contour) (t : ℝ) (i : Side) (z : ℝ) : Prop :=
  let A := Sfc.walk (γ ^ 2) c t i
  let B := Sfc.walk (γ ^ 2) c 0 i
  (∃ r, IsRayParam A r) ∧ (∃ r, IsRayParam B r) ∧
  (∀ r r₀ : ℝ → ℂ, IsRayParam A r → IsRayParam B r₀ → ∃ a b : ℝ → ℝ≥0∞,
    (∀ e : ℝ, 0 < e → a e ≠ ∞ ∧ b e ≠ ∞ ∧ HasContent (dim γ) (r '' Ioi e \ B.finiteTrace) (a e) ∧
      HasContent (dim γ) (r₀ '' Ioi e \ A.finiteTrace) (b e)) ∧
    Tendsto (fun e => (a e).toReal - (b e).toReal) (𝓝[>] 0) (𝓝 z)) ∧
  ∃ mA mB : Measure ℝ, IsContentMeasure (dim γ) A mA ∧ IsContentMeasure (dim γ) B mB ∧
    (A ≠ B → mA (Icc 0 (A.merger B).1) ≠ ∞ ∧ mB (Icc 0 (A.merger B).2) ≠ ∞ ∧
      z = (mA (Icc 0 (A.merger B).1)).toReal - (mB (Icc 0 (A.merger B).2)).toReal)

-- line 38
/-- `H = (H_L, H_R)` is the pair of Minkowski lengths: a Borel function of the curve, almost surely continuous, whose value at
each fixed time is almost surely the net content of the two colours. -/
-- line 40
structure IsContentPair (γ : ℝ) (H : Contour → ℝ → ℝ × ℝ) : Prop where
  meas : Measurable H
  cont : ∀ᵐ c ∂Sfc.curveLaw γ, Continuous (H c)
  value : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, IsNetContent γ c t i (Sfc.coord i (H c t))

end MoT.N23

end

end
