import Mathlib

/-! # Mating of trees: the definitions behind items 1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8.

This file imports Mathlib only. The definitions below are copied, under their own names, from the files named in the
headings (`-- line N` is the line at which the declaration stands in that file): exactly the declarations which the
statements of these items use.

Which lines are definitions and which are proofs: of the lines of declarations, 1377 are definitions, structures and
instances, which is all that a reader needs, and 948 belong to the 78 declarations beginning `theorem` or `lemma`,
whose proofs the kernel checks; some definitions are built from them, the comparator compares them too, and each is
marked `existence proof: a reader may skip it`. The line `run_cmd` at the head of each part empties a cache of Lean, so
that the part is compiled like its file in the library, on its own. The `Challenge.lean` of each item imports this file,
and the comparator checks that every declaration which its theorem uses is identical to the one the proof is checked
against.
-/

set_option autoImplicit false

/-! ### From `QuantumZipper/Common/Basic.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CommCStarAlgebra.toNormedCommRing CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory

namespace QuantumZipper

-- line 22
/-- The open upper half-plane `ℍ = {z : Im z > 0}`, as a subset of `ℂ`. -/
def H : Set ℂ := {z | 0 < z.im}

-- line 25
/-- The closed upper half-plane `{z : Im z ≥ 0}`. -/
def Hbar : Set ℂ := {z | 0 ≤ z.im}

-- line 28 (existence proof: a reader may skip it)
theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

-- line 34
/-- The LQG constant `Q = 2/γ + γ/2`. -/
def Qc (γ : ℝ) : ℝ := 2 / γ + γ / 2

-- line 37
/-- The imaginary-geometry constant `χ = 2/√κ − √κ/2`. -/
def chiC (κ : ℝ) : ℝ := 2 / Real.sqrt κ - Real.sqrt κ / 2

-- line 52
/-- Round down to the dyadic grid of mesh `2^{-n}`. -/
def dyadicRound (n : ℕ) (x : ℝ) : ℝ := ⌊(2 : ℝ) ^ n * x⌋ / (2 : ℝ) ^ n

-- line 55
/-- Round both coordinates down to the dyadic grid of mesh `2^{-n}`. -/
def dyadicRoundC (n : ℕ) (z : ℂ) : ℂ := ⟨dyadicRound n z.re, dyadicRound n z.im⟩

end QuantumZipper

end

end

/-! ### From `QuantumZipper/Loewner/Forward.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

-- line 43
/-- The forward map `f_T(z)`: the value at time `T` of a chosen solution of the centered
forward flow on `[0,T]` started at `z`, if one exists, else the junk value `0`. -/
def fwdMap (W : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  if h : ∃ u, IsForwardSol W z T u then h.choose T else 0

-- line 53
/-- The canonical branch of `log f_T'(z)`: minus the integral of `2/f_s(z)^2`. Its imaginary
part is, by definition, the continuous branch of `arg f_T'` vanishing at `∞`. -/
def logDerivFwd (W : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  -∫ s in (0 : ℝ)..T, 2 / (fwdMap W s z) ^ 2

end QuantumZipper

end

end

/-! ### From `QuantumZipper/GFF/Kernels.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CommCStarAlgebra.toNormedCommRing CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QuantumZipper

-- line 24
/-- The zero-boundary Green's function on `ℍ`, `G^{ℍ_0}(x,y) = log|x-ȳ| - log|x-y|`
(Sheffield (3.5)). -/
def greenH (x y : ℂ) : ℝ := Real.log ‖x - conj y‖ - Real.log ‖x - y‖

end QuantumZipper

end

end

/-! ### From `LQGMetric/Statement/Field.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

end QuantumZipper

end

end

/-! ### From `QuantumZipper/LQG/Measures.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

/-! ### From `LQGDimension/Existence/AssemblyAux1.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LQGDimension.ExistAsm

-- line 29
/-- The law of an i.i.d. standard Gaussian sequence. -/
def stdP : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

-- line 32
instance instIsProbabilityMeasureForallNatRealStdP : IsProbabilityMeasure stdP := by
  unfold stdP
  infer_instance

-- line 36 (existence proof: a reader may skip it)
theorem hasLaw_eval (k : ℕ) : HasLaw (fun ω : ℕ → ℝ => ω k) (gaussianReal 0 1) stdP :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) k).hasLaw

-- line 39 (existence proof: a reader may skip it)
theorem stdP_map_eval (k : ℕ) : stdP.map (fun ω => ω k) = gaussianReal 0 1 :=
  (hasLaw_eval k).map_eq

-- line 42 (existence proof: a reader may skip it)
theorem iIndepFun_eval : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => ω k) stdP := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => measurable_pi_apply k)]
  change stdP.map id = Measure.infinitePi (fun i => stdP.map (fun ω => ω i))
  simp only [stdP_map_eval, Measure.map_id]
  rfl

-- line 48 (existence proof: a reader may skip it)
theorem hasGaussianLaw_eval (k : ℕ) : HasGaussianLaw (fun ω : ℕ → ℝ => ω k) stdP :=
  (hasLaw_eval k).hasGaussianLaw

-- line 51 (existence proof: a reader may skip it)
theorem integral_eval (k : ℕ) : ∫ ω, ω k ∂stdP = 0 := by
  rw [(hasLaw_eval k).integral_eq, integral_id_gaussianReal]

-- line 54 (existence proof: a reader may skip it)
theorem variance_eval (k : ℕ) : Var[fun ω : ℕ → ℝ => ω k; stdP] = 1 := by
  rw [(hasLaw_eval k).variance_eq, variance_id_gaussianReal]
  simp

-- line 58 (existence proof: a reader may skip it)
/-- `Σ_{k<M} w_k ω_k` is a centered Gaussian with variance `Σ_{k<M} w_k²`. -/
theorem hasLaw_sum_mul (w : ℕ → ℝ) (M : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ∑ k ∈ Finset.range M, w k * ω k)
      (gaussianReal 0 (∑ k ∈ Finset.range M, w k ^ 2).toNNReal) stdP := by
  set S : (ℕ → ℝ) → ℝ := fun ω => ∑ k ∈ Finset.range M, w k * ω k with hS
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => w k * ω k) stdP :=
    iIndepFun_eval.comp (fun k x => w k * x) (fun k => measurable_const_mul (w k))
  have hG1 : ∀ k : ℕ, HasGaussianLaw (fun ω : ℕ → ℝ => w k * ω k) stdP := fun k => by
    simpa [smul_eq_mul] using (hasGaussianLaw_eval k).fun_smul (w k)
  have hindF : iIndepFun (fun (i : Fin M) (ω : ℕ → ℝ) => w i * ω i) stdP :=
    hind.precomp (g := (Fin.val : Fin M → ℕ)) Fin.val_injective
  have hGS : HasGaussianLaw S stdP := by
    have := iIndepFun.hasGaussianLaw_fun_sum (fun i : Fin M => hG1 i) hindF
    have e : S = fun ω => ∑ i : Fin M, w i * ω i := by
      funext ω
      simp only [hS]
      exact (Fin.sum_univ_eq_sum_range (fun k => w k * ω k) M).symm
    rw [e]
    exact this
  have hmean : ∫ ω, S ω ∂stdP = 0 := by
    simp only [hS]
    rw [integral_finsetSum]
    · simp [integral_const_mul, integral_eval]
    · intro k _
      exact (hG1 k).integrable
  have hvar : Var[S; stdP] = ∑ k ∈ Finset.range M, w k ^ 2 := by
    have e : S = ∑ k ∈ Finset.range M, (fun ω : ℕ → ℝ => w k * ω k) := by
      funext ω
      simp [hS, Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun k _ => (hG1 k).memLp_two)
      (fun i _ j _ hij => hind.indepFun hij)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [variance_const_mul, variance_eval, mul_one]
  have hmap := hGS.map_eq_gaussianReal
  refine ⟨hGS.aemeasurable, ?_⟩
  rw [hmap, hmean, hvar]

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- line 101 (existence proof: a reader may skip it)
theorem charFun_map_eq_integral {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (u : ℝ) :
    charFun (P.map Z) u = ∫ ω, Complex.exp (u * Z ω * Complex.I) ∂P := by
  rw [charFun_apply_real, integral_map hZ]
  exact Continuous.aestronglyMeasurable (by fun_prop)

-- line 106 (existence proof: a reader may skip it)
/-- **A.e. limits of centered real Gaussians** with converging variances are centered Gaussian
with the limit variance. -/
theorem hasLaw_gaussianReal_of_tendsto [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Y₀ : Ω → ℝ}
    {v : ℕ → ℝ} {v₀ : ℝ} (hY : ∀ n, HasLaw (Y n) (gaussianReal 0 (v n).toNNReal) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y₀ ω)))
    (hv : Tendsto v atTop (𝓝 v₀)) :
    HasLaw Y₀ (gaussianReal 0 v₀.toNNReal) P := by
  have hmeas : ∀ n, AEMeasurable (Y n) P := fun n => (hY n).aemeasurable
  have hY₀ : AEMeasurable Y₀ P := aemeasurable_of_tendsto_metrizable_ae atTop hmeas hlim
  refine ⟨hY₀, ?_⟩
  apply Measure.ext_of_charFun
  funext u
  have hc : Continuous fun x : ℝ => Complex.exp (u * x * Complex.I) := by fun_prop
  have h1 : Tendsto (fun n => charFun (P.map (Y n)) u) atTop (𝓝 (charFun (P.map Y₀) u)) := by
    simp_rw [charFun_map_eq_integral (hmeas _), charFun_map_eq_integral hY₀]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => hc.comp_aestronglyMeasurable (hmeas n).aestronglyMeasurable)
      (integrable_const 1) (fun n => ae_of_all _ fun ω => ?_) ?_
    · have : (u : ℂ) * (Y n ω : ℂ) = ((u * Y n ω : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hlim] with ω hω
      exact (hc.tendsto _).comp hω
  have h2 : Tendsto (fun n => charFun (P.map (Y n)) u) atTop
      (𝓝 (charFun (gaussianReal 0 v₀.toNNReal) u)) := by
    simp_rw [fun n => (hY n).map_eq, charFun_gaussianReal]
    have hv' : Tendsto (fun n => ((v n).toNNReal : ℝ)) atTop (𝓝 (v₀.toNNReal : ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp ((continuous_real_toNNReal.tendsto _).comp hv)
    have hv'' : Tendsto (fun n => (((v n).toNNReal : ℝ) : ℂ)) atTop
        (𝓝 ((v₀.toNNReal : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hv'
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact tendsto_const_nhds.sub ((hv''.mul tendsto_const_nhds).div_const 2)
  rw [tendsto_nhds_unique h1 h2]

end Limit

-- line 144 (existence proof: a reader may skip it)
/-- A finite family of real random variables all of whose linear combinations are centered
real Gaussians is a Gaussian vector. -/
theorem hasGaussianLaw_pi_of_forall_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (Y i) P)
    (h : ∀ c : ι → ℝ, ∃ v : NNReal,
      HasLaw (fun ω => ∑ i, c i * Y i ω) (gaussianReal 0 v) P) :
    HasGaussianLaw (fun ω i => Y i ω) P := by
  classical
  have hm : AEMeasurable (fun ω i => Y i ω) P := AEMeasurable.of_eval hmeas
  refine ⟨hm, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  obtain ⟨v, hv⟩ := h (fun i => L (fun j => if i = j then 1 else 0))
  refine ⟨0, v, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm]
  rw [← hv.map_eq]
  congr 1
  funext ω
  simp only [Function.comp_apply]
  rw [show L (fun i => Y i ω) = L.toLinearMap (fun i => Y i ω) from rfl,
    LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  rfl

end LQGDimension.ExistAsm

end

end

/-! ### From `QuantumZipper/Proofs/GFF/Existence/GaussianSeries.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace QuantumZipper.GFFExist

open LQGDimension.ExistAsm

-- line 32
/-- Partial sums of the Gaussian series `Σ_k a_k ω_k`. -/
def gsPartial (a : ℕ → ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range n, a k * ω k

-- line 35 (existence proof: a reader may skip it)
lemma measurable_gsPartial (a : ℕ → ℝ) (n : ℕ) : Measurable (gsPartial a n) := by
  unfold gsPartial
  exact Finset.measurable_sum _ fun k _ => by fun_prop

-- line 39 (existence proof: a reader may skip it)
lemma gs_sum_range_ite {f : ℕ → ℝ} {m M : ℕ} (h : m ≤ M) :
    ∑ k ∈ Finset.range M, (if k < m then f k else 0) = ∑ k ∈ Finset.range m, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h' => h'.2, fun h' => ⟨lt_of_lt_of_le h' h, h'⟩⟩

-- line 47 (existence proof: a reader may skip it)
lemma gs_ite_mul_ite (f g : ℕ → ℝ) (m n k : ℕ) :
    (if k < m then f k else 0) * (if k < n then g k else 0) =
      if k < min m n then f k * g k else 0 := by
  by_cases h1 : k < m <;> by_cases h2 : k < n <;> simp [h1, h2, lt_min_iff]

-- line 52 (existence proof: a reader may skip it)
lemma gs_summable_mul {a b : ℕ → ℝ} (ha : Summable fun k => a k ^ 2)
    (hb : Summable fun k => b k ^ 2) : Summable fun k => a k * b k := by
  refine Summable.of_norm_bounded (ha.add hb) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|a k| - |b k|), sq_abs (a k), sq_abs (b k)]

-- line 60 (existence proof: a reader may skip it)
lemma gs_meas_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} {v : NNReal} (hD : HasLaw D (gaussianReal 0 v) P) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ |D ω|} ≤ ENNReal.ofReal (v / c ^ 2) := by
  have hmem : MemLp D 2 P := hD.hasGaussianLaw.memLp_two
  have h := meas_ge_le_variance_div_sq hmem hc
  have hmean : P[D] = 0 := by rw [hD.integral_eq, integral_id_gaussianReal]
  rw [hmean, hD.variance_eq, variance_id_gaussianReal] at h
  simpa using h

-- line 75 (existence proof: a reader may skip it)
lemma gs_diff_eq (a : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m) (ω : ℕ → ℝ) :
    gsPartial a m ω - gsPartial a n ω =
      ∑ k ∈ Finset.range m, (if n ≤ k then a k else 0) * ω k := by
  unfold gsPartial
  have hsplit : ∀ k, a k * ω k = (if k < n then a k * ω k else 0) +
      (if n ≤ k then a k else 0) * ω k := by
    intro k
    by_cases h : k < n
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib, gs_sum_range_ite hnm]
  ring

-- line 88 (existence proof: a reader may skip it)
lemma gs_diff_var_le (a : ℕ → ℝ) (ha : Summable fun k => a k ^ 2) {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.range m, (if n ≤ k then a k else 0) ^ 2 ≤ ∑' k, a (k + n) ^ 2 := by
  have h1 : ∑ k ∈ Finset.range m, (if n ≤ k then a k else 0) ^ 2 =
      ∑ k ∈ Finset.Ico n m, a k ^ 2 := by
    rw [Finset.sum_congr rfl (fun k _ => show (if n ≤ k then a k else 0) ^ 2 =
      (if n ≤ k then a k ^ 2 else 0) by split_ifs <;> simp), ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [h1, Finset.sum_Ico_eq_sum_range]
  have hs : Summable fun k => a (k + n) ^ 2 := (summable_nat_add_iff n).2 ha
  calc ∑ k ∈ Finset.range (m - n), a (n + k) ^ 2 = ∑ k ∈ Finset.range (m - n), a (k + n) ^ 2 := by
        simp_rw [add_comm n]
    _ ≤ ∑' k, a (k + n) ^ 2 := hs.sum_le_tsum _ (fun k _ => sq_nonneg _)

-- line 104 (existence proof: a reader may skip it)
/-- Partial sums of a Gaussian series with square-summable coefficients converge almost surely
along a (strictly increasing) subsequence. -/
theorem gs_exists_subseq (a : ℕ → ℝ) (ha : Summable fun k => a k ^ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂stdP, ∃ L, Tendsto (fun j => gsPartial a (φ j) ω) atTop (𝓝 L) := by
  set tail : ℕ → ℝ := fun n => ∑' k, a (k + n) ^ 2 with htail_def
  have htail : Tendsto tail atTop (𝓝 0) := tendsto_sum_nat_add (fun k => a k ^ 2)
  have hN : ∀ j : ℕ, ∃ N, ∀ n ≥ N, tail n ∈ Set.Iic (((1 : ℝ) / 8) ^ j) := fun j =>
    eventually_atTop.1 (htail.eventually (Iic_mem_nhds (by positivity)))
  choose N hN using hN
  set φ : ℕ → ℕ := fun j => (∑ i ∈ Finset.range (j + 1), N i) + j with hφ_def
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    simp only [hφ_def, Finset.sum_range_succ _ (j + 1)]
    omega
  have hNφ : ∀ j, N j ≤ φ j := fun j => by
    have := Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _)
      (Finset.self_mem_range_succ j)
    simp only [hφ_def]
    omega
  refine ⟨φ, hφ, ?_⟩
  set D : ℕ → (ℕ → ℝ) → ℝ := fun j ω => gsPartial a (φ (j + 1)) ω - gsPartial a (φ j) ω
    with hD_def
  set w : ℕ → ℕ → ℝ := fun j k => if φ j ≤ k then a k else 0 with hw_def
  have hlaw : ∀ j, HasLaw (D j) (gaussianReal 0
      (∑ k ∈ Finset.range (φ (j + 1)), w j k ^ 2).toNNReal) stdP := by
    intro j
    have e : D j = fun ω => ∑ k ∈ Finset.range (φ (j + 1)), w j k * ω k := by
      funext ω
      exact gs_diff_eq a (hφ.monotone (Nat.le_succ j)) ω
    rw [e]
    exact hasLaw_sum_mul (w j) (φ (j + 1))
  have hvar : ∀ j, ∑ k ∈ Finset.range (φ (j + 1)), w j k ^ 2 ≤ ((1 : ℝ) / 8) ^ j := fun j =>
    (gs_diff_var_le a ha (hφ.monotone (Nat.le_succ j))).trans (hN j (φ j) (hNφ j))
  set s : ℕ → Set (ℕ → ℝ) := fun j => {ω | ((1 : ℝ) / 2) ^ j ≤ |D j ω|} with hs_def
  have hsb : ∀ j, stdP (s j) ≤ ENNReal.ofReal (1 / 2) ^ j := by
    intro j
    refine (gs_meas_ge_le (hlaw j) (by positivity : (0 : ℝ) < (1 / 2) ^ j)).trans ?_
    rw [← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range (φ (j + 1)), w j k ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.coe_toNNReal _ hv0, div_le_iff₀ (by positivity)]
    calc ∑ k ∈ Finset.range (φ (j + 1)), w j k ^ 2 ≤ ((1 : ℝ) / 8) ^ j := hvar j
      _ = (1 / 2) ^ j * ((1 / 2) ^ j) ^ 2 := by
          rw [← pow_mul, ← pow_add, show j + j * 2 = 3 * j by ring, pow_mul]; norm_num
  have hsum : ∑' j, stdP (s j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsb)
    exact (tsum_geometric_lt_top.2 (by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
        (by norm_num))).ne
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  have hbd : ∀ᶠ j in cofinite, ‖D j ω‖ ≤ ((1 : ℝ) / 2) ^ j := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hω] with j hj
    simp only [hs_def, Set.mem_ofPred_eq, not_le] at hj
    rw [Real.norm_eq_abs]
    exact hj.le
  have hS : Summable fun j => D j ω :=
    Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one (by norm_num)
      (by norm_num)) hbd
  refine ⟨gsPartial a (φ 0) ω + ∑' j, D j ω, ?_⟩
  have htel : ∀ n, gsPartial a (φ n) ω =
      gsPartial a (φ 0) ω + ∑ j ∈ Finset.range n, D j ω := by
    intro n
    simp only [hD_def]
    rw [Finset.sum_range_sub (fun j => gsPartial a (φ j) ω)]
    ring
  rw [show (fun j => gsPartial a (φ j) ω) =
      fun n => gsPartial a (φ 0) ω + ∑ j ∈ Finset.range n, D j ω from funext htel]
  exact tendsto_const_nhds.add hS.hasSum.tendsto_sum_nat

-- line 178 (existence proof: a reader may skip it)
/-- The Gaussian series process for coefficient sequences in `ℓ²`: every finite linear
combination is a centered Gaussian with the Gram variance. -/
theorem gs_process (T : Type*) (a : T → ℕ → ℝ) (ha : ∀ t, Summable fun k => a t k ^ 2) :
    ∃ X : T → (ℕ → ℝ) → ℝ, (∀ t, Measurable (X t)) ∧
      ∀ {ι : Type} [Fintype ι] (τ : ι → T) (c : ι → ℝ),
        HasLaw (fun ω => ∑ i, c i * X (τ i) ω)
          (gaussianReal 0
            (∑ i, ∑ i', c i * c i' * ∑' k, a (τ i) k * a (τ i') k).toNNReal) stdP := by
  choose φ hφ hconv using fun t => gs_exists_subseq (a t) (ha t)
  set X : T → (ℕ → ℝ) → ℝ := fun t ω => limUnder atTop (fun j => gsPartial (a t) (φ t j) ω)
    with hX_def
  have hXm : ∀ t, Measurable (X t) := fun t =>
    (StronglyMeasurable.limUnder (fun j => (measurable_gsPartial (a t) (φ t j)).stronglyMeasurable)
      ).measurable
  have hXlim : ∀ t, ∀ᵐ ω ∂stdP,
      Tendsto (fun j => gsPartial (a t) (φ t j) ω) atTop (𝓝 (X t ω)) := by
    intro t
    filter_upwards [hconv t] with ω hω
    exact tendsto_nhds_limUnder hω
  refine ⟨X, hXm, ?_⟩
  intro ι _ τ c
  classical
  set M : ℕ → ℕ := fun j => ∑ i, φ (τ i) j with hM_def
  have hMle : ∀ i j, φ (τ i) j ≤ M j := fun i j =>
    Finset.single_le_sum (f := fun i => φ (τ i) j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set A : ι → ℕ → ℕ → ℝ := fun i j k => if k < φ (τ i) j then a (τ i) k else 0 with hA_def
  set w : ℕ → ℕ → ℝ := fun j k => ∑ i, c i * A i j k with hw_def
  set Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω => ∑ k ∈ Finset.range (M j), w j k * ω k with hY_def
  have hYeq : ∀ j ω, Y j ω = ∑ i, c i * gsPartial (a (τ i)) (φ (τ i) j) ω := by
    intro j ω
    simp only [hY_def, hw_def, Finset.sum_mul, gsPartial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← gs_sum_range_ite (hMle i j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hA_def]
    split_ifs <;> ring
  have hVeq : ∀ j, ∑ k ∈ Finset.range (M j), w j k ^ 2 =
      ∑ i, ∑ i', c i * c i' *
        ∑ k ∈ Finset.range (min (φ (τ i) j) (φ (τ i') j)), a (τ i) k * a (τ i') k := by
    intro j
    simp only [hw_def, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum, ← gs_sum_range_ite (le_trans (min_le_left _ _) (hMle i j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hA_def]
    rw [mul_mul_mul_comm, gs_ite_mul_ite]
    split_ifs <;> ring
  have hlaw : ∀ j, HasLaw (Y j) (gaussianReal 0
      (∑ k ∈ Finset.range (M j), w j k ^ 2).toNNReal) stdP := fun j =>
    hasLaw_sum_mul (w j) (M j)
  refine hasLaw_gaussianReal_of_tendsto hlaw ?_ ?_
  · have hall : ∀ᵐ ω ∂stdP, ∀ i, Tendsto (fun j => gsPartial (a (τ i)) (φ (τ i) j) ω) atTop
        (𝓝 (X (τ i) ω)) := ae_all_iff.2 fun i => hXlim (τ i)
    filter_upwards [hall] with ω hω
    simp_rw [hYeq]
    exact tendsto_finsetSum _ fun i _ => (hω i).const_mul (c i)
  · simp_rw [hVeq]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ => ?_
    refine Tendsto.const_mul _ ?_
    have hs := (gs_summable_mul (ha (τ i)) (ha (τ i'))).hasSum.tendsto_sum_nat
    refine hs.comp (tendsto_atTop_mono (fun j => le_min ((hφ (τ i)).id_le j)
      ((hφ (τ i')).id_le j)) tendsto_id)

-- line 247 (existence proof: a reader may skip it)
lemma gs_countable_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] {ι : Type*} {e : ι → E} (he : Orthonormal ℝ e) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (e i) (1 / 2))
    (fun i j hij => ?_) (fun _ => Metric.isOpen_ball)
    (fun i => ⟨e i, Metric.mem_ball_self (by norm_num)⟩)
  refine Metric.ball_disjoint_ball ?_
  have h2 : dist (e i) (e j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq_real, he.1 i, he.1 j, he.2 hij]
    ring
  nlinarith [dist_nonneg (x := e i) (y := e j)]

-- line 259 (existence proof: a reader may skip it)
lemma gs_extend_mul {α : Type*} {e : α → ℕ} (he : Function.Injective e) (f g : α → ℝ) (k : ℕ) :
    Function.extend e f 0 k * Function.extend e g 0 k = Function.extend e (f * g) 0 k := by
  by_cases h : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := h
    simp [he.extend_apply]
  · simp [Function.extend_apply' _ _ _ h]

-- line 266 (existence proof: a reader may skip it)
/-- **Gaussian process from a Gram representation.** For any family of vectors `v : T → E` in a
separable real Hilbert space, there are random variables `X t` on `(ℕ → ℝ, stdP)` all of whose
finite linear combinations `Σ cᵢ X (τ i)` are centered Gaussians of variance
`‖Σ cᵢ v (τ i)‖²`. -/
theorem gs_process_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] (T : Type*) (v : T → E) :
    ∃ X : T → (ℕ → ℝ) → ℝ, (∀ t, Measurable (X t)) ∧
      ∀ {ι : Type} [Fintype ι] (τ : ι → T) (c : ι → ℝ),
        HasLaw (fun ω => ∑ i, c i * X (τ i) ω)
          (gaussianReal 0 (‖∑ i, c i • v (τ i)‖ ^ 2).toNNReal) stdP := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  have : Countable w := gs_countable_of_orthonormal b.orthonormal
  obtain ⟨e, he⟩ := Countable.exists_injective_nat w
  set a : T → ℕ → ℝ := fun t => Function.extend e (fun i => ⟪v t, b i⟫) 0 with ha_def
  have hprod : ∀ s t, HasSum (fun k => a s k * a t k) ⟪v s, v t⟫ := by
    intro s t
    have h1 : (fun k => a s k * a t k) =
        Function.extend e ((fun i => ⟪v s, b i⟫) * fun i => ⟪v t, b i⟫) 0 := by
      funext k
      exact gs_extend_mul he _ _ k
    rw [h1, hasSum_extend_zero he]
    have h2 := b.hasSum_inner_mul_inner (v s) (v t)
    have e : ((fun i => ⟪v s, b i⟫) * fun i => ⟪v t, b i⟫) =
        fun i => ⟪v s, b i⟫ * ⟪b i, v t⟫ := by
      funext i
      simp only [Pi.mul_apply]
      rw [real_inner_comm (b i) (v t)]
    rw [e]
    exact h2
  have hsq : ∀ t, Summable fun k => a t k ^ 2 := fun t => by
    simp_rw [sq]; exact (hprod t t).summable
  obtain ⟨X, hXm, hX⟩ := gs_process T a hsq
  refine ⟨X, hXm, fun τ c => ?_⟩
  have key : ‖∑ i, c i • v (τ i)‖ ^ 2 =
      ∑ i, ∑ i', c i * c i' * ∑' k, a (τ i) k * a (τ i') k := by
    simp_rw [fun s t => (hprod s t).tsum_eq]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  rw [key]
  exact hX τ c

-- line 314 (existence proof: a reader may skip it)
/-- Covariance from Gaussian laws of `A`, `B`, `A + B`, by polarization. -/
lemma gs_cov_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B : Ω → ℝ} {u w : E}
    (hA : HasLaw A (gaussianReal 0 (‖u‖ ^ 2).toNNReal) P)
    (hB : HasLaw B (gaussianReal 0 (‖w‖ ^ 2).toNNReal) P)
    (hAB : HasLaw (fun ω => A ω + B ω) (gaussianReal 0 (‖u + w‖ ^ 2).toNNReal) P) :
    cov[A, B; P] = ⟪u, w⟫ := by
  have hvA : Var[A; P] = ‖u‖ ^ 2 := by
    rw [hA.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  have hvB : Var[B; P] = ‖w‖ ^ 2 := by
    rw [hB.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  have hvAB : Var[A + B; P] = ‖u + w‖ ^ 2 := by
    rw [show A + B = fun ω => A ω + B ω from rfl, hAB.variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (sq_nonneg _)]
  have h := variance_add hA.hasGaussianLaw.memLp_two hB.hasGaussianLaw.memLp_two
  rw [hvA, hvB, hvAB, norm_add_sq_real] at h
  linarith

-- line 332 (existence proof: a reader may skip it)
/-- A family all of whose finite linear combinations are centered Gaussians is a Gaussian
process. -/
lemma gs_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Type*}
    {Y : T → Ω → ℝ} (hmeas : ∀ t, AEMeasurable (Y t) P)
    (h : ∀ (I : Finset T) (c : I → ℝ), ∃ v : NNReal,
      HasLaw (fun ω => ∑ i, c i * Y i ω) (gaussianReal 0 v) P) :
    IsGaussianProcess Y P :=
  ⟨fun I => hasGaussianLaw_pi_of_forall_hasLaw (fun i => hmeas i) (h I)⟩

end QuantumZipper.GFFExist

end

end

/-! ### From `QuantumZipper/Proofs/GFF/Existence.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ENNReal

namespace QuantumZipper

namespace GFFExist

open LQGDimension.ExistAsm

-- line 44
instance instFactNeENNRealOfNatTop_quantumZipper : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

end GFFExist

open GFFExist LQGDimension.ExistAsm

end QuantumZipper

end

end

/-! ### From `QuantumZipper/Statements/Thm11.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

/-! ### From `QuantumZipper/Proofs/Probability/BMMoments.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace QuantumZipper

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

-- line 128
/-- The `n`-th absolute moment of the standard Gaussian `gaussianReal 0 1`. This is the explicit
constant `C n` used in `integral_abs_pow_le` and `integral_integral_abs_pow_le`. -/
def gaussianAbsMoment (n : ℕ) : ℝ := ∫ x, |x| ^ n ∂ (gaussianReal 0 1)

-- line 132 (existence proof: a reader may skip it)
theorem gaussianAbsMoment_nonneg (n : ℕ) : 0 ≤ gaussianAbsMoment n :=
  integral_nonneg fun x => pow_nonneg (abs_nonneg x) n

end QuantumZipper

end

end

/-! ### From `QuantumZipper/Proofs/GFF/CircleContinuity.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace QuantumZipper
namespace CircleCont

-- line 36
/-- The level-`j` dyadic lattice point with integer coordinates `(a, b)`. -/
def lpt (j : ℕ) (a b : ℤ) : ℂ := ⟨(a : ℝ) / 2 ^ j, (b : ℝ) / 2 ^ j⟩

-- line 39 (existence proof: a reader may skip it)
theorem dyadicRoundC_eq_lpt (j : ℕ) (z : ℂ) :
    dyadicRoundC j z = lpt j ⌊(2 : ℝ) ^ j * z.re⌋ ⌊(2 : ℝ) ^ j * z.im⌋ := rfl

-- line 42
/-- The chaining ratio. -/
def θc : ℝ := 7 / 8

-- line 45 (existence proof: a reader may skip it)
theorem θc_pos : 0 < θc := by norm_num [θc]

-- line 47 (existence proof: a reader may skip it)
theorem θc_lt_one : θc < 1 := by norm_num [θc]

-- line 49
/-- The box `[−R, R] × [0, R]`. -/
def boxR (R : ℕ) : Set ℂ := {z | |z.re| ≤ R ∧ 0 ≤ z.im ∧ z.im ≤ R}

-- line 52
/-- Lattice indices of level `j` inside `boxR R`. -/
def InRange (R j : ℕ) (a b : ℤ) : Prop :=
  -((R : ℤ) * 2 ^ j) ≤ a ∧ a ≤ (R : ℤ) * 2 ^ j ∧ 0 ≤ b ∧ b ≤ (R : ℤ) * 2 ^ j

-- line 56
/-- All adjacent increments of `f` at level `j` based in `boxR R` are at most `θ^j`. -/
def GoodLevel (f : ℂ → ℝ) (R j : ℕ) : Prop :=
  ∀ a b : ℤ, InRange R j a b →
    |f (lpt j (a + 1) b) - f (lpt j a b)| ≤ θc ^ j ∧
      |f (lpt j a (b + 1)) - f (lpt j a b)| ≤ θc ^ j

variable {f : ℂ → ℝ} {R : ℕ}

-- line 64 (existence proof: a reader may skip it)
theorem step_re {j : ℕ} (hg : GoodLevel f R j) {a a' b : ℤ} (ha : InRange R j a b)
    (ha' : InRange R j a' b) (h1 : |a - a'| ≤ 1) :
    |f (lpt j a' b) - f (lpt j a b)| ≤ θc ^ j := by
  rw [abs_le] at h1
  rcases (show a' = a + 1 ∨ a' = a ∨ a = a' + 1 by omega) with h | h | h
  · subst h; exact (hg a b ha).1
  · subst h; simp [pow_nonneg θc_pos.le]
  · subst h; rw [abs_sub_comm]; exact (hg a' b ha').1

-- line 73 (existence proof: a reader may skip it)
theorem step_im {j : ℕ} (hg : GoodLevel f R j) {a b b' : ℤ} (hb : InRange R j a b)
    (hb' : InRange R j a b') (h1 : |b - b'| ≤ 1) :
    |f (lpt j a b') - f (lpt j a b)| ≤ θc ^ j := by
  rw [abs_le] at h1
  rcases (show b' = b + 1 ∨ b' = b ∨ b = b' + 1 by omega) with h | h | h
  · subst h; exact (hg a b hb).2
  · subst h; simp [pow_nonneg θc_pos.le]
  · subst h; rw [abs_sub_comm]; exact (hg a b' hb').2

-- line 82 (existence proof: a reader may skip it)
theorem near {j : ℕ} (hg : GoodLevel f R j) {a b a' b' : ℤ} (h : InRange R j a b)
    (h' : InRange R j a' b') (ha : |a - a'| ≤ 1) (hb : |b - b'| ≤ 1) :
    |f (lpt j a' b') - f (lpt j a b)| ≤ 2 * θc ^ j := by
  have hm : InRange R j a' b := ⟨h'.1, h'.2.1, h.2.2.1, h.2.2.2⟩
  have e1 := step_re hg h hm ha
  have e2 := step_im hg hm h' hb
  calc |f (lpt j a' b') - f (lpt j a b)|
      = |(f (lpt j a' b') - f (lpt j a' b)) + (f (lpt j a' b) - f (lpt j a b))| := by
        congr 1; ring
    _ ≤ |f (lpt j a' b') - f (lpt j a' b)| + |f (lpt j a' b) - f (lpt j a b)| :=
        abs_add_le _ _
    _ ≤ 2 * θc ^ j := by linarith

-- line 95 (existence proof: a reader may skip it)
theorem inRange_floor {z : ℂ} (hz : z ∈ boxR R) (j : ℕ) :
    InRange R j ⌊(2 : ℝ) ^ j * z.re⌋ ⌊(2 : ℝ) ^ j * z.im⌋ := by
  obtain ⟨hre, him0, him⟩ := hz
  rw [abs_le] at hre
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  refine ⟨Int.le_floor.2 ?_, ?_, Int.le_floor.2 ?_, ?_⟩
  · push_cast; nlinarith
  · have : ⌊(2 : ℝ) ^ j * z.re⌋ ≤ ⌊(((R : ℤ) * 2 ^ j : ℤ) : ℝ)⌋ :=
      Int.floor_mono (by push_cast; nlinarith)
    rwa [Int.floor_intCast] at this
  · push_cast; exact mul_nonneg hp.le him0
  · have : ⌊(2 : ℝ) ^ j * z.im⌋ ≤ ⌊(((R : ℤ) * 2 ^ j : ℤ) : ℝ)⌋ :=
      Int.floor_mono (by push_cast; nlinarith)
    rwa [Int.floor_intCast] at this

-- line 110 (existence proof: a reader may skip it)
theorem lpt_succ (j : ℕ) (a b : ℤ) : lpt j a b = lpt (j + 1) (2 * a) (2 * b) := by
  rw [Complex.ext_iff]
  simp only [lpt]
  push_cast
  rw [pow_succ, mul_comm ((2 : ℝ) ^ j) 2, mul_div_mul_left _ _ two_ne_zero,
    mul_div_mul_left _ _ two_ne_zero]
  exact ⟨rfl, rfl⟩

-- line 118 (existence proof: a reader may skip it)
theorem floor_succ_bounds (j : ℕ) (x : ℝ) :
    2 * ⌊(2 : ℝ) ^ j * x⌋ ≤ ⌊(2 : ℝ) ^ (j + 1) * x⌋ ∧
      ⌊(2 : ℝ) ^ (j + 1) * x⌋ ≤ 2 * ⌊(2 : ℝ) ^ j * x⌋ + 1 := by
  have e : (2 : ℝ) ^ (j + 1) * x = 2 * ((2 : ℝ) ^ j * x) := by ring
  rw [e]
  set y := (2 : ℝ) ^ j * x
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  constructor
  · apply Int.le_floor.2; push_cast; linarith
  · have : ⌊2 * y⌋ < 2 * ⌊y⌋ + 2 := by
      apply Int.floor_lt.2; push_cast; linarith
    omega

-- line 132 (existence proof: a reader may skip it)
theorem abs_floor_sub_le_one {x y : ℝ} (h : |x - y| < 1) : |⌊x⌋ - ⌊y⌋| ≤ 1 := by
  rw [abs_lt] at h
  have h1 : ⌊x⌋ < ⌊y⌋ + 2 :=
    Int.floor_lt.2 (by push_cast; linarith [Int.lt_floor_add_one y])
  have h2 : ⌊y⌋ < ⌊x⌋ + 2 :=
    Int.floor_lt.2 (by push_cast; linarith [Int.lt_floor_add_one x])
  rw [abs_le]; constructor <;> omega

-- line 140 (existence proof: a reader may skip it)
theorem consec {z : ℂ} (hz : z ∈ boxR R) {j : ℕ} (hg : GoodLevel f R (j + 1)) :
    |f (dyadicRoundC (j + 1) z) - f (dyadicRoundC j z)| ≤ 2 * θc ^ (j + 1) := by
  rw [dyadicRoundC_eq_lpt, dyadicRoundC_eq_lpt j, lpt_succ j]
  have h0 := inRange_floor hz j
  have h1 := inRange_floor hz (j + 1)
  obtain ⟨a1, a2⟩ := floor_succ_bounds j z.re
  obtain ⟨b1, b2⟩ := floor_succ_bounds j z.im
  refine near hg ?_ h1 ?_ ?_
  · have e : ((R : ℤ) * 2 ^ (j + 1)) = 2 * ((R : ℤ) * 2 ^ j) := by ring
    unfold InRange at h0 ⊢
    rw [e]
    generalize (R : ℤ) * 2 ^ j = A at h0 ⊢
    obtain ⟨c1, c2, c3, c4⟩ := h0
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

-- line 157 (existence proof: a reader may skip it)
theorem telescope {z : ℂ} (hz : z ∈ boxR R) {N : ℕ} (hg : ∀ j ≥ N, GoodLevel f R j)
    {n : ℕ} (hn : N ≤ n) (i : ℕ) :
    |f (dyadicRoundC (n + i) z) - f (dyadicRoundC n z)| ≤ 16 * θc ^ n * (1 - θc ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hc := consec (f := f) hz (j := n + i) (hg _ (by omega))
    have hθ : 0 ≤ θc ^ n * θc ^ i := mul_nonneg (pow_nonneg θc_pos.le _) (pow_nonneg θc_pos.le _)
    have h18 : 0 ≤ 16 - 18 * θc := by norm_num [θc]
    calc |f (dyadicRoundC (n + (i + 1)) z) - f (dyadicRoundC n z)|
        ≤ |f (dyadicRoundC (n + i + 1) z) - f (dyadicRoundC (n + i) z)| +
          |f (dyadicRoundC (n + i) z) - f (dyadicRoundC n z)| := by
          rw [← add_assoc]; exact abs_sub_le _ _ _
      _ ≤ 2 * θc ^ (n + i + 1) + 16 * θc ^ n * (1 - θc ^ i) := add_le_add hc ih
      _ ≤ 16 * θc ^ n * (1 - θc ^ (i + 1)) := by
          rw [show θc ^ (n + i + 1) = θc ^ n * θc ^ i * θc by ring,
            show θc ^ (i + 1) = θc ^ i * θc by ring]
          nlinarith [mul_nonneg hθ h18]

-- line 176 (existence proof: a reader may skip it)
theorem telescope' {z : ℂ} (hz : z ∈ boxR R) {N : ℕ} (hg : ∀ j ≥ N, GoodLevel f R j)
    {n M : ℕ} (hn : N ≤ n) (hM : n ≤ M) :
    |f (dyadicRoundC M z) - f (dyadicRoundC n z)| ≤ 16 * θc ^ n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hM
  have h := telescope hz hg hn i
  have : 0 ≤ θc ^ n * θc ^ i := mul_nonneg (pow_nonneg θc_pos.le _) (pow_nonneg θc_pos.le _)
  nlinarith

-- line 184 (existence proof: a reader may skip it)
theorem abs_floor_sub_of_lt {x y : ℝ} {n : ℕ} (h : |x - y| < 1 / 2 ^ n) :
    |⌊(2 : ℝ) ^ n * x⌋ - ⌊(2 : ℝ) ^ n * y⌋| ≤ 1 := by
  apply abs_floor_sub_le_one
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  calc (2 : ℝ) ^ n * |x - y| < 2 ^ n * (1 / 2 ^ n) := mul_lt_mul_of_pos_left h hp
    _ = 1 := by field_simp

-- line 192 (existence proof: a reader may skip it)
theorem level_mod {z w : ℂ} (hz : z ∈ boxR R) (hw : w ∈ boxR R) {N : ℕ}
    (hg : ∀ j ≥ N, GoodLevel f R j) {n : ℕ} (hn : N ≤ n)
    (hre : |z.re - w.re| < 1 / 2 ^ n) (him : |z.im - w.im| < 1 / 2 ^ n) {M : ℕ}
    (hM : n ≤ M) :
    |f (dyadicRoundC M z) - f (dyadicRoundC M w)| ≤ 34 * θc ^ n := by
  have h1 := telescope' hz hg hn hM
  have h2 := telescope' hw hg hn hM
  have h3 : |f (dyadicRoundC n w) - f (dyadicRoundC n z)| ≤ 2 * θc ^ n := by
    rw [dyadicRoundC_eq_lpt, dyadicRoundC_eq_lpt]
    exact near (hg n hn) (inRange_floor hz n) (inRange_floor hw n)
      (abs_floor_sub_of_lt hre) (abs_floor_sub_of_lt him)
  rw [abs_sub_comm] at h2 h3
  have h4 := abs_add_three (f (dyadicRoundC M z) - f (dyadicRoundC n z))
    (f (dyadicRoundC n z) - f (dyadicRoundC n w)) (f (dyadicRoundC n w) - f (dyadicRoundC M w))
  have e : f (dyadicRoundC M z) - f (dyadicRoundC n z) +
      (f (dyadicRoundC n z) - f (dyadicRoundC n w)) +
      (f (dyadicRoundC n w) - f (dyadicRoundC M w)) =
      f (dyadicRoundC M z) - f (dyadicRoundC M w) := by ring
  rw [e] at h4
  linarith

-- line 213 (existence proof: a reader may skip it)
theorem tendsto_of_good {z : ℂ} (hz : z ∈ boxR R) {N : ℕ} (hg : ∀ j ≥ N, GoodLevel f R j) :
    Tendsto (fun M => f (dyadicRoundC M z)) atTop
      (𝓝 (limUnder atTop fun M => f (dyadicRoundC M z))) := by
  apply CauchySeq.tendsto_limUnder
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨n, hn1, hn2⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one θc_pos.le θc_lt_one).eventually
    (gt_mem_nhds (show 0 < ε / 32 by positivity))).and (eventually_ge_atTop N)).exists
  refine ⟨n, fun M hM => ?_⟩
  rw [Real.dist_eq]
  have := telescope' hz hg hn2 hM
  linarith

-- line 226 (existence proof: a reader may skip it)
theorem exists_boxR {z : ℂ} (hz : z ∈ Hbar) : ∃ R : ℕ, z ∈ boxR R := by
  obtain ⟨R, hR⟩ := exists_nat_ge (max |z.re| z.im)
  exact ⟨R, (le_max_left _ _).trans hR, hz, (le_max_right _ _).trans hR⟩

-- line 230 (existence proof: a reader may skip it)
theorem continuousOn_of_good (hg : ∀ R : ℕ, ∃ N, ∀ j ≥ N, GoodLevel f R j) :
    ContinuousOn (fun z => limUnder atTop fun M => f (dyadicRoundC M z)) Hbar := by
  intro z hz
  obtain ⟨R, hR⟩ := exists_nat_ge (max (|z.re| + 1) (z.im + 1))
  have hR1 : |z.re| + 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : z.im + 1 ≤ R := (le_max_right _ _).trans hR
  obtain ⟨N, hN⟩ := hg R
  have hzb : z ∈ boxR R := ⟨by linarith, hz, by linarith⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨n, hn1, hn2⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one θc_pos.le θc_lt_one).eventually
    (gt_mem_nhds (show 0 < ε / 34 by positivity))).and (eventually_ge_atTop N)).exists
  refine ⟨min 1 (1 / 2 ^ n), by positivity, fun {w} hw hwz => ?_⟩
  rw [dist_eq_norm] at hwz
  have hre : |w.re - z.re| < 1 / 2 ^ n := lt_of_le_of_lt
    (by simpa using Complex.abs_re_le_norm (w - z)) (lt_of_lt_of_le hwz (min_le_right _ _))
  have him : |w.im - z.im| < 1 / 2 ^ n := lt_of_le_of_lt
    (by simpa using Complex.abs_im_le_norm (w - z)) (lt_of_lt_of_le hwz (min_le_right _ _))
  have hre1 : |w.re - z.re| < 1 := lt_of_le_of_lt
    (by simpa using Complex.abs_re_le_norm (w - z)) (lt_of_lt_of_le hwz (min_le_left _ _))
  have him1 : |w.im - z.im| < 1 := lt_of_le_of_lt
    (by simpa using Complex.abs_im_le_norm (w - z)) (lt_of_lt_of_le hwz (min_le_left _ _))
  have hwb : w ∈ boxR R := by
    refine ⟨?_, hw, ?_⟩
    · have := abs_sub_abs_le_abs_sub w.re z.re; linarith
    · rw [abs_lt] at him1; linarith
  have htz := tendsto_of_good hzb hN
  have htw := tendsto_of_good hwb hN
  have hle : |(limUnder atTop fun M => f (dyadicRoundC M w)) -
      limUnder atTop fun M => f (dyadicRoundC M z)| ≤ 34 * θc ^ n :=
    le_of_tendsto ((htw.sub htz).abs)
      (eventually_atTop.2 ⟨n, fun M hM => level_mod hwb hzb hN hn2 hre him hM⟩)
  rw [Real.dist_eq]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- line 269 (existence proof: a reader may skip it)
theorem meas_gt_le_of_moment {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {B t : ℝ} (ht : 0 < t)
    (hmom : ∫⁻ ω, ENNReal.ofReal (|U ω - V ω| ^ 8) ∂P ≤ ENNReal.ofReal B) :
    P {ω | t < |U ω - V ω|} ≤ ENNReal.ofReal (B / t ^ 8) := by
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (|U ω - V ω| ^ 8)) P :=
    ((continuous_abs.measurable.comp_aemeasurable (hU.sub hV)).pow_const 8).ennreal_ofReal
  have hm := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (t ^ 8))
  have hsub : {ω | t < |U ω - V ω|} ⊆
      {ω | ENNReal.ofReal (t ^ 8) ≤ ENNReal.ofReal (|U ω - V ω| ^ 8)} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le (le_of_lt hω) 8)
  have hpos : ENNReal.ofReal (t ^ 8) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  calc P {ω | t < |U ω - V ω|}
      ≤ P {ω | ENNReal.ofReal (t ^ 8) ≤ ENNReal.ofReal (|U ω - V ω| ^ 8)} := measure_mono hsub
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal (t ^ 8) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hm.trans hmom
    _ = ENNReal.ofReal (B / t ^ 8) := (ENNReal.ofReal_div_of_pos (by positivity)).symm

-- line 288
/-- Per-level ratio `(1/2)⁴ / θ⁸`. -/
def r1 : ℝ := (1 / 2) ^ 4 / θc ^ 8

-- line 291
/-- Geometric ratio of the level-`j` failure probabilities. -/
def qc : ℝ := 4 * r1

-- line 294 (existence proof: a reader may skip it)
theorem r1_pos : 0 < r1 := by norm_num [r1, θc]

-- line 296 (existence proof: a reader may skip it)
theorem qc_pos : 0 < qc := by norm_num [qc, r1, θc]

-- line 298 (existence proof: a reader may skip it)
theorem qc_lt_one : qc < 1 := by norm_num [qc, r1, θc]

-- line 300 (existence proof: a reader may skip it)
theorem r1_le_qc : r1 ≤ qc := by norm_num [qc, r1, θc]

-- line 302 (existence proof: a reader may skip it)
theorem pow_ratio_eq (j : ℕ) : (1 / 2 ^ j : ℝ) ^ 4 / (θc ^ j) ^ 8 = r1 ^ j := by
  rw [r1, ← one_div_pow, ← pow_mul, ← pow_mul, mul_comm j 4, mul_comm j 8, pow_mul, pow_mul,
    ← div_pow]

-- line 306 (existence proof: a reader may skip it)
theorem norm_lpt_sub_re (j : ℕ) (a b : ℤ) : ‖lpt j (a + 1) b - lpt j a b‖ = 1 / 2 ^ j := by
  have : lpt j (a + 1) b - lpt j a b = ((1 / 2 ^ j : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [lpt, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;>
      push_cast <;> ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

-- line 313 (existence proof: a reader may skip it)
theorem norm_lpt_sub_im (j : ℕ) (a b : ℤ) : ‖lpt j a (b + 1) - lpt j a b‖ = 1 / 2 ^ j := by
  have : lpt j a (b + 1) - lpt j a b = ((1 / 2 ^ j : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp only [lpt, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;>
      push_cast <;> ring
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

-- line 321 (existence proof: a reader may skip it)
theorem lpt_mem_Hbar {j : ℕ} {a b : ℤ} (hb : 0 ≤ b) : lpt j a b ∈ Hbar :=
  show 0 ≤ (b : ℝ) / 2 ^ j from div_nonneg (by exact_mod_cast hb) (by positivity)

variable (Z : ℂ → Ω → ℝ)

-- line 326
/-- The eighth-moment Kolmogorov hypothesis on `Hbar`. -/
def MomentBound (P : Measure Ω) (K : ℝ) : Prop :=
  ∀ z ∈ Hbar, ∀ w ∈ Hbar,
    ∫⁻ ω, ENNReal.ofReal (|Z z ω - Z w ω| ^ 8) ∂P ≤ ENNReal.ofReal (K * ‖z - w‖ ^ 4)

-- line 331
/-- The event that level `j` is bad on `boxR R`. -/
def badSet (R j : ℕ) : Set Ω := {ω | ¬ GoodLevel (fun z => Z z ω) R j}

variable {Z}

-- line 336 (existence proof: a reader may skip it)
theorem meas_adjacent_le (hZ : ∀ z, AEMeasurable (Z z) P) {K : ℝ} (hmom : MomentBound Z P K)
    {z w : ℂ} (hz : z ∈ Hbar) (hw : w ∈ Hbar) {j : ℕ} (hzw : ‖z - w‖ = 1 / 2 ^ j) :
    P {ω | θc ^ j < |Z z ω - Z w ω|} ≤ ENNReal.ofReal (K * r1 ^ j) := by
  refine (meas_gt_le_of_moment (hZ z) (hZ w) (pow_pos θc_pos j) (hmom z hz w hw)).trans ?_
  rw [hzw, mul_div_assoc, pow_ratio_eq]

-- line 342 (existence proof: a reader may skip it)
theorem measure_badSet_le (hZ : ∀ z, AEMeasurable (Z z) P) {K : ℝ} (hK : 0 ≤ K)
    (hmom : MomentBound Z P K) (R j : ℕ) :
    P (badSet Z R j) ≤ ENNReal.ofReal (2 * ((2 * R + 1) * (R + 1)) * K * qc ^ j) := by
  set A : ℤ := (R : ℤ) * 2 ^ j with hA
  have hA0 : 0 ≤ A := by positivity
  set S := Finset.Icc (-A) A ×ˢ Finset.Icc 0 A with hS
  set E : ℤ × ℤ → Set Ω := fun p =>
    {ω | θc ^ j < |Z (lpt j (p.1 + 1) p.2) ω - Z (lpt j p.1 p.2) ω|} ∪
      {ω | θc ^ j < |Z (lpt j p.1 (p.2 + 1)) ω - Z (lpt j p.1 p.2) ω|} with hE
  have hsub : badSet Z R j ⊆ ⋃ p ∈ S, E p := by
    intro ω hω
    simp only [badSet, GoodLevel, not_forall, Set.mem_ofPred_eq] at hω
    obtain ⟨a, b, hab, hnot⟩ := hω
    rw [Set.mem_iUnion₂]
    refine ⟨(a, b), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hab.1, hab.2.1⟩,
      Finset.mem_Icc.2 ⟨hab.2.2.1, hab.2.2.2⟩⟩, ?_⟩
    by_cases h1 : |Z (lpt j (a + 1) b) ω - Z (lpt j a b) ω| ≤ θc ^ j
    · right; exact lt_of_not_ge fun h2 => hnot ⟨h1, h2⟩
    · left; exact lt_of_not_ge h1
  have hE : ∀ p ∈ S, P (E p) ≤ ENNReal.ofReal (2 * (K * r1 ^ j)) := by
    intro p hp
    have hb : 0 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    have hb1 : 0 ≤ p.2 + 1 := by omega
    calc P (E p) ≤ P {ω | θc ^ j < |Z (lpt j (p.1 + 1) p.2) ω - Z (lpt j p.1 p.2) ω|} +
          P {ω | θc ^ j < |Z (lpt j p.1 (p.2 + 1)) ω - Z (lpt j p.1 p.2) ω|} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (K * r1 ^ j) + ENNReal.ofReal (K * r1 ^ j) :=
          add_le_add (meas_adjacent_le hZ hmom (lpt_mem_Hbar hb) (lpt_mem_Hbar hb)
            (norm_lpt_sub_re j p.1 p.2))
            (meas_adjacent_le hZ hmom (lpt_mem_Hbar hb1) (lpt_mem_Hbar hb)
              (norm_lpt_sub_im j p.1 p.2))
      _ = ENNReal.ofReal (2 * (K * r1 ^ j)) := by
          rw [two_mul, ENNReal.ofReal_add (mul_nonneg hK (pow_nonneg r1_pos.le _))
            (mul_nonneg hK (pow_nonneg r1_pos.le _))]
  have hcard : (S.card : ℝ) = (2 * R * 2 ^ j + 1) * (R * 2 ^ j + 1) := by
    rw [hS, Finset.card_product, Int.card_Icc, Int.card_Icc, Nat.cast_mul]
    have h1 : (0 : ℤ) ≤ A + 1 - -A := by omega
    have h2 : (0 : ℤ) ≤ A + 1 - 0 := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h1, ← Int.cast_natCast (A + 1 - 0).toNat,
      Int.toNat_of_nonneg h2, hA]
    push_cast; ring
  calc P (badSet Z R j) ≤ P (⋃ p ∈ S, E p) := measure_mono hsub
    _ ≤ ∑ p ∈ S, P (E p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ S, ENNReal.ofReal (2 * (K * r1 ^ j)) := Finset.sum_le_sum hE
    _ = ENNReal.ofReal ((S.card : ℝ) * (2 * (K * r1 ^ j))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * ((2 * R + 1) * (R + 1)) * K * qc ^ j) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hcard]
        have ht : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        have h4 : qc ^ j = ((2 : ℝ) ^ j) ^ 2 * r1 ^ j := by
          rw [qc, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
        rw [h4]
        have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        have hx : (2 * (R : ℝ) * 2 ^ j + 1) * ((R : ℝ) * 2 ^ j + 1) ≤
            ((2 * (R : ℝ) + 1) * ((R : ℝ) + 1)) * ((2 : ℝ) ^ j) ^ 2 := by
          have e1 : (2 * (R : ℝ) * 2 ^ j + 1 : ℝ) ≤ (2 * (R : ℝ) + 1) * 2 ^ j := by nlinarith
          have e2 : ((R : ℝ) * 2 ^ j + 1 : ℝ) ≤ ((R : ℝ) + 1) * 2 ^ j := by nlinarith
          calc (2 * (R : ℝ) * 2 ^ j + 1) * ((R : ℝ) * 2 ^ j + 1)
              ≤ ((2 * (R : ℝ) + 1) * 2 ^ j) * (((R : ℝ) + 1) * 2 ^ j) :=
                mul_le_mul e1 e2 (by positivity) (by positivity)
            _ = ((2 * (R : ℝ) + 1) * ((R : ℝ) + 1)) * ((2 : ℝ) ^ j) ^ 2 := by ring
        have hKr : 0 ≤ 2 * (K * r1 ^ j) := by
          have := pow_nonneg r1_pos.le j; positivity
        calc (2 * (R : ℝ) * 2 ^ j + 1) * ((R : ℝ) * 2 ^ j + 1) * (2 * (K * r1 ^ j))
            ≤ ((2 * (R : ℝ) + 1) * ((R : ℝ) + 1)) * ((2 : ℝ) ^ j) ^ 2 * (2 * (K * r1 ^ j)) :=
              mul_le_mul_of_nonneg_right hx hKr
          _ = 2 * ((2 * R + 1) * (R + 1)) * K * (((2 : ℝ) ^ j) ^ 2 * r1 ^ j) := by ring

-- line 412 (existence proof: a reader may skip it)
theorem tsum_geom_ne_top {c : ℝ} (hc : 0 ≤ c) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    ∑' j : ℕ, ENNReal.ofReal (c * q ^ j) ≠ ∞ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hc (pow_nonneg hq0 j))
    ((summable_geometric_of_lt_one hq0 hq).mul_left c)]
  exact ENNReal.ofReal_ne_top

-- line 418 (existence proof: a reader may skip it)
theorem ae_good (hZ : ∀ z, AEMeasurable (Z z) P) {K : ℝ} (hK : 0 ≤ K)
    (hmom : MomentBound Z P K) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∃ N, ∀ j ≥ N, GoodLevel (fun z => Z z ω) R j := by
  rw [ae_all_iff]
  intro R
  have hsum : ∑' j, P (badSet Z R j) ≠ ∞ :=
    ne_top_of_le_ne_top (tsum_geom_ne_top (by positivity) qc_pos.le qc_lt_one)
      (ENNReal.tsum_le_tsum fun j => measure_badSet_le hZ hK hmom R j)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  exact ⟨N, fun j hj => not_not.1 (hN j hj)⟩

-- line 430 (existence proof: a reader may skip it)
theorem abs_dyadicRound_sub_le (n : ℕ) (x : ℝ) : |dyadicRound n x - x| ≤ 1 / 2 ^ n := by
  unfold dyadicRound
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.floor_le ((2 : ℝ) ^ n * x)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
  rw [abs_sub_comm, abs_of_nonneg]
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]; linarith
  · rw [sub_nonneg, div_le_iff₀ hp]; linarith

-- line 439 (existence proof: a reader may skip it)
theorem dyadicRoundC_mem_Hbar {z : ℂ} (hz : z ∈ Hbar) (n : ℕ) : dyadicRoundC n z ∈ Hbar := by
  rw [dyadicRoundC_eq_lpt]
  exact lpt_mem_Hbar (Int.floor_nonneg.2 (mul_nonneg (by positivity) hz))

-- line 443 (existence proof: a reader may skip it)
theorem norm_dyadicRoundC_sub_le (n : ℕ) (z : ℂ) : ‖dyadicRoundC n z - z‖ ≤ 2 * (1 / 2 ^ n) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_dyadicRound_sub_le n z.re
  have h2 := abs_dyadicRound_sub_le n z.im
  simp only [Complex.sub_re, Complex.sub_im]
  exact (add_le_add h1 h2).trans (le_of_eq (by ring))

-- line 450 (existence proof: a reader may skip it)
theorem ae_tendsto_at (hZ : ∀ z, AEMeasurable (Z z) P) {K : ℝ} (hK : 0 ≤ K)
    (hmom : MomentBound Z P K) {z : ℂ} (hz : z ∈ Hbar) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Z (dyadicRoundC n z) ω) atTop (𝓝 (Z z ω)) := by
  have hev : ∀ n : ℕ, P {ω | θc ^ n < |Z (dyadicRoundC n z) ω - Z z ω|} ≤
      ENNReal.ofReal ((16 * K) * r1 ^ n) := by
    intro n
    have hn : ‖dyadicRoundC n z - z‖ ^ 4 ≤ (2 * (1 / 2 ^ n)) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_dyadicRoundC_sub_le n z) 4
    have hm : ∫⁻ ω, ENNReal.ofReal (|Z (dyadicRoundC n z) ω - Z z ω| ^ 8) ∂P ≤
        ENNReal.ofReal (K * (2 * (1 / 2 ^ n)) ^ 4) :=
      (hmom _ (dyadicRoundC_mem_Hbar hz n) z hz).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn hK))
    refine (meas_gt_le_of_moment (hZ _) (hZ z) (pow_pos θc_pos n) hm).trans
      (le_of_eq (congrArg ENNReal.ofReal ?_))
    rw [← pow_ratio_eq]; ring
  have hsum : ∑' n, P {ω | θc ^ n < |Z (dyadicRoundC n z) ω - Z z ω|} ≠ ∞ :=
    ne_top_of_le_ne_top (tsum_geom_ne_top (by positivity) r1_pos.le
      (r1_le_qc.trans_lt qc_lt_one)) (ENNReal.tsum_le_tsum hev)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one θc_pos.le θc_lt_one)
  filter_upwards [hω] with n hn
  simpa [Real.norm_eq_abs] using hn

-- line 475 (existence proof: a reader may skip it)
/-- **Kolmogorov continuity on `Hbar` (dyadic version).** A real process on `ℂ` whose
increments on `Hbar` satisfy `E|Z z − Z w|⁸ ≤ K ‖z − w‖⁴` has a modification that is
continuous on `Hbar` for every `ω`, and almost surely the values along the dyadic
roundings `dyadicRoundC n z` converge to it at every point of `Hbar`. -/
theorem exists_continuous_modification (hZ : ∀ z, AEMeasurable (Z z) P) {K : ℝ} (hK : 0 ≤ K)
    (hmom : MomentBound Z P K) :
    ∃ Y : ℂ → Ω → ℝ, (∀ ω, ContinuousOn (fun z => Y z ω) Hbar) ∧
      (∀ z ∈ Hbar, (fun ω => Y z ω) =ᵐ[P] Z z) ∧
      (∀ᵐ ω ∂P, ∀ z ∈ Hbar,
        Tendsto (fun n => Z (dyadicRoundC n z) ω) atTop (𝓝 (Y z ω))) := by
  classical
  refine ⟨fun z ω => if (∀ R : ℕ, ∃ N, ∀ j ≥ N, GoodLevel (fun z => Z z ω) R j) then
    limUnder atTop (fun n => Z (dyadicRoundC n z) ω) else 0, ?_, ?_, ?_⟩
  · intro ω
    by_cases h : ∀ R : ℕ, ∃ N, ∀ j ≥ N, GoodLevel (fun z => Z z ω) R j
    · simp only [if_pos h]; exact continuousOn_of_good h
    · simp only [if_neg h]; exact continuousOn_const
  · intro z hz
    filter_upwards [ae_good hZ hK hmom, ae_tendsto_at hZ hK hmom hz] with ω hG ht
    simp only [if_pos hG]
    exact ht.limUnder_eq
  · filter_upwards [ae_good hZ hK hmom] with ω hG z hz
    simp only [if_pos hG]
    obtain ⟨R, hR⟩ := exists_boxR hz
    obtain ⟨N, hN⟩ := hG R
    exact tendsto_of_good (f := fun z => Z z ω) hR hN

-- line 504 (existence proof: a reader may skip it)
theorem integrable_abs_pow8_gaussianReal (v : NNReal) :
    Integrable (fun x : ℝ => |x| ^ 8) (gaussianReal 0 v) := by
  have hmem : MemLp (fun x : ℝ => x) ((8 : ℕ) : NNReal) (gaussianReal 0 v) :=
    memLp_id_gaussianReal 8
  have hint : Integrable (fun x : ℝ => ‖x‖ ^ 8) (gaussianReal 0 v) := hmem.integrable_norm_pow'
  simpa [Real.norm_eq_abs] using hint

-- line 511 (existence proof: a reader may skip it)
theorem integral_abs_pow8_gaussianReal (v : NNReal) :
    ∫ x, |x| ^ 8 ∂(gaussianReal 0 v) = (v : ℝ) ^ 4 * gaussianAbsMoment 8 := by
  have hv0 : (0 : ℝ) ≤ v := v.coe_nonneg
  have hcsq : Real.sqrt (v : ℝ) ^ 2 = v := Real.sq_sqrt hv0
  have hmap : gaussianReal (0 : ℝ) v =
      (gaussianReal (0 : ℝ) 1).map (fun x => Real.sqrt v * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · apply NNReal.eq
      push_cast
      rw [hcsq]
      ring
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  have hpt : ∀ x : ℝ, |Real.sqrt v * x| ^ 8 = (v : ℝ) ^ 4 * |x| ^ 8 := by
    intro x
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      show Real.sqrt (v : ℝ) ^ 8 = (Real.sqrt (v : ℝ) ^ 2) ^ 4 by ring, hcsq]
  simp_rw [hpt]
  rw [integral_const_mul]
  rfl

-- line 533 (existence proof: a reader may skip it)
theorem lintegral_pow8_of_map_eq {U : Ω → ℝ} (hU : Measurable U) {v : NNReal}
    (hlaw : P.map U = gaussianReal 0 v) :
    ∫⁻ ω, ENNReal.ofReal (|U ω| ^ 8) ∂P =
      ENNReal.ofReal ((v : ℝ) ^ 4 * gaussianAbsMoment 8) := by
  have hi := integrable_abs_pow8_gaussianReal v
  rw [← hlaw] at hi
  rw [← integral_abs_pow8_gaussianReal, ← hlaw,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)]
  exact (lintegral_map (f := fun x : ℝ => ENNReal.ofReal (|x| ^ 8))
    (Measurable.ennreal_ofReal (by fun_prop)) hU).symm

end CircleCont
end QuantumZipper

end

end

/-! ### From `LQGMetric/Field/ZeroBoundary.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

end LQGMetric

end

end

/-! ### From `InteractingSLE/Frozen/Spec/PiecewiseConstantBoundaryData_rightLim.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 24
/-- The right limit `b(y⁺)`. -/
def PiecewiseConstantBoundaryData.rightLim (b : ℝ → ℝ) (y : ℝ) : ℝ := limUnder (𝓝[>] y) b

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/PiecewiseConstantBoundaryData_leftLim.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 24
/-- The left limit `b(y⁻)`. -/
def PiecewiseConstantBoundaryData.leftLim (b : ℝ → ℝ) (y : ℝ) : ℝ := limUnder (𝓝[<] y) b

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/PiecewiseConstantBoundaryData_jumpSet.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 26
/-- The genuine jump points of `b` (the points of `jumps` where the one-sided limits differ).
For piecewise-constant data this set depends only on `b`, not on the chosen finite set `jumps`. -/
def PiecewiseConstantBoundaryData.jumpSet (b : ℝ → ℝ) (jumps : Finset ℝ) : Finset ℝ :=
  jumps.filter fun y =>
    PiecewiseConstantBoundaryData.leftLim b y ≠ PiecewiseConstantBoundaryData.rightLim b y

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/sleLambda.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

/-! ### From `InteractingSLE/Frozen/Spec/IsMeasurableKilledDriving.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- The driving process killed at `ζ` is measurable: every generating event of
`killedDrivingSigma` is measurable. -/
def IsMeasurableKilledDriving {Ω : Type u} [mΩ : MeasurableSpace Ω] {nL nR : ℕ}
    (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) : Prop :=
  ∀ (r : ℝ≥0) (A : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ))), MeasurableSet A →
    MeasurableSet {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, fun i => VL i r ω, fun i => VR i r ω) ∈ A}

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/nullSigma.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- The σ-algebra generated by the measurable `P`-null sets. -/
@[instance_reducible]
def nullSigma {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/usualAugmentation.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 24
/-- The usual augmentation `𝓕⁺ₜ = ⋂_{s > t} σ(𝓕ₛ ∪ 𝒩)` of a filtration, `𝒩` the `P`-null sets
(Specification p. 4, "Filtrations have their usual augmentation"; §3.3, p. 73, "the usual
completion and right-continuous augmentation"). -/
def usualAugmentation {Ω : Type u} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Filtration ℝ≥0 mΩ :=
  (𝓕 ⊔ Filtration.const ℝ≥0 (nullSigma P) (MeasurableSpace.generateFrom_le fun _ hs => hs.1)).rightCont

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/killedDrivingSigma.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- The σ-algebra generated up to time `t` by the driving process `(W, V^{·,L}, V^{·,R})` killed
at its lifetime `ζ` (the process is defined only before `ζ`; ARCH-1, D2 and D5): it is generated
by the events `{r < ζ, (W_r, V^L_r, V^R_r) ∈ A}`, `r ≤ t`, `A` Borel. -/
@[instance_reducible]
def killedDrivingSigma {Ω : Type u} {nL nR : ℕ} (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom
    {E | ∃ r ≤ t, ∃ A : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)), MeasurableSet A ∧
      E = {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, fun i => VL i r ω, fun i => VR i r ω) ∈ A}}

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/killedDrivingFiltration.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 25
/-- The filtration generated by the driving process killed at `ζ`. -/
def killedDrivingFiltration {Ω : Type u} [mΩ : MeasurableSpace Ω] {nL nR : ℕ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hX : IsMeasurableKilledDriving W VL VR ζ) : Filtration ℝ≥0 mΩ where
  seq := killedDrivingSigma W VL VR ζ
  mono' _ _ hst := MeasurableSpace.generateFrom_mono
    fun _ ⟨r, hr, A, hA, hE⟩ => ⟨r, hr.trans hst, A, hA, hE⟩
  le' _ := MeasurableSpace.generateFrom_le fun _ ⟨r, _, A, hA, hE⟩ => hE ▸ hX r A hA

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/drivingFiltration.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 26
/-- `(𝓕ₜ)` of Theorem 1.1 (p. 9): the usual augmentation of the filtration generated by the
driving process. -/
def drivingFiltration {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {nL nR : ℕ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hX : IsMeasurableKilledDriving W VL VR ζ) : Filtration ℝ≥0 mΩ :=
  usualAugmentation (killedDrivingFiltration hX) P

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/forceBoundaryData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

/-! ### From `InteractingSLE/Frozen/Spec/IsBoundedHarmonicExtension.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- `u` is a bounded harmonic extension in `ℍ` of the boundary data `g` off the exceptional set
`S` (Specification p. 2: "their harmonic extension means the bounded harmonic extension in that
specified chart"; Theorem 1.1, p. 9): `u` is harmonic on `ℍ`, bounded on `ℍ`, and tends to
`g x` at every real boundary point `x ∉ S`. Only the values of `u` on `ℍ` are constrained. -/
def IsBoundedHarmonicExtension (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd u QuantumZipper.H ∧
    (∃ C : ℝ, ∀ z ∈ QuantumZipper.H, |u z| ≤ C) ∧
    ∀ x : ℝ, x ∉ S → Tendsto u (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (g x))

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/couplingMean.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- The coupling mean `𝔥_t(z) = 𝔥⁰_t(f_t(z)) − χ arg f_t′(z)` of Theorem 1.1 (p. 9), for a
driving function `w`, a time `t`, and `u = 𝔥⁰_t` the bounded harmonic extension of the time-`t`
boundary data. `f_t = QuantumZipper.fwdMap w t` is the centred Loewner map and
`arg f_t′ = Im (QuantumZipper.logDerivFwd w t)`, `logDerivFwd w t z = −∫₀ᵗ 2/f_s(z)² ds`, the
continuous branch of `log f_t′` that vanishes at `t = 0`; `χ = QuantumZipper.chiC κ`. -/
def couplingMean (κ : ℝ) (w : ℝ → ℝ) (t : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  u (QuantumZipper.fwdMap w t z) - QuantumZipper.chiC κ * (QuantumZipper.logDerivFwd w t z).im

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/loewnerGreenEnergy.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- `E_t(φ) = ∬ φ(y) G(f_t(y), f_t(z)) φ(z) dy dz`, `G(y, z) = log|y − z̄| − log|y − z|`
(Specification §3.3, p. 74–75): the variance of `(h̃⁰ ∘ f_t, φ)` for a zero-boundary GFF `h̃⁰`
on `ℍ` and `φ` supported in `ℍ \ K_t`. -/
def loewnerGreenEnergy (w : ℝ → ℝ) (t : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ y, ∫ z, φ y * QuantumZipper.greenH (QuantumZipper.fwdMap w t y)
    (QuantumZipper.fwdMap w t z) * φ z

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/hittingSigma.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 23
/-- The σ-algebra on subsets of `ℂ` generated by the hitting events `{A : A ∩ U ≠ ∅}`, `U ⊆ ℍ`
open. A relatively closed `A ⊆ ℍ` stands for the element `A ∪ ∂ℍ` of the specification's space
`Γ` of closed sets containing the boundary (p. 49); on `Γ` the Borel σ-algebra of the Hausdorff
distance (in the spherical metric for the unbounded `ℍ`) is generated by these hitting events. -/
@[instance_reducible]
def hittingSigma : MeasurableSpace (Set ℂ) :=
  MeasurableSpace.generateFrom
    {S | ∃ U : Set ℂ, IsOpen U ∧ U ⊆ QuantumZipper.H ∧ S = {A | (A ∩ U).Nonempty}}

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsHarmonicDistOn.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 24
/-- The distribution `T` on `ℍ` is harmonic on the open set `U ⊆ ℍ`: on test functions supported
in `U` it is given by a harmonic function. -/
def IsHarmonicDistOn (T : LQGMetric.DistOn upperHalfPlaneOpens) (U : Set ℂ) : Prop :=
  ∃ v : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd v U ∧
    ∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, tsupport φ ⊆ U → T φ = ∫ z, v z * φ z

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsCondZeroBoundaryGFF.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 24
/-- Conditionally on the σ-algebra `𝒢`, the random distribution `X` on `ℍ` is a zero-boundary GFF
on the random open set `U ω ⊆ ℍ`, extended by zero to `ℍ` (Lemma 3.6 (iii), p. 52), under `P`: for every
test function `φ`, `E[exp(i (X, φ)) | 𝒢] = exp(−½ ‖φ‖²_{H⁻¹(U)})` almost surely, with the dual
Dirichlet norm `QuantumZipper.zeroGFFTestCov (U ω) φ φ` (normalization `(2π)⁻¹∫∇f·∇g`). By
linearity of `X ω` this fixes all joint conditional characteristic functions. -/
def IsCondZeroBoundaryGFF {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (𝒢 : MeasurableSpace Ω) (U : Ω → Set ℂ) (X : Ω → LQGMetric.DistOn upperHalfPlaneOpens) :
    Prop :=
  ∀ φ : LQGMetric.TestOn upperHalfPlaneOpens,
    condExp 𝒢 P (fun ω => Complex.exp (Complex.I * (X ω φ : ℂ))) =ᵐ[P]
      fun ω => ((Real.exp (-(1 / 2) * QuantumZipper.zeroGFFTestCov (U ω) φ φ) : ℝ) : ℂ)

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsLocalSet.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 27
/-- **Local set** (Specification §3.2, p. 49, after [SS13]). `A` (a random relatively closed
subset of `ℍ`, standing for `A ∪ ∂ℍ`) is a local set of the random distribution `h` on `ℍ` if
`(A, h)` is a random variable and a sample with the law of `(A, h)` can be produced by first
choosing a pair `(A, h₁)`, with `h₁` a distribution on `ℍ` whose restriction to `ℍ \ A` is
harmonic, and then sampling `h₂`, a zero-boundary GFF on `ℍ \ A` (extended by zero), and setting
`h = h₁ + h₂`. -/
def IsLocalSet {Ω : Type u} [MeasurableSpace Ω] (A : Ω → Set ℂ)
    (h : Ω → LQGMetric.DistOn upperHalfPlaneOpens) (P : Measure Ω) : Prop :=
  letI : MeasurableSpace (Set ℂ) := hittingSigma
  AEMeasurable (fun ω => (A ω, h ω)) P ∧
    (∀ᵐ ω ∂P, A ω ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ A ω)) ∧
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (A' : Ω' → Set ℂ) (h₁ h₂ : Ω' → LQGMetric.DistOn upperHalfPlaneOpens),
      Measurable A' ∧ Measurable h₁ ∧ Measurable h₂ ∧
      (∀ ω', A' ω' ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ A' ω')) ∧
      (∀ᵐ ω' ∂P', IsHarmonicDistOn (h₁ ω') (QuantumZipper.H \ A' ω')) ∧
      IsCondZeroBoundaryGFF P' (MeasurableSpace.comap A' hittingSigma ⊔
          MeasurableSpace.comap h₁ inferInstance)
        (fun ω' => QuantumZipper.H \ A' ω') h₂ ∧
      P'.map (fun ω' => (A' ω', h₁ ω' + h₂ ω')) = P.map (fun ω => (A ω, h ω))

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsOptionalHullCoupling.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 33
/-- **The optional hull specification of Theorem 1.1** (Specification p. 9; named in Theorem 1.2,
p. 4, and Corollary LP11, p. 488). A coupling, on `(Ω, P)`, of an ordered integrated `SLE_κ(ρ)`
driving evolution `(𝓕, W, V^{·,L}, V^{·,R}, B, ζ)` of the force word with positions `(xL; xR)` and weights
`(ρL; ρR)` (ARCH-1; `ζ = T_*`) with a random distribution `h` on `ℍ` satisfies it when:
1. `(W, V, B, ζ)` is an integrated `SLE_κ(ρ)` evolution on `(Ω, 𝓕, P)`;
2. `h` is measurable and `h = h⁰ + 𝔥₀` with `h⁰` a zero-boundary GFF on `ℍ`; `𝔥₀ = 𝔥⁰₀` is the
   bounded harmonic extension of the time-zero data (centred positions `x^{i,q}`, `f₀ = id`);
3. for every stopping time `τ` of the usual augmentation `(𝓕ₜ)` of the filtration generated by
   the driving process with `τ < T_*` almost surely:
   * `K_τ` is a local set of `h`, and
   * conditionally on `𝓕_τ`, the restriction of `h` to `ℍ \ K_τ` has the law `𝔥_τ + h̃⁰ ∘ f_τ`,
     `h̃⁰` a fresh independent zero-boundary GFF on `ℍ`: for every test function `φ`, almost
     surely on `{supp φ ∩ K_τ = ∅}`, `E[exp(i (h, φ)) | 𝓕_τ] = exp(i (𝔥_τ, φ) − ½ E_τ(φ))`.
     Here `𝔥_τ` is built from the bounded harmonic extension `𝔥⁰_τ` of the data at the centred
     positions `V̂^{i,q}_τ = V^{i,q}_τ − W_τ`, and `E_τ(φ)` is the variance of `(h̃⁰ ∘ f_τ, φ)`.
The bounded harmonic extensions are quantified universally; they exist and are unique on `ℍ`
(`existsUnique_isBoundedHarmonicExtension_forceBoundaryData`) and only their values on `ℍ`
enter. -/
def IsOptionalHullCoupling (κ : ℝ) {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ)
    (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (h : Ω → LQGMetric.DistOn upperHalfPlaneOpens) : Prop :=
  IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ ∧ Measurable h ∧
    (∀ u₀ : ℂ → ℝ, IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR xL xR)
        (forceJumpSet xL xR) u₀ →
      LQGMetric.IsZBGFFProcess upperHalfPlaneOpens (fun φ ω => h ω φ - ∫ z, u₀ z * φ z) P) ∧
    ∃ hX : IsMeasurableKilledDriving W VL VR ζ,
      ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime (drivingFiltration P hX) τ),
        (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) →
        IsLocalSet (fun ω => QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω)
            ((τ ω).untopD 0 : ℝ≥0)) h P ∧
          ∀ u : Ω → ℂ → ℝ,
            (∀ ω, IsBoundedHarmonicExtension
                (forceBoundaryData κ ρL ρR (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                  (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
                (forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                  (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
                (u ω)) →
            ∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P,
              Disjoint (tsupport φ) (QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω)
                  ((τ ω).untopD 0 : ℝ≥0)) →
                condExp hτ.measurableSpace P
                    (fun ω' => Complex.exp (Complex.I * (h ω' φ : ℂ))) ω =
                  Complex.exp (Complex.I * ((∫ z, couplingMean κ (fun s : ℝ => W s.toNNReal ω)
                      ((τ ω).untopD 0 : ℝ≥0) (u ω) z * φ z : ℝ) : ℂ) -
                    (((1 / 2 : ℝ) * loewnerGreenEnergy (fun s : ℝ => W s.toNNReal ω)
                      ((τ ω).untopD 0 : ℝ≥0) φ : ℝ) : ℂ))

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/flowLineNL.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 25
/-- The number of left marks of the force word of the angle-`θ` flow line from `x` of a field with
boundary data `b` (Specification p. 9, Theorem 1.1; p. 10, Definition; p. 11; seed weights as in
W0a, p. 528): the seed mark `0⁻` and one mark for each genuine jump `y < x` of `b`. The whole word
is `flowLineXL`, `flowLineXR` (positions) and `flowLineRhoL`, `flowLineRhoR` (weights). -/
def flowLineNL (b : ℝ → ℝ) (jumps : Finset ℝ) (x : ℝ) : ℕ :=
  ((PiecewiseConstantBoundaryData.jumpSet b jumps).filter (· < x)).card + 1

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/flowLineNR.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 25
/-- The number of right marks of the flow-line force word (see `flowLineNL`): the seed mark `0⁺`
and one mark for each genuine jump `y > x` of `b`. -/
def flowLineNR (b : ℝ → ℝ) (jumps : Finset ℝ) (x : ℝ) : ℕ :=
  ((PiecewiseConstantBoundaryData.jumpSet b jumps).filter (x < ·)).card + 1

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/flowLineRhoL.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 29
/-- The left mark weights of the force word of the angle-`θ` flow line from `x` of the field
`h + θχ`, where `h` has boundary data `b` (see `flowLineNL`): the seed mark `0⁻` has weight
`-(b(x⁻) + θχ)/λ - 1`, and the mark at `y - x` of a genuine jump `y < x` has weight
`(b(y⁺) - b(y⁻))/λ` (`λ = sleLambda κ`, `χ = QuantumZipper.chiC κ`). With these weights the
force-word boundary data of Theorem 1.1, `-λ(1 + Σ_{i ≤ j} ρ^{i,L})` on the left, equal
`b(· + x) + θχ` off the marks. The seed mark is kept even when its weight is `0` (passive mark). -/
def flowLineRhoL (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (x θ : ℝ) :
    Fin (flowLineNL b jumps x) → ℝ :=
  Fin.cons
    (-(PiecewiseConstantBoundaryData.leftLim b x + θ * QuantumZipper.chiC κ) / sleLambda κ - 1)
    fun i =>
      let y := ((PiecewiseConstantBoundaryData.jumpSet b jumps).filter (· < x)).orderEmbOfFin rfl
        (Fin.rev i)
      (PiecewiseConstantBoundaryData.rightLim b y - PiecewiseConstantBoundaryData.leftLim b y) /
        sleLambda κ

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/flowLineRhoR.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 29
/-- The right mark weights of the force word of the angle-`θ` flow line from `x` (see
`flowLineRhoL`): the seed mark `0⁺` has weight `(b(x⁺) + θχ)/λ - 1`, and the mark at `y - x` of a
genuine jump `y > x` has weight `(b(y⁺) - b(y⁻))/λ`. With these weights the force-word boundary
data of Theorem 1.1, `λ(1 + Σ_{i ≤ j} ρ^{i,R})` on the right, equal `b(· + x) + θχ` off the marks.
The seed mark is kept even when its weight is `0` (passive mark). -/
def flowLineRhoR (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (x θ : ℝ) :
    Fin (flowLineNR b jumps x) → ℝ :=
  Fin.cons
    ((PiecewiseConstantBoundaryData.rightLim b x + θ * QuantumZipper.chiC κ) / sleLambda κ - 1)
    fun i =>
      let y := ((PiecewiseConstantBoundaryData.jumpSet b jumps).filter (x < ·)).orderEmbOfFin rfl i
      (PiecewiseConstantBoundaryData.rightLim b y - PiecewiseConstantBoundaryData.leftLim b y) /
        sleLambda κ

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/flowLineXL.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 26
/-- The left mark positions of the flow-line force word, read in the chart `z ↦ z - x`
(see `flowLineNL`): `0` (the seed mark `0⁻`), then every genuine jump `y < x` of `b`, in
decreasing order, at `y - x`. -/
def flowLineXL (b : ℝ → ℝ) (jumps : Finset ℝ) (x : ℝ) : Fin (flowLineNL b jumps x) → ℝ :=
  Fin.cons 0 fun i =>
    ((PiecewiseConstantBoundaryData.jumpSet b jumps).filter (· < x)).orderEmbOfFin rfl
      (Fin.rev i) - x

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/flowLineXR.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

-- line 26
/-- The right mark positions of the flow-line force word, read in the chart `z ↦ z - x`
(see `flowLineNL`): `0` (the seed mark `0⁺`), then every genuine jump `y > x` of `b`, in
increasing order, at `y - x`. -/
def flowLineXR (b : ℝ → ℝ) (jumps : Finset ℝ) (x : ℝ) : Fin (flowLineNR b jumps x) → ℝ :=
  Fin.cons 0 fun i =>
    ((PiecewiseConstantBoundaryData.jumpSet b jumps).filter (x < ·)).orderEmbOfFin rfl i - x

end InteractingSLE

end

end

/-! ### From `InteractingSLE/Frozen/Spec/IsFilling.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

-- line 44
/-- The observation sigma field. -/
@[instance_reducible] def observed (F : Ω → X) : MeasurableSpace Ω :=
  MeasurableSpace.comap F inferInstance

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

-- line 78
def trace (c : Curve) := c.run '' unitInterval

-- line 80
def finiteTrace (c : Curve) : Set ℂ := pt ⁻¹' c.trace

-- line 91
def map (c : Curve) (f : Sph → Sph) : Curve := ofFun (f ∘ c.run)

end Curve

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Geometry.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

-- line 26
def dilation (a : ℝ) : SphereMap := atInfinity (fun z => a * z)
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
-- line 40
def opp : Side → Side
  | left => right
  | right => left

-- line 44
def sign : Side → ℝ
  | left => -1
  | right => 1

-- line 48
def select {α : Type} (s : Side) (l r : α) := if s = left then l else r

end Side

-- line 57
def IsRegion {X : Type} [TopologicalSpace X] (U : Set X) : Prop :=
  IsOpen U ∧ IsConnected U

-- line 60
def IsComp {X : Type} [TopologicalSpace X] (A U : Set X) : Prop :=
  ∃ z ∈ A, U = connectedComponentIn A z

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

-- line 77
/-- A half-plane uniformization including the two distinguished accesses. -/
def ChordChart (f : SphereMap) (U : Region) (x y : Sph) : Prop :=
  Extended f half U ∧ f (pt 0) = x ∧ f pole = y

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Chordal.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

-- line 24
def win (U : Set ℂ) : Window := ⟨interior U, isOpen_interior⟩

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

-- line 88
abbrev energy := QuantumZipper.dirichletEnergyOn

-- line 90
def dirPair (U : Set ℂ) (f g : ℂ → ℝ) : ℝ :=
  (energy U (f + g) - energy U f - energy U g) / 2

-- line 100
def charGaussian (m v : ℝ) := Complex.exp (Complex.I * (m : ℂ) - (v : ℂ)/2)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Couplings.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

-- line 16
def SignedCoupling (q : ℝ) (w : Word) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField) : Prop :=
  IsProbabilityMeasure P ∧
  InteractingSLE.IsOptionalHullCoupling q w.xL w.xR w.ρL w.ρR P F (fun t ω => (X ω).W t)
    (fun i t ω => (X ω).toDrive.left w i t) (fun i t ω => (X ω).toDrive.right w i t)
    B (fun ω => (X ω).life) h ∧
  ∀ᵐ ω ∂P, InteractingSLE.IsGeneratingTrace (X ω).W (X ω).life (X ω).η

-- line 24
def CompletedCoupling (q : ℝ) (w : Word) (P : Measure Ω)
    (X : Ω → Stage) (h : Ω → HField) : Prop :=
  Measurable X ∧ (∃ F B, SignedCoupling q w P F X B h) ∧
    ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated

-- line 29
def IsCoupledLaw (q : ℝ) (w : Word) (μ : Measure (Stage × HField)) : Prop :=
  ∃ (e : Experiment) (X : e.space → Stage) (h : e.space → HField),
    CompletedCoupling q w e.law X h ∧ HasLawOn e.law (fun ω => (X ω, h ω)) μ

-- line 33
def coupled (q : ℝ) (w : Word) := Classical.epsilon (IsCoupledLaw q w)

-- line 35
def paired (q : ℝ) (w : Word) : Measure (Curve × HField) :=
  (coupled q w).map fun a => (a.1.path, a.2)

-- line 41
def FieldGraph (q : ℝ) (w : Word) (G : HField → Curve) : Prop :=
  Measurable G ∧ ∀ᵐ p ∂paired q w, G p.2 = p.1

-- line 44
def graphPath (q : ℝ) (w : Word) : HField → Curve := Classical.epsilon (FieldGraph q w)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Boundary.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 13
structure Steps where
-- line 14
  value : ℝ → ℝ
-- line 15
  changes : Finset ℝ

namespace Steps

-- line 23
def mean (b : Steps) :=
  Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension b.value (b.changes : Set ℝ))

-- line 26
def law (b : Steps) := gffLaw hWin b.mean

-- line 28
/-- The positions in the word are translated back to start at 0.
Pass θ = 0 after adding a height at variance four. -/
def word (b : Steps) (k x θ : ℝ) : Word :=
  ⟨List.ofFn fun i => (InteractingSLE.flowLineXL b.value b.changes x i,
    InteractingSLE.flowLineRhoL k b.value b.changes x θ i),
   List.ofFn fun i => (InteractingSLE.flowLineXR b.value b.changes x i,
    InteractingSLE.flowLineRhoR k b.value b.changes x θ i)⟩

-- line 36
def line (b : Steps) (k x θ : ℝ) (h : HField) : Curve :=
  let h' := pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h
  (graphPath k (b.word k x θ) h').map (translate x)

end Steps

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Radial.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

-- line 99
def inv (r : Radial) := radialInv r.W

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

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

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

-- line 41
def trace (a : PlaneRay) (t : ℝ) := insert 0 (a.η '' Iic t)

-- line 43
def inv (a : PlaneRay) (t : ℝ) := exteriorInverse (a.trace t) t

-- line 46
def past (a : PlaneRay) (t : ℝ) :=
  fun s => let u := min s t
           (cis (a.U u),a.X u,a.η u)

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

-- line 86
def path (a : PlaneRay) :=
  Curve.ofFun fun t => if t ≤ 0 then pt 0 else if t < 1 then
    pt (a.η (Real.log (t/(1-t)))) else pole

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
-- line 121
def wpTrace (q ρ μ : ℝ) := (wpLaw q ρ μ).map PlaneRay.path

end IGBlueprint

end

end

/-! ### From `QuantumZipper/Proofs/Probability/BMExistence.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace QuantumZipper.BMExist

open QuantumZipper.GFFExist LQGDimension.ExistAsm

-- line 34
/-- The `L²(ℝ)` vector `𝟙_{(0,t]}`. -/
def bmVec (t : ℝ≥0) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) t))
    measure_Ioc_lt_top.ne (1 : ℝ)

-- line 39 (existence proof: a reader may skip it)
theorem bmVec_inner (s t : ℝ≥0) : ⟪bmVec s, bmVec t⟫ = ((min s t : ℝ≥0) : ℝ) := by
  rw [bmVec, bmVec, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc
    measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne, Set.Ioc_inter_Ioc,
    measureReal_def, Real.volume_Ioc, sup_idem, sub_zero]
  exact (ENNReal.toReal_ofReal (le_inf s.2 t.2)).trans (NNReal.coe_min s t).symm

-- line 45 (existence proof: a reader may skip it)
theorem bmVec_norm_sub_sq (s t : ℝ≥0) :
    ‖bmVec s - bmVec t‖ ^ 2 = |(s : ℝ) - t| := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    bmVec_inner, bmVec_inner, bmVec_inner]
  rcases le_total s t with h | h
  · rw [min_eq_left h, min_self, min_self,
      abs_of_nonpos (by simpa using (NNReal.coe_le_coe.2 h) : (s : ℝ) - t ≤ 0)]
    ring
  · rw [min_eq_right h, min_self, min_self,
      abs_of_nonneg (by simpa using (NNReal.coe_le_coe.2 h) : (0 : ℝ) ≤ s - t)]
    ring

section Process

variable {X : ℝ≥0 → (ℕ → ℝ) → ℝ}
  (hX : ∀ {ι : Type} [Fintype ι] (τ : ι → ℝ≥0) (c : ι → ℝ),
    HasLaw (fun ω => ∑ i, c i * X (τ i) ω)
      (gaussianReal 0 (‖∑ i, c i • bmVec (τ i)‖ ^ 2).toNNReal) stdP)
include hX

-- line 65 (existence proof: a reader may skip it)
theorem bm_law_single (t : ℝ≥0) :
    HasLaw (X t) (gaussianReal 0 (‖bmVec t‖ ^ 2).toNNReal) stdP := by
  simpa using hX (fun _ : Fin 1 => t) (fun _ => 1)

-- line 69 (existence proof: a reader may skip it)
theorem bm_law_add (s t : ℝ≥0) :
    HasLaw (fun ω => X s ω + X t ω)
      (gaussianReal 0 (‖bmVec s + bmVec t‖ ^ 2).toNNReal) stdP := by
  simpa [Fin.sum_univ_two] using hX ![s, t] (fun _ => 1)

-- line 74 (existence proof: a reader may skip it)
theorem bm_law_sub (s t : ℝ≥0) :
    HasLaw (fun ω => X s ω - X t ω)
      (gaussianReal 0 (‖bmVec s - bmVec t‖ ^ 2).toNNReal) stdP := by
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using hX ![s, t] ![1, -1]

-- line 79 (existence proof: a reader may skip it)
theorem bm_isPreBrownian (hmeas : ∀ t, Measurable (X t)) : IsPreBrownianReal X stdP := by
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t => ?_) (fun s t hst => ?_)
  · exact gs_isGaussianProcess (fun t => (hmeas t).aemeasurable)
      (fun I c => ⟨_, hX (fun i : I => (i : ℝ≥0)) c⟩)
  · rw [(bm_law_single hX t).integral_eq, integral_id_gaussianReal]
  · rw [gs_cov_eq (bm_law_single hX s) (bm_law_single hX t) (bm_law_add hX s t), bmVec_inner,
      min_eq_left hst]

-- line 87 (existence proof: a reader may skip it)
theorem bm_momentBound (hmeas : ∀ t, Measurable (X t)) :
    CircleCont.MomentBound (fun z ω => X (Real.toNNReal z.re) ω) stdP (gaussianAbsMoment 8) := by
  intro z _ w _
  rw [CircleCont.lintegral_pow8_of_map_eq
    (U := fun ω => X (Real.toNNReal z.re) ω - X (Real.toNNReal w.re) ω)
    ((hmeas _).sub (hmeas _)) (bm_law_sub hX _ _).map_eq]
  apply ENNReal.ofReal_le_ofReal
  have hv : (((‖bmVec (Real.toNNReal z.re) - bmVec (Real.toNNReal w.re)‖ ^ 2).toNNReal : ℝ≥0) : ℝ)
      ≤ ‖z - w‖ := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), bmVec_norm_sub_sq, Real.coe_toNNReal',
      Real.coe_toNNReal']
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have h4 := pow_le_pow_left₀ (NNReal.coe_nonneg _) hv 4
  calc _ ≤ ‖z - w‖ ^ 4 * gaussianAbsMoment 8 :=
        mul_le_mul_of_nonneg_right h4 (gaussianAbsMoment_nonneg 8)
    _ = gaussianAbsMoment 8 * ‖z - w‖ ^ 4 := by ring

end Process

-- line 108 (existence proof: a reader may skip it)
/-- **Existence of Brownian motion**, on the i.i.d. Gaussian sequence space. -/
theorem exists_isBrownianReal_stdP : ∃ B : ℝ≥0 → (ℕ → ℝ) → ℝ, IsBrownianReal B stdP := by
  obtain ⟨X, hmeas, hX⟩ := gs_process_hilbert ℝ≥0 bmVec
  have hpre := bm_isPreBrownian hX hmeas
  obtain ⟨Y, hc, hae, -⟩ := CircleCont.exists_continuous_modification
    (Z := fun z ω => X (Real.toNNReal z.re) ω) (fun z => (hmeas _).aemeasurable)
    (gaussianAbsMoment_nonneg 8) (bm_momentBound hX hmeas)
  have hmem : ∀ t : ℝ≥0, (((t : ℝ) : ℂ)) ∈ Hbar := fun t => by
    show 0 ≤ (((t : ℝ) : ℂ)).im
    simp
  refine ⟨fun t ω => Y ((t : ℝ) : ℂ) ω, ?_⟩
  refine { toIsPreBrownianReal := hpre.congr fun t => ?_, cont := ae_of_all _ fun ω => ?_ }
  · filter_upwards [hae _ (hmem t)] with ω hω
    rw [hω]
    simp
  · exact (hc ω).comp_continuous (by fun_prop) hmem

end QuantumZipper.BMExist

end

end

/-! ### From `IGBlueprint/S04Path.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 82
/-- Squared inhomogeneous Sobolev norm of a test in Fourier coordinates, up
to an immaterial positive normalization of the duality bound. -/
def sobolevSq (s : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ ξ : ℂ, (1 + ‖ξ‖^2)^s *
    ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2

-- line 88
def NegSobolev {U : Window} (s : ℝ) (h : Fld U) : Prop :=
  ∀ K ⊆ points U, IsCompact K → ∃ C : ℝ, 0 < C ∧ ∀ φ : Test U, tsupport φ ⊆ K →
    (h φ)^2 ≤ C * sobolevSq s φ

end IGBlueprint

end

end

/-! ### From `IGBlueprint/Inward.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

-- line 19
def deletedPlane := win (({0} : Set ℂ)ᶜ)

end IGBlueprint

end

end

/-! ### From `IGBlueprint/S76QuantumData.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

/-! ### From `MoT/SrfMeas.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

-- line 43
/-- `ε^{k/2} exp (γ h_ε(z)) · exp (-k I/2)` with `ε = e^{-s}`: DMS (1.1), with the constant of the
text. It is zero where the disk of radius `ε` leaves the domain. -/
def areaDens (γ : ℝ) {U : Window} (h : Fld U) (s : ℝ) (z : ℂ) : ℝ :=
  if Metric.closedBall z (Real.exp (-s)) ⊆ points U then
    Real.exp (-(γ ^ 2 / 2) * (s + logEnergy bulkBump)) *
      Real.exp (γ * h (asTest U (atScale bulkBump z s)))
  else 0

-- line 51
/-- `ε^{k/4} exp ((γ/2) h_ε(x)) · exp (-(k/4) I)` with `ε = e^{-s}`: DMS (1.2). -/
def lenDens (γ : ℝ) (h : HField) (s x : ℝ) : ℝ :=
  Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * h (asTest hWin (atScale edgeBump x s)))

-- line 56
/-- "Average the approximants over `n < s < 2n` with weight `1/n`." -/
def areaApp (γ : ℝ) {U : Window} (h : Fld U) (n : ℕ) : Measure ℂ :=
  (volume.restrict (points U)).withDensity fun z =>
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), areaDens γ h s z)

-- line 61
def lenApp (γ : ℝ) (h : HField) (n : ℕ) : Measure ℝ :=
  volume.withDensity fun x =>
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x)

-- line 65
/-- "Along one deterministic subsequence `n_j ≥ 2^j`." -/
def areaSeq (γ : ℝ) {U : Window} (h : Fld U) (j : ℕ) : Measure ℂ := areaApp γ h (2 ^ j)
-- line 67
def lenSeq (γ : ℝ) (h : HField) (j : ℕ) : Measure ℝ := lenApp γ h (2 ^ j)

-- line 69
/-- **Quantum area** `μ_h` on the open set `U`: the vague limit, if it exists, else `0`. -/
def qArea (γ : ℝ) {U : Window} (h : Fld U) : Measure ℂ :=
  if H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) μ then H.choose else 0

-- line 73
/-- Quantum length `ν_h` on the open part `I` of the real line, for a field on `ℍ`. -/
def qLenOn (γ : ℝ) (I : Set ℝ) (h : HField) : Measure ℝ :=
  if H : ∃ ν, QuantumZipper.IsVagueLimitOnR I (lenSeq γ h) ν then H.choose else 0

-- line 77
/-- **Quantum boundary length** of `(ℍ, h, 0, ∞)`: on the two open rays, no mass at the mark `0`
(text §4, "We extend by zero mass at the insertion"). -/
def qLen (γ : ℝ) (h : HField) : Measure ℝ := qLenOn γ {0}ᶜ h

-- line 81
/-- Area of `(ℂ, h, 0, ∞)`, read on the punctured plane (text, Lemma 3.3: "the input is the marked
punctured-plane area"). -/
def planeArea (γ : ℝ) (h : PlaneField) : Measure ℂ := qArea γ (restrictField deletedPlane h)

-- line 85
/-- Length on one bank, as a function of the distance to the opening mark in the chart. Text §3: "A
bank means one of the two oriented boundary intervals between the marks, read from opening to
terminal mark. For `ℍ` with `0, ∞` the left bank is the negative ray." -/
def bankLen (γ : ℝ) (h : HField) (s : Side) : Measure ℝ :=
  ((qLen γ h).map fun x => s.sign * x).restrict (Ioi 0)

-- line 91
/-- Total length of a bank. -/
def bankTotal (γ : ℝ) (h : HField) (s : Side) : ℝ≥0∞ := bankLen γ h s univ

end MoT

end

end

/-! ### From `MoT/SrfBase.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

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

-- line 31
/-- `f` is a conformal map of `V` into `U`. -/
-- line 32
structure Conf (f : ℂ → ℂ) (V U : Window) : Prop where
  diff : DifferentiableOn ℂ f (points V)
  inj : InjOn f (points V)
  maps : MapsTo f (points V) (points U)

-- line 37
/-- `f` is a conformal map of `V` onto `U`. -/
def ConfOnto (f : ℂ → ℂ) (V U : Window) : Prop :=
  DifferentiableOn ℂ f (points V) ∧ BijOn f (points V) (points U)

-- line 62
/-- A quantum surface with `n` marked points in one embedding `(D, h, x_1, …, x_n)`: DMS Def. 1.1.
The domain is any open set, not necessarily connected. -/
-- line 64
structure Srf (n : ℕ) where
-- line 65
  dom : Window
-- line 66
  field : Fld dom
-- line 67
  mark : Fin n → Filter ℂ

-- line 69
/-- Admissible marks. An interior point is its neighbourhood filter. A boundary mark is an access:
text §3, "boundary marks given by nested nonempty relatively open sets eventually missing each
compact set, modulo mutual cofinality" (equality of filters is mutual cofinality).
The sets are not asked to be connected, so this admits more than prime ends (for example a whole boundary arc
as one mark). -/
def IsMark (U : Window) (F : Filter ℂ) : Prop :=
  (∃ z ∈ points U, F = 𝓝 z) ∨
  ∃ N : ℕ → Set ℂ, F.HasAntitoneBasis N ∧ (∀ n, IsOpen (N n) ∧ (N n).Nonempty ∧ N n ⊆ points U) ∧
    ∀ K ⊆ points U, IsCompact K → ∃ n, Disjoint (N n) K

-- line 77
def Srf.Valid {n : ℕ} (S : Srf n) : Prop := ∀ i, IsMark S.dom (S.mark i)

-- line 79
/-- The surface `ψ⁻¹ (D, h, x) = (ψ⁻¹ D, h ∘ ψ + Q log |ψ'|, ψ⁻¹ x)`, written with `ψ : V → D`:
the marks are carried back by `ψ⁻¹`. DMS (1.3) and Def. 1.1. -/
def Srf.pull (γ : ℝ) {n : ℕ} (S : Srf n) (V : Window) (ψ : ℂ → ℂ) : Srf n where
  dom := V
  field := chg γ V ψ S.field
  mark i := (S.mark i).comap ψ ⊓ 𝓟 (points V)

-- line 86
/-- Equality of quantum surfaces: DMS Def. 1.1. -/
def SameSrf (γ : ℝ) {n : ℕ} (S T : Srf n) : Prop :=
  ∃ ψ : ℂ → ℂ, ConfOnto ψ T.dom S.dom ∧ T = S.pull γ T.dom ψ

-- line 90
/-- The physical boundary point `x`, as an access of a domain which touches it from one side only. -/
def bdryMark (U : Window) (x : ℂ) : Filter ℂ := 𝓝 x ⊓ 𝓟 (points U)

end MoT

end

end

/-! ### From `MoT/SrfChain.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 20
/-- The chart `z ↦ a z`. -/
def mulChart (a : ℂ) : ℂ → ℂ := fun z => a * z

-- line 23
/-- A field with `n` curves on the same domain. -/
abbrev Dec (U : Window) (n : ℕ) : Type := Fld U × (Fin n → Curve)

-- line 26
/-- Multiplication by `a` as a change of coordinates of a decorated field: `h ↦ h(a ·) + Q log |a|`,
and the curves are carried by the inverse map (text §3: "carries all other decorations by `f⁻¹`"). -/
def mulDec (γ : ℝ) {U : Window} {n : ℕ} (a : ℂ) (p : Dec U n) : Dec U n :=
  (chg γ U (mulChart a) p.1, fun i => (p.2 i).map (atInfinity (mulChart a⁻¹)))

-- line 31
/-- Two embeddings in `(ℍ; 0, ∞)` of the same decorated doubly marked disk. -/
def SameDisk (γ : ℝ) {n : ℕ} (p q : Dec hWin n) : Prop := ∃ a : ℝ, 0 < a ∧ q = mulDec γ (a : ℂ) p

-- line 34
/-- Two embeddings in `(ℂ; 0, ∞)` of the same decorated doubly marked sphere. -/
def SameSphere (γ : ℝ) {n : ℕ} (p q : Dec ⊤ n) : Prop := ∃ a : ℂ, a ≠ 0 ∧ q = mulDec γ a p

-- line 37
/-- Doubly marked disk with `n` curves, as a surface. DMS Def. 1.1 and l. 414 (a bead). The
σ-algebra is the quotient one: an event is a chart invariant Borel set of decorated fields. -/
def DBead (γ : ℝ) (n : ℕ) : Type := Quot (SameDisk γ (n := n))

-- line 41
/-- Doubly marked sphere with `n` curves, as a surface. -/
def DSphere (γ : ℝ) (n : ℕ) : Type := Quot (SameSphere γ (n := n))

-- line 44
instance instMeasurableSpaceDBead (γ : ℝ) (n : ℕ) : MeasurableSpace (DBead γ n) :=
  MeasurableSpace.map (Quot.mk (SameDisk γ)) inferInstance

-- line 47
instance instMeasurableSpaceDSphere (γ : ℝ) (n : ℕ) : MeasurableSpace (DSphere γ n) :=
  MeasurableSpace.map (Quot.mk (SameSphere γ)) inferInstance

-- line 50
def DBead.mk (γ : ℝ) {n : ℕ} (p : Dec hWin n) : DBead γ n := Quot.mk _ p
-- line 51
def DSphere.mk (γ : ℝ) {n : ℕ} (p : Dec ⊤ n) : DSphere γ n := Quot.mk _ p

-- line 59
/-- Undecorated doubly marked disk. -/
abbrev Bead (γ : ℝ) : Type := DBead γ 0

-- line 62
def Bead.of (γ : ℝ) (h : HField) : Bead γ := DBead.mk γ (h, Fin.elim0)

-- line 71
/-- A countable collection of objects, each with a real label. Only the order of the labels has a
meaning (`SameChain`); for the thin wedge the label is the local time of the Bessel process. -/
abbrev RawChain (X : Type) : Type := ℕ → Option (ℝ × X)

-- line 75
/-- The same ordered collection: a bijection of the occupied entries which keeps the objects and the
order of the labels. DMS l. 414: "a countable collection of doubly marked disk-homeomorphic quantum
surfaces … together with a total ordering on the set of such surfaces". -/
def SameChain {X : Type} (r s : RawChain X) : Prop :=
  ∃ e : {n // (r n).isSome} ≃ {n // (s n).isSome},
    (∀ n : {n // (r n).isSome}, ((r n).get n.2).2 = ((s (e n)).get (e n).2).2) ∧
    ∀ n m : {n // (r n).isSome}, ((r n).get n.2).1 < ((r m).get m.2).1 ↔
      ((s (e n)).get (e n).2).1 < ((s (e m)).get (e m).2).1

-- line 84 (existence proof: a reader may skip it)
theorem SameChain.refl {X : Type} (r : RawChain X) : SameChain r r :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ _ => Iff.rfl⟩

-- line 87 (existence proof: a reader may skip it)
theorem SameChain.symm {X : Type} {r s : RawChain X} (h : SameChain r s) : SameChain s r := by
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨e.symm, fun n => ?_, fun n m => ?_⟩
  · have := h1 (e.symm n)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  · have := h2 (e.symm n) (e.symm m)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

-- line 97 (existence proof: a reader may skip it)
theorem SameChain.trans {X : Type} {r s t : RawChain X} (h : SameChain r s) (h' : SameChain s t) :
    SameChain r t := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨f, g1, g2⟩ := h'
  exact ⟨e.trans f, fun n => (h1 n).trans (g1 (e n)), fun n m => (h2 n m).trans (g2 (e n) (e m))⟩

-- line 103
instance chainSetoid (X : Type) : Setoid (RawChain X) :=
  ⟨SameChain, SameChain.refl, SameChain.symm, SameChain.trans⟩

-- line 106
/-- Ordered countable collections of elements of `X`. -/
def Chain (X : Type) : Type := Quotient (chainSetoid X)

-- line 109
instance instMeasurableSpaceChain (X : Type) [MeasurableSpace X] : MeasurableSpace (Chain X) :=
  inferInstanceAs (MeasurableSpace (Quotient (chainSetoid X)))

-- line 112
def Chain.mk {X : Type} (r : RawChain X) : Chain X := Quotient.mk _ r

-- line 118
instance instInhabitedChain (X : Type) : Inhabited (Chain X) := ⟨Chain.mk fun _ => none⟩

-- line 120
/-- The chain with one object: the thick case. -/
def RawChain.single {X : Type} (x : X) : RawChain X := fun n => if n = 0 then some (0, x) else none

-- line 123
/-- Change of the objects, the labels stay. -/
def RawChain.map {X Y : Type} (f : X → Y) (r : RawChain X) : RawChain Y :=
  fun n => (r n).map fun p => (p.1, f p.2)

-- line 157
/-- The chain of surfaces of a labelled collection of decorated fields. -/
def beads (γ : ℝ) {n : ℕ} (r : RawChain (Dec hWin n)) : Chain (DBead γ n) :=
  Chain.mk (r.map (DBead.mk γ))

-- line 164
/-- The chain of surfaces of a labelled collection of fields. -/
def plainBeads (γ : ℝ) (r : RawChain HField) : Chain (Bead γ) := Chain.mk (r.map (Bead.of γ))

end MoT

end

end

/-! ### From `MoT/SrfCut.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 22
/-- The finite plane in the sphere. -/
def planeRegion : Region := pt '' univ

-- line 25
/-- The real ray on the side `s`, as a curve from `0` to `∞`. -/
def rayCurve (s : Side) : Curve :=
  Curve.ofFun fun t => if t < 1 then realPt (s.sign * (t / (1 - t))) else pole

-- line 29
/-- One component, with a chart `F` from `(ℍ; 0, ∞)`. The bank `s` is run by the wall `s` during the
time interval `(a s, b s)`: the bank point at distance `x` from `0` in the chart is the point of the
wall at time `u s x`. The chart remembers the access: the two banks may lie over the same points. -/
-- line 32
structure Piece where
-- line 33
  U : Region
-- line 34
  F : SphereMap
-- line 35
  a : Side → ℝ
-- line 36
  b : Side → ℝ
-- line 37
  u : Side → ℝ → ℝ

-- line 41
/-- The wall `C` runs along the bank `s` of the chart `F`, outwards. -/
def RunsAlong (F : SphereMap) (s : Side) (C : Curve) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ContinuousOn u (Ioi 0) ∧ StrictMonoOn u (Ioi 0) ∧ u '' Ioi 0 = Ioo a b ∧
    ∀ x > 0, F (realPt (s.sign * x)) = C.run (u x)

-- line 46
/-- `p` is a piece of the sector of `K` between the walls `A .left` and `A .right`. Its two marks are
the points where the two walls enclose it. -/
def IsPiece (K : Region) (A : Side → Curve) (p : Piece) : Prop :=
  IsComp (K \ ((A .left).trace ∪ (A .right).trace)) p.U ∧
    ∀ s, ChordChart p.F p.U ((A s).run (p.a s)) ((A s).run (p.b s)) ∧
      RunsAlong p.F s (A s) (p.a s) (p.b s) (p.u s)

-- line 53
/-- Label and object of an entry. -/
def lab {X : Type} (r : RawChain X) (n : ℕ) : ℝ := ((r n).map Prod.fst).getD 0
-- line 55
def fieldAt (r : RawChain HField) (n : ℕ) : HField := ((r n).map Prod.snd).getD 0

-- line 57
/-- A labelled list of the pieces of one sector in all beads: `idx m` is the bead which contains the
piece `m`, and `out m` is its field in the chart. -/
-- line 59
structure CutData where
-- line 60
  idx : ℕ → ℕ
-- line 61
  piece : ℕ → Piece
-- line 62
  out : RawChain HField

-- line 64
/-- `d` lists the pieces of the sector with the walls `A`, each once, each with the restricted field
in its chart, in the order "first the bead, then the wall". The curves `c` of a bead give its walls. -/
def CutData.Of (d : CutData) (γ : ℝ) (K : Region) {V : Window} {n : ℕ}
    (A : (Fin n → Curve) → Side → Curve) (r : RawChain (Dec V n)) : Prop :=
  (∀ m l' g, d.out m = some (l', g) → ∃ l h c, r (d.idx m) = some (l, h, c) ∧
    IsPiece K (A c) (d.piece m) ∧ g = chg γ hWin (localCoord (d.piece m).F) h) ∧
  (∀ m m', (d.out m).isSome → (d.out m').isSome → d.idx m = d.idx m' →
    (d.piece m).U = (d.piece m').U → m = m') ∧
  (∀ i l h c, r i = some (l, h, c) → ∀ p, IsPiece K (A c) p →
    ∃ m, (d.out m).isSome ∧ d.idx m = i ∧ (d.piece m).U = p.U) ∧
  ∀ m m', (d.out m).isSome → (d.out m').isSome →
    (lab d.out m < lab d.out m' ↔ lab r (d.idx m) < lab r (d.idx m') ∨
      (d.idx m = d.idx m' ∧ (d.piece m).a .left < (d.piece m').a .left))

-- line 78
/-- The sector as an ordered chain of surfaces. The choice of the list does not matter
(`GEN.cut_eq`, open obligation). -/
def cut (γ : ℝ) (K : Region) {V : Window} {n : ℕ} (A : (Fin n → Curve) → Side → Curve)
    (r : RawChain (Dec V n)) : Chain (Bead γ) :=
  if H : ∃ d : CutData, d.Of γ K A r then plainBeads γ H.choose.out else default

-- line 84
/-- The walls of the sector `i ∈ {0, …, n}` of the half-plane with the curves `c 0, …, c (n-1)` in
order from left to right. -/
def walls {n : ℕ} (i : Fin (n + 1)) (c : Fin n → Curve) (s : Side) : Curve :=
  s.select (if h : 0 < i.1 then c ⟨i.1 - 1, by omega⟩ else rayCurve .left)
    (if h : i.1 < n then c ⟨i.1, h⟩ else rayCurve .right)

-- line 90
/-- **The sector `i`** of a chain of beads, each cut by `n` curves. With one curve, the sector `0` is
the chain of surfaces to the left of the curve and the sector `1` the one to the right (DMS 1.2). -/
def sector (γ : ℝ) {n : ℕ} (i : Fin (n + 1)) (r : RawChain (Dec hWin n)) : Chain (Bead γ) :=
  cut γ half (walls i) r

-- line 95
/-- Both walls of a slit plane are the slit. -/
def slitWalls (c : Fin 1 → Curve) (_ : Side) : Curve := c 0

-- line 98
/-- **Cutting the plane along a curve** from `0` to `∞` (DMS 1.5: the surface `(ℂ \ η, h, 0, ∞)`). -/
def coneCut (γ : ℝ) (p : Dec ⊤ 1) : Chain (Bead γ) :=
  cut γ planeRegion slitWalls (RawChain.single p)

-- line 104
/-- Length, on the bank `s` of the whole chain, from its opening point to the point at distance `x`
in the chart of the piece `m`: all earlier beads, and the initial part of this one. Text §4.3: "the
prefix on a bank is the sum of the lengths on that bank of all preceding beads". -/
def bankPos (γ : ℝ) (r : RawChain HField) (s : Side) (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  (∑' j, if (r j).isSome ∧ lab r j < lab r m then bankTotal γ (fieldAt r j) s else 0) +
    bankLen γ (fieldAt r m) s (Ioc 0 x)

-- line 111
/-- **Matching**: the bank `s` of the chain `d` and the bank `t` of the chain `e` lie on the same
curves, and two bank points sit at the same moment of the same curve exactly when they are at the
same finite quantum length from the opening point. -/
def Matched (γ : ℝ) (d : CutData) (s : Side) (e : CutData) (t : Side) : Prop :=
  (∀ m x, (d.out m).isSome → 0 < x → bankPos γ d.out s m x < ⊤) ∧
  (∀ m x, (e.out m).isSome → 0 < x → bankPos γ e.out t m x < ⊤) ∧
  ∀ m m' x y, (d.out m).isSome → (e.out m').isSome → 0 < x → 0 < y →
    ((d.idx m = e.idx m' ∧ (d.piece m).u s x = (e.piece m').u t y) ↔
      bankPos γ d.out s m x = bankPos γ e.out t m' y)

end MoT

end

end

/-! ### From `MoT/Anc15Def.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

-- line 42
/-- A **conformal realization of the length quotient** of the ordered chains `e .left`, `e .right`. The inner bank of the left chain is its
right bank, the inner bank of the right chain its left bank (`s.opp`); the point at distance `x` on the inner bank of the bead `m` has the
length position `bankPos γ (e s) s.opp m x ∈ (0,∞)`, and points of the two inner banks at equal positions are identified.

Only lengths of the two chains are used, no ambient field and no sampled curve. The realization consists of
* target disks `(ℍ; 0, ∞)` with labels `i ∈ I`; the disk `i` takes the open interval `(a i, b i)` of length positions, these are disjoint;
* in the disk `i` a continuous path `p i` in the closed half-plane from `0` to `∞`, in the clock "length";
* conformal maps `G s m` of the open input disks onto distinct components of the complement of the path, in the disk `t s m`;
* at a dense set of positions the points of both inner banks land on the path at their position;
* the outer banks land on the boundary.
Every homeomorphism of the quotient onto a chain of closed marked disks which is conformal on the open input disks gives such data (`p i`
is then a simple chord). Neither simplicity of the path nor continuity on the seam is asked, so uniqueness in this class says more than
uniqueness among homeomorphisms. -/
-- line 55
structure LenRealization (γ : ℝ) (e : Side → RawChain HField) (I : Set ℕ) (a b : ℕ → ℝ≥0∞) (t : Side → ℕ → ℕ)
    (p : ℕ → ℝ≥0∞ → Sph) (G : Side → ℕ → SphereMap) : Prop where
  lt : ∀ i ∈ I, a i < b i
  disj : I.PairwiseDisjoint fun i => Ioo (a i) (b i)
  /-- each input disk goes into a target disk, each target disk receives one -/
  into : ∀ s m, (e s m).isSome → t s m ∈ I
  onto : ∀ i ∈ I, ∃ s m, (e s m).isSome ∧ t s m = i
  /-- the whole inner bank lies in the interval of the target disk -/
  arc : ∀ s m x, (e s m).isSome → 0 < x → bankPos γ (e s) s.opp m x ∈ Ioo (a (t s m)) (b (t s m))
  cont : ∀ i ∈ I, ContinuousOn (p i) (Icc (a i) (b i))
  start : ∀ i ∈ I, p i (a i) = pt 0
  finish : ∀ i ∈ I, p i (b i) = pole
  inside : ∀ i ∈ I, MapsTo (p i) (Icc (a i) (b i)) (closure half)
  conf : ∀ s m, (e s m).isSome →
    ∃ U, IsComp (half \ p (t s m) '' Icc (a (t s m)) (b (t s m))) U ∧ IsUniformization (G s m) half U
  distinct : ∀ s m s' m', (e s m).isSome → (e s' m').isSome → t s m = t s' m' → G s m '' half = G s' m' '' half →
    s = s' ∧ m = m'
  land : ∀ i ∈ I, ∃ T ⊆ Ioo (a i) (b i), Ioo (a i) (b i) ⊆ closure T ∧
    ∀ s m x, (e s m).isSome → t s m = i → 0 < x → bankPos γ (e s) s.opp m x ∈ T →
      Tendsto (G s m) (𝓝[half] realPt (s.opp.sign * x)) (𝓝 (p i (bankPos γ (e s) s.opp m x)))
  outer : ∀ s m x, (e s m).isSome → 0 < x → ∃ q ∈ frontier half, Tendsto (G s m) (𝓝[half] realPt (s.sign * x)) (𝓝 q)

-- line 77
/-- **The common length clock of the interface.** `ℓ n u` is the length position of the point `u ∈ [0,1]` of the interface in the ambient
bead `n`: a homeomorphism onto a closed interval in each bead, and the position read from the inner bank of either side. -/
def InterfaceClock {n : ℕ} (γ : ℝ) (r : RawChain (Dec hWin n)) (d : Side → CutData) (ℓ : ℕ → ℝ → ℝ≥0∞) : Prop :=
  (∀ i, (r i).isSome → StrictMonoOn (ℓ i) unitInterval ∧ ContinuousOn (ℓ i) unitInterval) ∧
  ∀ s m x, ((d s).out m).isSome → 0 < x → ℓ ((d s).idx m) (((d s).piece m).u s.opp x) = bankPos γ (d s).out s.opp m x

end MoT.Anc

end

end

/-! ### From `MoT/Anc16Def.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

-- line 67
/-- A **conformal realization of the welded cone** (Theorem 16.2, "Uniqueness even with a competing continuous curve"). The two banks of the
chain `r` are identified at equal length. The realization consists of a continuous path `p` on the sphere from `0` to `∞`, in the compactified
common length parameter `[0,∞]`, and conformal maps `G m` of the open input disks onto *distinct* components of its complement, such that at
a dense set of parameters the points of both banks land on the path at their parameter. No incidence relation, simplicity or order of lifts
is asked. -/
-- line 72
structure ConeRealization (γ : ℝ) (r : RawChain HField) (p : ℝ≥0∞ → Sph) (G : ℕ → SphereMap) : Prop where
  cont : Continuous p
  start : p 0 = pt 0
  finish : p ⊤ = pole
  conf : ∀ m, (r m).isSome → ∃ U, IsComp (range p)ᶜ U ∧ IsUniformization (G m) half U
  distinct : ∀ m m', (r m).isSome → (r m').isSome → G m '' half = G m' '' half → m = m'
  land : ∃ T : Set ℝ≥0∞, Dense T ∧ ∀ s m x, (r m).isSome → 0 < x → bankPos γ r s m x ∈ T →
    Tendsto (G m) (𝓝[half] realPt (s.sign * x)) (𝓝 (p (bankPos γ r s m x)))

end MoT.Anc

end

end

/-! ### From `MoT/Item11Def.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 13
/-- The upper half of the unit disk, and the disk slit along `[0, 1)`. -/
def halfDisk : Window := win {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}
-- line 15
def slitDisk : Window := win {z : ℂ | ‖z‖ < 1 ∧ ¬ (0 ≤ z.re ∧ z.im = 0)}

end MoT

end

end

/-! ### From `MoT/SrfRad.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 20
abbrev HalfPath : Type := C(ℝ≥0, ℝ)

-- line 22
/-- `μ` is the law of standard Brownian motion on the space of continuous paths. -/
def IsWiener (μ : Measure HalfPath) : Prop := IsBrownianReal (fun t (b : HalfPath) => b t) μ

-- line 25 (existence proof: a reader may skip it)
theorem ae_iff_exists_measurableSet_conull {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ G : Set Ω, (∀ ω ∈ G, p ω) ∧ MeasurableSet G ∧ ∀ᵐ ω ∂P, ω ∈ G := by
  obtain ⟨T, hT, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Tᶜ, fun ω hω => ?_, hm.compl, measure_eq_zero_iff_ae_notMem.1 h0⟩
  by_contra hp
  exact hω (hT hp)

-- line 33 (existence proof: a reader may skip it)
theorem exists_isWiener : ∃ μ : Measure HalfPath, IsProbabilityMeasure μ ∧ IsWiener μ := by
  obtain ⟨B, hB⟩ := QuantumZipper.BMExist.exists_isBrownianReal_stdP
  set P := LQGDimension.ExistAsm.stdP
  have hm : ∀ t, AEMeasurable (B t) P := fun t => hB.toIsPreBrownianReal.aemeasurable t
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hae : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ ∀ n, B (q n) ω = (hm (q n)).mk _ ω :=
    hB.cont.and (ae_all_iff.2 fun n => (hm (q n)).ae_eq_mk)
  obtain ⟨G, hG, hGm, hG0⟩ := (ae_iff_exists_measurableSet_conull hae)
  let Φ : (ℕ → ℝ) → HalfPath := fun ω =>
    if h : ω ∈ G then ⟨fun t => B t ω, (hG ω h).1⟩ else 0
  have hΦ (t : ℝ≥0) (ω : ℕ → ℝ) : Φ ω t = G.indicator (B t) ω := by
    by_cases h : ω ∈ G <;> simp [Φ, h]
  have hΦm : Measurable Φ := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1
      ((TopologicalSpace.denseRange_denseSeq ℝ≥0) t)
    choose n hn using hu
    refine measurable_of_tendsto_metrizable
      (f := fun j ω => G.indicator ((hm (q (n j))).mk _) ω)
      (fun j => (hm _).measurable_mk.indicator hGm) (tendsto_pi_nhds.2 fun ω => ?_)
    rw [hΦ]
    by_cases h : ω ∈ G
    · simp only [indicator_of_mem h]
      have hc := ((hG ω h).1.tendsto t).comp hut
      refine hc.congr fun j => ?_
      rw [← (hG ω h).2 (n j)]
      show B (u j) ω = _
      rw [← hn j]
    · simp only [indicator_of_notMem h]
      exact tendsto_const_nhds
  have hΦe (t : ℝ≥0) : B t =ᵐ[P] fun ω => Φ ω t := by
    filter_upwards [hG0] with ω h
    rw [hΦ, indicator_of_mem h]
  refine ⟨P.map Φ, inferInstance, ?_⟩
  have hpre := hB.toIsPreBrownianReal.congr hΦe
  refine { toIsPreBrownianReal := ⟨fun I => ⟨?_, ?_⟩⟩, cont := ae_of_all _ fun b => b.continuous }
  · exact (measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _).aemeasurable
  · have hr : Measurable fun b : HalfPath => I.restrict fun t => b t :=
      measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _
    rw [← (hpre.hasLaw I).map_eq]
    exact Measure.map_map hr hΦm

-- line 75
/-- Wiener measure. -/
def wiener : Measure HalfPath := exists_isWiener.choose

-- line 78
instance instIsProbabilityMeasureHalfPathWiener : IsProbabilityMeasure wiener := exists_isWiener.choose_spec.1

-- line 82
/-- `R^{v,d}` at time `t`, from three Brownian motions. -/
def condPos (v d : ℝ) (b : Fin 3 → HalfPath) (t : ℝ≥0) : ℝ :=
  Real.sqrt ((Real.sqrt v * b 0 t + d * t) ^ 2 + v * b 1 t ^ 2 + v * b 2 t ^ 2)

-- line 86
/-- The Brownian motions behind one two-sided path. -/
abbrev TwoSided : Type := HalfPath × (Fin 3 → HalfPath) × (Fin 3 → HalfPath)

-- line 89
def twoSided : Measure TwoSided :=
  wiener.prod ((Measure.pi fun _ => wiener).prod (Measure.pi fun _ => wiener))

-- line 92
instance instIsProbabilityMeasureTwoSidedTwoSided : IsProbabilityMeasure twoSided := by unfold twoSided; infer_instance

-- line 94
/-- Text `eq:firstgauge`, the first-hit chart: `X(-t) = -R^{v,d}_t`, `X(t) = √v B_t + d t`. The radial
part of the wedge (`v = 2`) and of the cone (`v = 1`), critical weight included. -/
def firstHit (v d : ℝ) (b : TwoSided) (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.sqrt v * b.1 x.toNNReal + d * x else -condPos v d b.2.1 (-x).toNNReal

-- line 99
/-- Text §4.2: the excursion with maximum `0` at time `0`: "given `H = m` put the maximum at zero and
use two independent copies of `m - R^{v,c}` away from it". The maximum is added later. -/
def hat (v c : ℝ) (b : TwoSided) (x : ℝ) : ℝ :=
  if 0 ≤ x then -condPos v c b.2.2 x.toNNReal else -condPos v c b.2.1 (-x).toNNReal

end MoT

end

end

/-! ### From `MoT/SrfPoisson.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

variable {X : Type} [MeasurableSpace X]

-- line 24
/-- The probability proportional to a finite nonzero measure (a point mass if this has no meaning). -/
def prb [Inhabited X] (μ : Measure X) : Measure X :=
  if μ univ = 0 ∨ μ univ = ⊤ then Measure.dirac default else (μ univ)⁻¹ • μ

-- line 35
/-- For every piece of the intensity: a Poisson number, and independent points. -/
abbrev PoissonSample (X : Type) : Type := ℕ → ℕ × (ℕ → X)

-- line 38
def poissonSample [Inhabited X] (μ : Measure X) [SFinite μ] : Measure (PoissonSample X) :=
  Measure.infinitePi fun i =>
    (poissonMeasure (sfiniteSeq μ i univ).toNNReal).prod
      (Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i))

-- line 46
/-- The points, enumerated by `ℕ`; entry `n = (i, j)` is the `j`-th point of the piece `i`. -/
def samplePoints (ω : PoissonSample X) (n : ℕ) : Option X :=
  if (Nat.unpair n).2 < (ω (Nat.unpair n).1).1 then some ((ω (Nat.unpair n).1).2 (Nat.unpair n).2)
  else none

-- line 58
/-- The law of the enumerated points of a Poisson point process of intensity `μ`. -/
def poissonSeq [Inhabited X] (μ : Measure X) [SFinite μ] : Measure (ℕ → Option X) :=
  (poissonSample μ).map samplePoints

end MoT

end

end

/-! ### From `MoT/SrfLaws.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 21
instance instInhabitedProdRealFld_moT (U : Window) : Inhabited (ℝ × Fld U) := ⟨(0, 0)⟩

-- line 25
/-- Covariance of the free field on `ℍ` minus its semicircle averages around `0`. Text §3.2: the
kernel `-log|z-w| - log|z-w̄|` with the pin `2(log⁺|z| + log⁺|w|)`, minus the covariance of two-sided
Brownian motion of variance rate two. -/
def latH (z w : ℂ) : ℝ :=
  -Real.log ‖z - w‖ - Real.log ‖z - star w‖ + 2 * Real.log (max ‖z‖ ‖w‖)

-- line 31
/-- The same on `ℂ`, with circle averages and variance rate one. -/
def latC (z w : ℂ) : ℝ := -Real.log ‖z - w‖ + Real.log (max ‖z‖ ‖w‖)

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

-- line 44
instance instIsProbabilityMeasureFldGaussField (U : Window) (G : ℂ → ℂ → ℝ) : IsProbabilityMeasure (gaussField U G) := by
  unfold gaussField
  split_ifs with H
  · exact H.choose_spec.1
  · infer_instance

-- line 50
/-- The field with radial process `X` and lateral part `Y`. -/
def radField (γ : ℝ) {U : Window} (X : ℝ → ℝ) (Y : Fld U) : Fld U :=
  Y + regular U fun z => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖

-- line 56
/-- The weights of text (4.2): `d = (W - k/2)/γ` for the wedge, `d = W/(2γ)` for the cone. -/
def wedgeDrift (γ W : ℝ) : ℝ := (W - γ ^ 2 / 2) / γ
-- line 58
def coneDrift (γ W : ℝ) : ℝ := W / (2 * γ)

-- line 60
/-- The sample space of one field: Brownian motions and lateral field. -/
def fieldSample (U : Window) (G : ℂ → ℂ → ℝ) : Measure (TwoSided × Fld U) :=
  twoSided.prod (gaussField U G)

-- line 64
instance instIsProbabilityMeasureProdTwoSidedFldFieldSample (U : Window) (G : ℂ → ℂ → ℝ) : IsProbabilityMeasure (fieldSample U G) := by
  unfold fieldSample; infer_instance

-- line 67
/-- **Thick wedge**, `W ≥ k/2`, as a field in `(ℍ; 0, ∞)`, first-hit chart, text (4.1) with `v = 2`.
At `W = k/2` this is the critical wedge: "weight `k/2` means the zero-drift first-hit law". -/
def thickField (γ W : ℝ) : Measure HField :=
  (fieldSample hWin latH).map fun p => radField γ (firstHit 2 (wedgeDrift γ W) p.1) p.2

-- line 72
/-- A bead of maximum `m`. -/
def beadOf (γ c : ℝ) {U : Window} (v : ℝ) (p : (TwoSided × Fld U) × ℝ) : Fld U :=
  radField γ (fun x => p.2 + hat v c p.1.1 x) p.1.2

-- line 76
/-- Intensity of the maximum: text (4.6), `n(H ≥ r) = exp (-2 c r / v)`. -/
def maxInt (v c : ℝ) : Measure ℝ :=
  volume.withDensity fun m => ENNReal.ofReal (2 * c / v * Real.exp (-(2 * c / v) * m))

-- line 80
instance instSFiniteRealMaxInt (v c : ℝ) : SFinite (maxInt v c) := by unfold maxInt; infer_instance

-- line 82
/-- The measure `n` of text §4.2, §4.3 on fields in `(ℍ; 0, ∞)` whose radial part is the excursion of
drift `±c`: an infinite measure on doubly marked disks. -/
def beadMeasure (γ c : ℝ) : Measure HField :=
  ((fieldSample hWin latH).prod (maxInt 2 c)).map (beadOf γ c 2)

-- line 87
instance instSFiniteHFieldBeadMeasure (γ c : ℝ) : SFinite (beadMeasure γ c) := by unfold beadMeasure; infer_instance

-- line 89
/-- Labelled beads of the **thin wedge**, `0 < W < k/2`. Text §4.3: "Use `Π` Poisson of intensity
`ds n_w` for `0 < s < ∞`. Its chain in increasing order of `s` is the DMS thin wedge", with
`c = γ/2 - W/γ`. -/
def thinRaw (γ W : ℝ) : Measure (RawChain HField) :=
  poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W)))

-- line 95
/-- The **wedge of weight `W > 0`** as a labelled collection of fields. -/
def rawWedge (γ W : ℝ) : Measure (RawChain HField) :=
  if γ ^ 2 / 2 ≤ W then (thickField γ W).map RawChain.single else thinRaw γ W

-- line 104
/-- **The law of the quantum wedge of weight `W`** (text: "the actual wedge law, thick or thin"), on
ordered chains of doubly marked disks. DMS §1.1.2 (thick, thin), Def. 4.5 and 4.15. -/
def wedge (γ W : ℝ) : Measure (Chain (Bead γ)) := (rawWedge γ W).map (plainBeads γ)

-- line 112
/-- Give the bead `n` the curves `c n`. -/
def attach {U : Window} {n : ℕ} (p : RawChain (Fld U) × (ℕ → Fin n → Curve)) : RawChain (Dec U n) :=
  fun i => (p.1 i).map fun q => (q.1, q.2, p.2 i)

-- line 116
/-- `μ` if it is a probability measure (the laws of the curve library are chosen by `epsilon`), else a
point mass. For the laws used here it is `μ` (`SrfOpen.lean`, `asProb_adjLaw`, `asProb_fanLaw`). -/
def asProb {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X) : Measure X :=
  if IsProbabilityMeasure μ then μ else Measure.dirac default

-- line 130
/-- The wedge of weight `W` with, in each bead, an independent `n`-tuple of curves of law `μ`. Text,
Theorem 15.4: "In a thin wedge use independent such paths in the ordered beads"; the curves are
independent *given the wedge*. -/
def rawDecorated (γ W : ℝ) {n : ℕ} (μ : Measure (Fin n → Curve)) : Measure (RawChain (Dec hWin n)) :=
  ((rawWedge γ W).prod (Measure.infinitePi fun _ : ℕ => asProb μ)).map attach

-- line 141
/-- **Cone of weight `W > 0`** as a field in `(ℂ; 0, ∞)`: text (4.1), (4.4) with `v = 1`; DMS Def.
4.10. -/
def coneField (γ W : ℝ) : Measure PlaneField :=
  (fieldSample ⊤ latC).map fun p => radField γ (firstHit 1 (coneDrift γ W) p.1) p.2

-- line 148
/-- The cone as a doubly marked surface. -/
def cone (γ W : ℝ) : Measure (DSphere γ 0) :=
  (coneField γ W).map fun h => DSphere.mk γ (h, Fin.elim0)

end MoT

end

end

/-! ### From `MoT/SrfFan.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 15
def oneCurve (μ : Measure Curve) : Measure (Fin 1 → Curve) := μ.map fun c _ => c

-- line 17
/-- The wedge of weight `W₁ + W₂`, in each bead an independent `SLE_k(W₁-2; W₂-2)` from the opening to
the closing point, "with forces immediately on the left and right of the opening" (DMS 1.2). -/
def cutWedge (γ W₁ W₂ : ℝ) : Measure (RawChain (Dec hWin 1)) :=
  rawDecorated γ (W₁ + W₂) (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))

-- line 22
/-- The cone of weight `W` with an independent whole-plane `SLE_k(W-2)` from `0` to `∞` (DMS 1.5). -/
def coneSlit (γ W : ℝ) : Measure (Dec ⊤ 1) :=
  (coneField γ W).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0))

-- line 26
/-- Text §13.1: the Dirichlet field "with heights `0, (T-2)λ` on the negative and positive rays". -/
def fanData (γ T : ℝ) : Steps := ⟨fun x => if x < 0 then 0 else (T - 2) * lam (γ ^ 2), {0}⟩

-- line 29
/-- Text §13.1: "a position `0 < x < T` means angle `(1-x) λ/χ`". The curve `j` lies at the position
`w 0 + … + w j`. All curves are flow lines from `0` of one field: DMS after 1.4, "`n` SLE processes
coupled together as flow lines with varying angles of a GFF which is independent of `W`". -/
def fanLaw (γ : ℝ) {n : ℕ} (w : Fin (n + 1) → ℝ) : Measure (Fin n → Curve) :=
  (fanData γ (∑ i, w i)).law.map fun h j =>
    (fanData γ (∑ i, w i)).line (γ ^ 2) 0
      ((1 - ∑ i ∈ Finset.Iic j.castSucc, w i) * lam (γ ^ 2) / chi (γ ^ 2)) h

-- line 37
-- its `match` helper is its own in the library; Lean would take one of an earlier part here
set_option bootstrap.genMatcherCode false in
/-- Sector `0` (left of the curve) and sector `1` (right of it). -/
def sideOf : Side → Fin 2
  | .left => 0
  | .right => 1

end MoT

end

end

/-! ### From `MoT/Item13.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

-- line 13
/-- The `2n+1` sectors of the remark: `n` of weight `W₀` (between the two sides of one walk) and
`n+1` of weight `2`, alternately, beginning and ending with weight `2`. -/
def walkWeights (W₀ : ℝ) (n : ℕ) (i : Fin (2 * n + 1)) : ℝ := if Even i.1 then 2 else W₀

-- line 17
/-- The boundary KPZ formula: "the Euclidean exponent is `k Δ²/4 + (1 - k/4) Δ`" (text, end of §15). -/
def kpz (k Δ : ℝ) : ℝ := k * Δ ^ 2 / 4 + (1 - k / 4) * Δ

end MoT

end

end

/-! ### From `MoT/TopDefs.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

-- the original imports only part of Mathlib, where these instances are not there
attribute [-instance] CompletePartialOrder.toSupSet CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot Complex.instFiniteDimensionalReal T4Space.instT35Space LocallyConvexSpace.toPolynormableSpace Int.instStarOrderedRing ContinuousSup.measurableSup₂ NormedField.instCompletableTopField

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace MoT.Top

-- line 26
/-- The two-sphere: the unit sphere of Euclidean `ℝ³`, with the subspace topology. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

-- line 29
/-- `X` is a topological sphere: it is homeomorphic to `S2`. -/
def IsTopSphere (X : Type*) [TopologicalSpace X] : Prop := Nonempty (X ≃ₜ S2)

section Excursion

variable {Ω : Type*} [MeasurableSpace Ω]

-- line 36
/-- At time `t ∈ [0,T]`, the norm of the bridge `B_t - (t/T) B_T` made from three real processes. -/
def bridgeNorm (T : ℝ) (B : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ‖(WithLp.toLp 2 fun i => B i t.toNNReal ω - t / T * B i T.toNNReal ω : EuclideanSpace ℝ (Fin 3))‖

-- line 40
/-- `X`, looked at on `[0,T]`, is a **Brownian excursion of duration `T`** under `P`: almost surely
continuous on `[0,T]`, with the finite dimensional laws of the norm of a three-dimensional Brownian
bridge from `0` to `0` of duration `T`. (The law of the latter does not depend on the choice of the
three independent Brownian motions, so "some" is the same as "all".) -/
-- line 44
structure IsBrownianExcursion (T : ℝ) (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop where
  continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T)
  law : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B : Fin 3 → ℝ≥0 → Ω' → ℝ),
    (∀ i, IsBrownianReal (B i) P') ∧ iIndepFun (fun i ω t => B i t ω) P' ∧
    ∀ I : Finset (Icc (0 : ℝ) T),
      IdentDistrib (fun ω (t : I) => X t.1 ω) (fun ω (t : I) => bridgeNorm T B t.1 ω) P P'

-- line 51
/-- Two processes on `[0,T]` are independent (as random paths, product σ-algebra). -/
def IndepOn (T : ℝ) (X Y : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  IndepFun (fun ω (t : Icc (0 : ℝ) T) => X t ω) (fun ω (t : Icc (0 : ℝ) T) => Y t ω) P

end Excursion

section Relation

variable (T : ℝ) (x y : ℝ → ℝ) (C : ℝ)

-- line 61
/-- The closed rectangle `[0,T] × [0,C]`. -/
def Rect : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 C

-- line 64
/-- The vertical `V_t = {t} × [x t, C - y t]`. -/
def vert (t : ℝ) : Set (ℝ × ℝ) := {t} ×ˢ Icc (x t) (C - y t)

-- line 67
/-- The horizontal segment `[a,b] × {h}`. -/
def hseg (a b h : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ {h}

-- line 70
/-- `[a,b] × {h}` is a horizontal segment of the closed region below the graph of `x` in the
rectangle (one point is allowed). -/
def LowerHoriz (a b h : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ 0 ≤ h ∧ ∀ u ∈ Icc a b, h ≤ x u

-- line 75
/-- `[a,b] × {h}` is a horizontal segment of the closed region above the graph of `C - y` in the
rectangle (one point is allowed). -/
def UpperHoriz (a b h : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ h ≤ C ∧ ∀ u ∈ Icc a b, C - y u ≤ h

-- line 80
/-- `p` and `q` lie on one vertical, or on one horizontal segment below `x`, or on one horizontal
segment above `C - y`. -/
def Joined (p q : ℝ × ℝ) : Prop :=
  (∃ t ∈ Icc 0 T, p ∈ vert x y C t ∧ q ∈ vert x y C t) ∨
  ∃ a b h, (LowerHoriz T x a b h ∨ UpperHoriz T y C a b h) ∧ p ∈ hseg a b h ∧ q ∈ hseg a b h

-- line 86
/-- The relation `∼` of DMS §1.3: the finest equivalence relation on the rectangle which joins the
points of every vertical and of every horizontal segment below `x` or above `C - y`. -/
def matingSetoid : Setoid (Rect T C) :=
  Relation.EqvGen.setoid fun p q => Joined T x y C p q

-- line 91
/-- The quotient `R̃ = R/∼`, with the quotient topology. -/
abbrev Mating : Type := Quotient (matingSetoid T x y C)

end Relation

end MoT.Top

end

end
