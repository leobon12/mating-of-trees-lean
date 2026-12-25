import Mathlib

/-! # Mating of trees: the definitions behind the statement of `MoTAudit.item_14_3`.

This file imports Mathlib only. The definitions below are copied, under their own names, from the files named in the
headings (`-- line N` is the line at which the declaration stands in that file): exactly the declarations which the
statement uses. Of the lines of declarations, 499 are definitions, structures and instances, and 932 belong to the 75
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

-- line 25
/-- The closed upper half-plane `{z : Im z ≥ 0}`. -/
def Hbar : Set ℂ := {z | 0 ≤ z.im}

-- line 28 (existence proof: a reader may skip it)
theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

-- line 34
/-- The LQG constant `Q = 2/γ + γ/2`. -/
def Qc (γ : ℝ) : ℝ := 2 / γ + γ / 2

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

-- line 43
/-- The forward map `f_T(z)`: the value at time `T` of a chosen solution of the centered
forward flow on `[0,T]` started at `z`, if one exists, else the junk value `0`. -/
def fwdMap (W : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  if h : ∃ u, IsForwardSol W z T u then h.choose T else 0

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

-- line 39
/-- Fold a point of `ℂ` into the closed upper half-plane `Hbar` by reflecting points with
negative imaginary part across the real axis. Used to make a "circle average" meaningful even
when the circle pokes below `ℝ`: the folded circle (`foldedCircle`) always sits in `Hbar`. -/
def foldH (w : ℂ) : ℂ := if 0 ≤ w.im then w else (starRingEnd ℂ) w

-- line 49
/-- The uniform probability measure on the circle `∂B(z,ε)` of radius `ε` centred at `z`: the
pushforward of Lebesgue measure on `[0, 2π)` under `circleMap z ε`, normalized to total
mass `1` by `(2π)⁻¹`. (For `ε ≤ 0` this reduces to the Dirac mass at `z`.) -/
def circleUnif (z : ℂ) (ε : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ • (volume.restrict (Set.Ico 0 (2 * π))).map (circleMap z ε)

-- line 66
/-- The folded circle measure: the uniform circle measure `circleUnif z ε` pushed into the
closed upper half-plane by `foldH`. For `ε < Im z` this is just the circle measure (it never
leaves `H`); for `z ∈ ℝ` it is the uniform measure on the semicircle `{z + ε e^{iθ} : θ ∈ [0,π]}`
(each half of the circle folds onto the other). This is the measure the paper integrates
against to form circle/semicircle averages of a field. -/
def foldedCircle (z : ℂ) (ε : ℝ) : Measure ℂ := (circleUnif z ε).map foldH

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

/-! ### From `LQGDimension/Existence/AssemblyAux1.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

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
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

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
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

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

/-! ### From `QuantumZipper/Proofs/Probability/BMMoments.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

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
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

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

-- line 23
def cis (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)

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

-- line 85
def one (s : Side) (x ρ : ℝ) : Word := s.select ⟨[(x,ρ)],[]⟩ ⟨[],[(x,ρ)]⟩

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

-- line 133
def realDriver (a : Drive) (s : ℝ) := a.W s.toNNReal

-- line 135
def centered (a : Drive) (t : ℝ≥0) := QuantumZipper.fwdMap a.realDriver t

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

/-! ### From `QuantumZipper/Proofs/Probability/BMExistence.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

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

/-! ### From `MoT/LevRegenDef.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

-- line 23
/-- `(a,b)` is a gap of the closed set `F`: a bounded component of the complement. -/
-- line 24
structure IsGap (F : Set ℝ≥0) (a b : ℝ≥0) : Prop where
  lt : a < b
  left : a ∈ F
  right : b ∈ F
  empty : ∀ t ∈ Ioo a b, t ∉ F

-- line 30
/-- The number of gaps `(a,b)` with `b ≤ t` and `b - a > δ`. (It is finite: at most `t/δ`.) -/
def gapCount (F : Set ℝ≥0) (δ : ℝ) (t : ℝ≥0) : ℕ := {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1}.ncard

-- line 33
/-- Right inverse of a clock, `T_v = inf {t : ℓ_t > v}`. -/
def invR (ℓ : ℝ≥0 → ℝ≥0) (v : ℝ≥0) : ℝ≥0 := sInf {t | v < ℓ t}

-- line 42
/-- A clock of `F` on `[0,∞)`: continuous, nondecreasing, from zero to infinity, and its measure `dℓ` has support exactly `F`. -/
-- line 43
structure IsClock (F : Set ℝ≥0) (ℓ : ℝ≥0 → ℝ≥0) : Prop where
  cont : Continuous ℓ
  mono : Monotone ℓ
  zero : ℓ 0 = 0
  top : Tendsto ℓ atTop atTop
  supp : ∀ t, t ∈ F ↔ ∀ ε, 0 < ε → ℓ (t - ε) < ℓ (t + ε)

-- line 50
/-- Formula (gapclock) of Lemma 2.1: `ℓ_t = Γ(1-β) lim_{δ↓0} δ^β #{gaps (a,b): b ≤ t, b - a > δ}`, locally uniformly in `t`. -/
def GapClock (β : ℝ) (F : Set ℝ≥0) (ℓ : ℝ≥0 → ℝ≥0) : Prop :=
  TendstoLocallyUniformly (fun (δ : ℝ) (t : ℝ≥0) => Real.Gamma (1 - β) * δ ^ β * gapCount F δ t) (fun t => (ℓ t : ℝ)) (𝓝[>] 0)

end MoT.Lev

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

-- line 77
/-- **Quantum boundary length** of `(ℍ, h, 0, ∞)`: on the two open rays, no mass at the mark `0`
(text §4, "We extend by zero mass at the insertion"). -/
def qLen (γ : ℝ) (h : HField) : Measure ℝ := qLenOn γ {0}ᶜ h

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

end MoT

end

end

/-! ### From `MoT/Anc15Def.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

-- line 27
/-- The times (half-plane capacity) at which the right force point of the word `[(0,ρ)]` meets the driver: `{t : V_t = U_t}`. -/
def contactTimes (a : Stage) : Set ℝ≥0 := {t | a.V .right 0 t = a.W t}

-- line 30
/-- `x_s = η(T_s)`, where `T_s` is the right inverse of the clock `ℓ`. -/
def contactPoint (ℓ : ℝ≥0 → ℝ≥0) (a : Stage) (s : ℝ≥0) : ℝ := (a.η (Lev.invR ℓ s)).re

end MoT.Anc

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

-- line 28
/-- The kernel of the half-plane with free boundary, `-log|z-w| - log|z-w̄|`. -/
def kerH (z w : ℂ) : ℝ := -Real.log ‖z - w‖ - Real.log ‖z - star w‖

variable {Ω : Type} [MeasurableSpace Ω]

-- line 88
/-- Potential `∫ K(z,w) σ(dw)` of a measure. -/
def pot (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) (z : ℂ) : ℝ := ∫ w, K z w ∂σ

-- line 94
/-- `K_σ`: "subtract the `σ` average in each variable and add back the double average". -/
def pinKer (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) (z w : ℂ) : ℝ :=
  K z w - pot K σ z - pot K σ w + ∫ u, pot K σ u ∂σ

end MoT.S03F1

end

end

/-! ### From `MoT/SrfRad.lean` -/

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

-- line 99
/-- Text §4.2: the excursion with maximum `0` at time `0`: "given `H = m` put the maximum at zero and
use two independent copies of `m - R^{v,c}` away from it". The maximum is added later. -/
def hat (v c : ℝ) (b : TwoSided) (x : ℝ) : ℝ :=
  if 0 ≤ x then -condPos v c b.2.2 x.toNNReal else -condPos v c b.2.1 (-x).toNNReal

end MoT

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

-- line 25
/-- Covariance of the free field on `ℍ` minus its semicircle averages around `0`. Text §3.2: the
kernel `-log|z-w| - log|z-w̄|` with the pin `2(log⁺|z| + log⁺|w|)`, minus the covariance of two-sided
Brownian motion of variance rate two. -/
def latH (z w : ℂ) : ℝ :=
  -Real.log ‖z - w‖ - Real.log ‖z - star w‖ + 2 * Real.log (max ‖z‖ ‖w‖)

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

-- line 50
/-- The field with radial process `X` and lateral part `Y`. -/
def radField (γ : ℝ) {U : Window} (X : ℝ → ℝ) (Y : Fld U) : Fld U :=
  Y + regular U fun z => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖

-- line 60
/-- The sample space of one field: Brownian motions and lateral field. -/
def fieldSample (U : Window) (G : ℂ → ℂ → ℝ) : Measure (TwoSided × Fld U) :=
  twoSided.prod (gaussField U G)

-- line 72
/-- A bead of maximum `m`. -/
def beadOf (γ c : ℝ) {U : Window} (v : ℝ) (p : (TwoSided × Fld U) × ℝ) : Fld U :=
  radField γ (fun x => p.2 + hat v c p.1.1 x) p.1.2

-- line 76
/-- Intensity of the maximum: text (4.6), `n(H ≥ r) = exp (-2 c r / v)`. -/
def maxInt (v c : ℝ) : Measure ℝ :=
  volume.withDensity fun m => ENNReal.ofReal (2 * c / v * Real.exp (-(2 * c / v) * m))

-- line 82
/-- The measure `n` of text §4.2, §4.3 on fields in `(ℍ; 0, ∞)` whose radial part is the excursion of
drift `±c`: an infinite measure on doubly marked disks. -/
def beadMeasure (γ c : ℝ) : Measure HField :=
  ((fieldSample hWin latH).prod (maxInt 2 c)).map (beadOf γ c 2)

end MoT

end

end

/-! ### From `MoT/Sk15Def.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

-- line 30
/-- The law of the forward chord with one force `w - 2` on the right of `0`. -/
def fwdLaw (γ w : ℝ) : Measure Stage := stageLaw (γ ^ 2) (.one .right 0 (w - 2))

-- line 33
/-- `ℓ` is **the local time of the contacts** (the zeros of `V - U`) of the chord `SLE_k(0; w-2)`, normalized by the count of gaps, of index
`(1-p)/2`, `p = 2w/k`. By `GapClock` it is unique up to a null set. -/
-- line 35
structure ContactClock (γ w : ℝ) (ℓ : Stage → ℝ≥0 → ℝ≥0) : Prop where
  meas : ∀ t, AEMeasurable (fun a => ℓ a t) (fwdLaw γ w)
  clock : ∀ᵐ a ∂fwdLaw γ w,
    Lev.IsClock (contactTimes a) (ℓ a) ∧ Lev.GapClock ((1 - 2 * w / γ ^ 2) / 2) (contactTimes a) (ℓ a)

-- line 40
/-- `T_s`, the right inverse of the clock. -/
def cT (ℓ : Stage → ℝ≥0 → ℝ≥0) (a : Stage) (s : ℝ≥0) : ℝ≥0 := Lev.invR (ℓ a) s

-- line 43
/-- `x_s = η(T_s)`. -/
def cX (ℓ : Stage → ℝ≥0 → ℝ≥0) (a : Stage) (s : ℝ≥0) : ℝ := contactPoint (ℓ a) a s

-- line 46
/-- `f_v = g_{T_v} - U_{T_v}` on the real line to the right of `x_v`. -/
def contactChart (ℓ : Stage → ℝ≥0 → ℝ≥0) (a : Stage) (v : ℝ≥0) (x : ℝ) : ℝ := (a.centered (cT ℓ a v) x).re

-- line 49
/-- The driver, the force points and the trace, stopped at the time `t`. -/
def stopStage (a : Stage) (t : ℝ≥0) : Stage where
  W u := a.W (min t u)
  V s i u := a.V s i (min t u)
  life := a.life
  η u := a.η (min t u)

end MoT.Sk15

end

end

/-! ### From `MoT/Num/N14Def.lean` -/

section

run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
open private Lean.Meta.Match.matcherExt from Lean.Meta.Match.Match in
run_cmd Lean.modifyEnv (Lean.Meta.Match.matcherExt.setState · {})

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

-- line 20
/-- `c = γ/2 - w/γ`. -/
def cExp (γ w : ℝ) : ℝ := γ / 2 - w / γ
-- line 22
/-- `a = 2c/γ`. -/
def aExp (γ w : ℝ) : ℝ := 1 - 2 * w / γ ^ 2
-- line 24
/-- `d = cQ - c²`. -/
def dExp (γ w : ℝ) : ℝ := cExp γ w * (2 / γ + γ / 2) - cExp γ w ^ 2
-- line 26
/-- `q = 1 - d`. -/
def qExp (γ w : ℝ) : ℝ := 1 - dExp γ w

-- line 29
/-- `K_L = n_w(L > 1)`, the bank constant of `eq:tails`. -/
def bankK (γ w : ℝ) : ℝ := (beadMeasure γ (cExp γ w) {h | 1 < bankTotal γ h .left}).toReal

-- line 32
/-- `E`: the real contacts of the chord in `(0,∞)`. -/
def contacts (a : Stage) : Set ℝ := {x | 0 < x ∧ ∃ t : ℝ≥0, a.η t = (x : ℂ)}

-- line 35
/-- `(l,r)` is a gap of `E` on the positive ray. -/
def RealGap (E : Set ℝ) (l r : ℝ) : Prop :=
  0 ≤ l ∧ l < r ∧ (l = 0 ∨ l ∈ E) ∧ r ∈ E ∧ Disjoint (Ioo l r) E

-- line 39
/-- The normalized count of `eq:realcount` at level `ε`: a mass at the left end of each gap with `ν_h > ε`. -/
def countMeas (γ w : ℝ) (E : Set ℝ) (h : HField) (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (ε ^ aExp γ w / bankK γ w) •
    Measure.sum (fun g : {g : ℝ × ℝ // RealGap E g.1 g.2 ∧ ENNReal.ofReal ε < qLen γ h (Ioo g.1 g.2)} =>
      Measure.dirac g.1.1)

-- line 45
/-- `m` is the limit of the counts on the open set `J`: vague convergence, the counts finite on compact sets. -/
-- line 46
structure IsCountLimit (γ w : ℝ) (J E : Set ℝ) (h : HField) (m : Measure ℝ) : Prop where
  supp : m Jᶜ = 0
  fin : ∀ K, IsCompact K → K ⊆ J → m K < ⊤ ∧ ∀ ε : ℝ, 0 < ε → countMeas γ w E h ε K < ⊤
  lim : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ J →
    Tendsto (fun ε => ∫ x, φ x ∂countMeas γ w E h ε) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂m))

-- line 52
/-- `m_h` on `J`; zero where the limit does not exist. -/
def mLim (γ w : ℝ) (J E : Set ℝ) (h : HField) : Measure ℝ :=
  if H : ∃ m, IsCountLimit γ w J E h m then H.choose else 0

-- line 56
/-- `G_R`: the free field on `ℍ` pinned on the semicircle of radius `R`. -/
def fieldR (R : ℝ) : Measure HField :=
  gaussField hWin (S03F1.pinKer S03F1.kerH (QuantumZipper.foldedCircle 0 R))

-- line 60
/-- `∫ φ dΛ_E = R^{-c²} E ∫ φ dm_{G_R}`, `eq:conformalmean`. -/
def lam (γ w : ℝ) (J E : Set ℝ) (R : ℝ) (φ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ (-(cExp γ w ^ 2))) * ∫⁻ h, ∫⁻ x, φ x ∂mLim γ w J E h ∂fieldR R

end MoT.N14

end

end
