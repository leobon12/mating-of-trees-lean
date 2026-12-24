import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.S25FieldsData
import LQGMetric.Field.ZeroBoundaryAffine
import LQGMetric.Field.GFFInvariance
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# The zero-boundary field on finitely many disjoint disks

The dual Dirichlet norm adds over separated pieces, so the restrictions of a zero-boundary field
on a union of disjoint disks to the single disks are independent, and each, read in the
coordinates of its disk, is a zero-boundary field on the disk of radius six.
-/

namespace MoT.Pf.S23_P5a

open MeasureTheory ProbabilityTheory Filter Topology Metric Set TopologicalSpace
open LQGMetric QuantumZipper QuantumZipper.K3 InteractingSLE.LocalSets
open IGBlueprint IGBlueprint.Lib.N21_3
open scoped ENNReal

/-! ## The dual norm over two separated pieces -/

lemma energy_on_add {V C : Set ℂ} (hC : IsOpen C) (hVC : IsOpen (V \ C)) (hCV : C ⊆ V)
    {f g h : ℂ → ℝ} (hf : f ∈ zeroSpace V)
    (hg : ∀ z ∈ C, fderiv ℝ g z = fderiv ℝ f z) (hh : ∀ z ∈ V \ C, fderiv ℝ h z = fderiv ℝ f z) :
    dirichletEnergyOn V f = dirichletEnergyOn C g + dirichletEnergyOn (V \ C) h := by
  have hi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
    have c : HasCompactSupport fun z => ‖fderiv ℝ f z‖ ^ 2 :=
      (hf.2.1.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
    have d : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 :=
      (hf.1.continuous_fderiv (by simp)).norm.pow 2
    exact d.integrable_of_hasCompactSupport c
  have hV : V = C ∪ V \ C := (union_sdiff_cancel hCV).symm
  have e1 : ∫ z in C, ‖fderiv ℝ g z‖ ^ 2 = ∫ z in C, ‖fderiv ℝ f z‖ ^ 2 :=
    setIntegral_congr_fun hC.measurableSet fun z hz => by rw [hg z hz]
  have e2 : ∫ z in V \ C, ‖fderiv ℝ h z‖ ^ 2 = ∫ z in V \ C, ‖fderiv ℝ f z‖ ^ 2 :=
    setIntegral_congr_fun hVC.measurableSet fun z hz => by rw [hh z hz]
  unfold dirichletEnergyOn
  rw [e1, e2, ← mul_add, ← setIntegral_union disjoint_sdiff_self_right hVC.measurableSet
    hi.integrableOn hi.integrableOn, ← hV]

lemma le_dualNormSq {D : Set ℂ} {μ : Measure ℂ} {f : ℂ → ℝ} (_hD : IsOpen D)
    (hf : f ∈ zeroSpace D) :
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2 / dirichletEnergyOn D f) ≤
      dualNormSq D (zeroSpace D) μ := by
  by_cases hE : 0 < dirichletEnergyOn D f
  · exact le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace D | 0 < dirichletEnergyOn D g}) =>
      ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn D g)) f ⟨hf, hE⟩
  · have h0 : dirichletEnergyOn D f = 0 :=
      le_antisymm (not_lt.1 hE) (by unfold dirichletEnergyOn; positivity)
    simp [h0]

lemma integral_eq_zero_of_energy {D : Set ℂ} {μ : Measure ℂ} {f : ℂ → ℝ} (hD : IsOpen D)
    (hf : f ∈ zeroSpace D) (hμ : μ Dᶜ = 0) (hE : dirichletEnergyOn D f = 0) :
    ∫ x, f x ∂μ = 0 := by
  have hzero := zeroSpace_eq_zero_of_energy_zero hD hf.1 hf.2.1 hf.2.2 hE
  have hae : ∀ᵐ z ∂μ, z ∈ D := by rw [ae_iff]; simpa [compl_def] using hμ
  exact integral_eq_zero_of_ae (hae.mono fun z hz => hzero z hz)

lemma integrable_zeroSpace {D : Set ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ] {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace D) : Integrable f μ :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2.1

lemma dualNormSq_add_pieces {V C : Set ℂ} (hC : IsOpen C) (hCV : C ⊆ V)
    (hVC : IsOpen (V \ C)) {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ Cᶜ = 0) (hν : ν (V \ C)ᶜ = 0) :
    dualNormSq V (zeroSpace V) (μ + ν) =
      dualNormSq C (zeroSpace C) μ + dualNormSq (V \ C) (zeroSpace (V \ C)) ν := by
  set D := V \ C with hDdef
  have hDV : D ⊆ V := sdiff_subset
  have hVD : V \ D = C := by rw [hDdef, sdiff_sdiff_cancel_left hCV]
  have hV : IsOpen V := by rw [← union_sdiff_cancel hCV]; exact hC.union hVC
  have haeμ : ∀ᵐ z ∂μ, z ∈ C := by rw [ae_iff]; simpa [compl_def] using hμ
  have haeν : ∀ᵐ z ∂ν, z ∈ D := by rw [ae_iff]; simpa [compl_def] using hν
  have hdisj : ∀ z, z ∈ C → z ∉ D := fun z hz hzD => hzD.2 hz
  refine le_antisymm (iSup₂_le fun f hf => ?_) ?_
  · have hfV : f ∈ zeroSpace V := hf.1
    set g := C.indicator f with hg
    set h := D.indicator f with hh
    have hgC : g ∈ zeroSpace C := indicator_mem_zeroSpace hC hVC hfV
    have hhD : h ∈ zeroSpace D :=
      indicator_mem_zeroSpace (V := V) (C := D) hVC (by rw [hVD]; exact hC) hfV
    have hA : ∫ x, f x ∂(μ + ν) = (∫ x, g x ∂μ) + ∫ x, h x ∂ν := by
      rw [integral_add_measure (integrable_zeroSpace hfV) (integrable_zeroSpace hfV)]
      congr 1
      · exact integral_congr_ae (haeμ.mono fun z hz => (indicator_of_mem hz f).symm)
      · exact integral_congr_ae (haeν.mono fun z hz => (indicator_of_mem hz f).symm)
    have hE : dirichletEnergyOn V f = dirichletEnergyOn C g + dirichletEnergyOn D h := by
      refine energy_on_add hC hVC hCV hfV (fun z hz => ?_) (fun z hz => ?_)
      · have : g =ᶠ[𝓝 z] f := by
          filter_upwards [hC.mem_nhds hz] with y hy using indicator_of_mem hy f
        exact this.fderiv_eq
      · have : h =ᶠ[𝓝 z] f := by
          filter_upwards [hVC.mem_nhds hz] with y hy using indicator_of_mem hy f
        exact this.fderiv_eq
    refine le_trans ?_ (add_le_add (le_dualNormSq hC hgC) (le_dualNormSq hVC hhD))
    have x0 : 0 ≤ dirichletEnergyOn C g := by unfold dirichletEnergyOn; positivity
    have y0 : 0 ≤ dirichletEnergyOn D h := by unfold dirichletEnergyOn; positivity
    rw [hA, hE, ← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) x0) (div_nonneg (sq_nonneg _) y0)]
    refine ENNReal.ofReal_le_ofReal ?_
    set x := dirichletEnergyOn C g with hx
    set y := dirichletEnergyOn D h with hy
    set A := ∫ x, g x ∂μ with hAd
    set B := ∫ x, h x ∂ν with hBd
    rcases x0.eq_or_lt with h0 | hx0
    · have : A = 0 := integral_eq_zero_of_energy hC hgC hμ h0.symm
      simp [this, ← h0]
    rcases y0.eq_or_lt with h0 | hy0
    · have : B = 0 := integral_eq_zero_of_energy hVC hhD hν h0.symm
      simp [this, ← h0]
    have key : A ^ 2 / x + B ^ 2 / y - (A + B) ^ 2 / (x + y) =
        (A * y - B * x) ^ 2 / (x * y * (x + y)) := by
      field_simp
      ring
    have : 0 ≤ (A * y - B * x) ^ 2 / (x * y * (x + y)) := by positivity
    linarith
  · have h0C : (0 : ℂ → ℝ) ∈ zeroSpace C :=
      ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
    have h0D : (0 : ℂ → ℝ) ∈ zeroSpace D :=
      ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
    have le_all : ∀ (E : Set ℂ) (ρ : Measure ℂ), dualNormSq E (zeroSpace E) ρ ≤
        ⨆ f ∈ zeroSpace E, ENNReal.ofReal ((∫ x, f x ∂ρ) ^ 2 / dirichletEnergyOn E f) := by
      intro E ρ
      refine iSup₂_le fun f hf => ?_
      exact le_iSup₂ (f := fun g (_ : g ∈ zeroSpace E) =>
        ENNReal.ofReal ((∫ x, g x ∂ρ) ^ 2 / dirichletEnergyOn E g)) f hf.1
    refine le_trans (add_le_add (le_all C μ) (le_all D ν)) ?_
    refine ENNReal.biSup_add_biSup_le ⟨0, h0C⟩ ⟨0, h0D⟩ fun g hg h hh => ?_
    set x := dirichletEnergyOn C g with hx
    set y := dirichletEnergyOn D h with hy
    set A := ∫ x, g x ∂μ with hA
    set B := ∫ x, h x ∂ν with hB
    have x0 : 0 ≤ x := by rw [hx]; unfold dirichletEnergyOn; positivity
    have y0 : 0 ≤ y := by rw [hy]; unfold dirichletEnergyOn; positivity
    set a := A / x with ha
    set b := B / y with hb
    have e1 : a * A = A ^ 2 / x := by rw [ha]; ring
    have e2 : b * B = B ^ 2 / y := by rw [hb]; ring
    have e3 : a ^ 2 * x = A ^ 2 / x := by
      rcases x0.eq_or_lt with h0 | h0
      · simp [ha, ← h0]
      · rw [ha]; field_simp
    have e4 : b ^ 2 * y = B ^ 2 / y := by
      rcases y0.eq_or_lt with h0 | h0
      · simp [hb, ← h0]
      · rw [hb]; field_simp
    set f : ℂ → ℝ := fun z => a * g z + b * h z with hf
    have hfV : f ∈ zeroSpace V := by
      refine ⟨(contDiff_const.mul hg.1).add (contDiff_const.mul hh.1),
        (hg.2.1.mul_left).add (hh.2.1.mul_left), ?_⟩
      refine (tsupport_add _ _).trans (union_subset ?_ ?_)
      · exact (tsupport_mul_subset_right.trans hg.2.2).trans hCV
      · exact (tsupport_mul_subset_right.trans hh.2.2).trans hDV
    have gD : ∀ z ∈ D, z ∉ tsupport g := fun z hz hzg => hdisj z (hg.2.2 hzg) hz
    have hC' : ∀ z ∈ C, z ∉ tsupport h := fun z hz hzh => hdisj z hz (hh.2.2 hzh)
    have hint : ∫ x, f x ∂(μ + ν) = a * A + b * B := by
      rw [integral_add_measure (integrable_zeroSpace hfV) (integrable_zeroSpace hfV)]
      congr 1
      · rw [hA, ← integral_const_mul]
        refine integral_congr_ae (haeμ.mono fun z hz => ?_)
        simp only [hf, image_eq_zero_of_notMem_tsupport (hC' z hz), mul_zero, add_zero]
      · rw [hB, ← integral_const_mul]
        refine integral_congr_ae (haeν.mono fun z hz => ?_)
        simp only [hf, image_eq_zero_of_notMem_tsupport (gD z hz), mul_zero, zero_add]
    have hfd : ∀ z, fderiv ℝ f z = a • fderiv ℝ g z + b • fderiv ℝ h z := by
      intro z
      have dg : DifferentiableAt ℝ g z := hg.1.differentiable (by simp) z
      have dh : DifferentiableAt ℝ h z := hh.1.differentiable (by simp) z
      exact ((dg.hasFDerivAt.const_mul a).add (dh.hasFDerivAt.const_mul b)).fderiv
    have part : ∀ (E : Set ℂ) (c : ℝ) (k : ℂ → ℝ), IsOpen E →
        (∀ z ∈ E, fderiv ℝ f z = c • fderiv ℝ k z) →
        dirichletEnergyOn E f = c ^ 2 * dirichletEnergyOn E k := by
      intro E c k hE hk
      have : ∫ z in E, ‖fderiv ℝ f z‖ ^ 2 = c ^ 2 * ∫ z in E, ‖fderiv ℝ k z‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hE.measurableSet fun z hz => ?_
        simp only [hk z hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      unfold dirichletEnergyOn
      rw [this]; ring
    have hE : dirichletEnergyOn V f = a * A + b * B := by
      have s := energy_on_add hC hVC hCV hfV (g := f) (h := f) (fun _ _ => rfl) (fun _ _ => rfl)
      rw [s, part C a g hC fun z hz => by
          rw [hfd z, fderiv_of_notMem_tsupport ℝ (hC' z hz), smul_zero, add_zero],
        part (V \ C) b h hVC fun z hz => by
          rw [hfd z, fderiv_of_notMem_tsupport ℝ (gD z hz), smul_zero, zero_add],
        ← hDdef, ← hx, ← hy, e3, e4, e1, e2]
    have p0 : 0 ≤ A ^ 2 / x := div_nonneg (sq_nonneg _) x0
    have q0 : 0 ≤ B ^ 2 / y := div_nonneg (sq_nonneg _) y0
    have val : (∫ x, f x ∂(μ + ν)) ^ 2 / dirichletEnergyOn V f = A ^ 2 / x + B ^ 2 / y := by
      rw [hint, hE, e1, e2, sq, mul_self_div_self]
    rw [← ENNReal.ofReal_add p0 q0, ← val]
    exact le_dualNormSq hV hfV

/-- The dual norm adds over two separated pieces. -/
lemma dualNormSq_add_of_pieces {V C : Set ℂ} (hC : IsOpen C) (hCV : C ⊆ V)
    (hVC : IsOpen (V \ C)) {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ Cᶜ = 0) (hν : ν (V \ C)ᶜ = 0) :
    dualNormSq V (zeroSpace V) (μ + ν) =
      dualNormSq V (zeroSpace V) μ + dualNormSq V (zeroSpace V) ν := by
  have hVD : V \ (V \ C) = C := sdiff_sdiff_cancel_left hCV
  rw [dualNormSq_add_pieces hC hCV hVC hμ hν,
    dualNormSq_eq_of_isClopen hC hCV hVC hμ,
    dualNormSq_eq_of_isClopen (V := V) hVC sdiff_subset (by rw [hVD]; exact hC) hν]

/-! ## The covariance of test functions on pieces -/

section

variable {V : Opens ℂ} (hV : ZBAdmissible V) {C : Set ℂ} (hC : IsOpen C) (hCV : C ⊆ V)
  (hVC : IsOpen ((V : Set ℂ) \ C))

include hV hC hCV hVC in
/-- Test functions on separated pieces are uncorrelated. -/
lemma zeroGFFTestCov_eq_zero_of_pieces (φ ψ : TestOn V) (hφ : tsupport φ ⊆ C)
    (hψ : tsupport ψ ⊆ (V : Set ℂ) \ C) : zeroGFFTestCov V φ ψ = 0 := by
  have zero : ∀ μ ν : Measure ℂ, IsAdmissibleDual V (zeroSpace V) μ →
      IsAdmissibleDual V (zeroSpace V) ν → μ Cᶜ = 0 → ν ((V : Set ℂ) \ C)ᶜ = 0 →
      dualCov V (zeroSpace V) μ ν = 0 := by
    intro μ ν aμ aν hμ hν
    have := aμ.1
    have := aν.1
    unfold dualCov
    rw [dualNormSq_add_of_pieces hC hCV hVC hμ hν, ENNReal.toReal_add aμ.2.2.ne aν.2.2.ne]
    ring
  have p : testMeasPos φ Cᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hφ) (testMeasPos_compl_tsupport φ)
  have n : testMeasNeg φ Cᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hφ) (testMeasNeg_compl_tsupport φ)
  have p' : testMeasPos ψ ((V : Set ℂ) \ C)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hψ) (testMeasPos_compl_tsupport ψ)
  have n' : testMeasNeg ψ ((V : Set ℂ) \ C)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hψ) (testMeasNeg_compl_tsupport ψ)
  unfold zeroGFFTestCov
  rw [zero _ _ (hV φ).1 (hV ψ).1 p p', zero _ _ (hV φ).1 (hV ψ).2 p n',
    zero _ _ (hV φ).2 (hV ψ).1 n p', zero _ _ (hV φ).2 (hV ψ).2 n n']
  ring

end

lemma zeroGFFTestCov_piece {V C : Set ℂ} (hC : IsOpen C) (hCV : C ⊆ V)
    (hVC : IsOpen (V \ C)) {φ ψ : ℂ → ℝ}
    (cφ : ∀ μ, (μ = testMeasPos φ ∨ μ = testMeasNeg φ) → μ Cᶜ = 0)
    (cψ : ∀ μ, (μ = testMeasPos ψ ∨ μ = testMeasNeg ψ) → μ Cᶜ = 0) :
    zeroGFFTestCov V φ ψ = zeroGFFTestCov C φ ψ := by
  unfold zeroGFFTestCov
  rw [dualCov_eq_of_isClopen hC hCV hVC (cφ _ (.inl rfl)) (cψ _ (.inl rfl)),
    dualCov_eq_of_isClopen hC hCV hVC (cφ _ (.inl rfl)) (cψ _ (.inr rfl)),
    dualCov_eq_of_isClopen hC hCV hVC (cφ _ (.inr rfl)) (cψ _ (.inl rfl)),
    dualCov_eq_of_isClopen hC hCV hVC (cφ _ (.inr rfl)) (cψ _ (.inr rfl))]

end MoT.Pf.S23_P5a
