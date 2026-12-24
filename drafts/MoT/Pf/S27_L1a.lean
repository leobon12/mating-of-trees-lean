import MoT.SrfPoisson
import MoT.SrfChain
import MoT.POIAC

/-!
The points of the sampling construction `poissonSeq μ` form a Poisson random measure of intensity `μ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_L1

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem measurableSet_some {A : Set X} (hA : MeasurableSet A) : MeasurableSet (some '' A : Set (Option X)) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)

/-- The Dirac mass at the image of an occupied entry, on a set. -/
theorem elim_dirac (f : X → Y) (o : Option X) {A : Set Y} (hA : MeasurableSet A) :
    (o.elim 0 fun x => Measure.dirac (f x)) A = (some '' (f ⁻¹' A) : Set (Option X)).indicator 1 o := by
  cases o with
  | none =>
    rw [indicator_of_notMem (by simp)]
    rfl
  | some x =>
    show Measure.dirac (f x) A = _
    rw [Measure.dirac_apply' _ hA]
    by_cases h : f x ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (show (some x : Option X) ∈ some '' (f ⁻¹' A) from ⟨x, h, rfl⟩)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem]
      rintro ⟨y, hy, he⟩
      exact h (Option.some.inj he ▸ hy)

theorem measurable_sum_dirac {f : X → Y} (hf : Measurable f) :
    Measurable fun r : ℕ → Option X => Measure.sum fun n => (r n).elim 0 fun x => Measure.dirac (f x) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [Measure.sum_apply _ hA, elim_dirac f _ hA]
  exact Measurable.tsum fun n =>
    (measurable_one.indicator (measurableSet_some (hf hA))).comp (measurable_pi_apply n)

theorem sum_dirac_map {f : X → Y} (hf : Measurable f) (r : ℕ → Option X) :
    (pointMeasure r).map f = Measure.sum fun n => (r n).elim 0 fun x => Measure.dirac (f x) := by
  unfold pointMeasure
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext n
  cases r n with
  | none => exact Measure.map_zero f
  | some x => exact Measure.map_dirac' hf x

theorem measurable_pointMeasure : Measurable (pointMeasure : (ℕ → Option X) → Measure X) :=
  measurable_sum_dirac (f := id) measurable_id

theorem smul_prb [Inhabited X] (m : Measure X) [IsFiniteMeasure m] :
    ((m univ).toNNReal : ℝ≥0∞) • prb m = m := by
  have ht : m univ ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.coe_toNNReal ht]
  by_cases h0 : m univ = 0
  · rw [h0, zero_smul, Measure.measure_univ_eq_zero.1 h0]
  · unfold prb
    rw [ite_eq_right (not_or.2 ⟨h0, ht⟩), smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]

theorem pointMeasure_samplePoints (ω : PoissonSample X) :
    pointMeasure (samplePoints ω) = Measure.sum fun i => POIA.piece (ω i) := by
  refine Measure.ext fun A hA => ?_
  let F : ℕ × ℕ → ℝ≥0∞ := fun q => (if q.2 < (ω q.1).1 then Measure.dirac ((ω q.1).2 q.2) else 0) A
  have h1 : pointMeasure (samplePoints ω) A = ∑' n, F (Nat.pairEquiv.symm n) := by
    unfold pointMeasure
    rw [Measure.sum_apply _ hA]
    refine tsum_congr fun n => ?_
    show (samplePoints ω n |>.elim 0 Measure.dirac) A = _
    have e : Nat.pairEquiv.symm n = Nat.unpair n := rfl
    simp only [F, e, samplePoints]
    split_ifs <;> rfl
  rw [h1, Nat.pairEquiv.symm.tsum_eq F, ENNReal.tsum_prod', Measure.sum_apply _ hA]
  refine tsum_congr fun i => ?_
  unfold POIA.piece
  rw [Measure.sum_apply _ hA]

theorem isPoisson_poissonSeq [Inhabited X] (μ : Measure X) [SFinite μ] :
    Lev.IsPoisson pointMeasure μ (poissonSeq μ) := by
  have h := POIA.isPoisson_sample (fun i => (sfiniteSeq μ i univ).toNNReal) (fun i => prb (sfiniteSeq μ i))
  have e : (Measure.sum fun i => ((sfiniteSeq μ i univ).toNNReal : ℝ≥0∞) • prb (sfiniteSeq μ i)) = μ := by
    conv_rhs => rw [← sum_sfiniteSeq μ]
    congr 1
    funext i
    exact smul_prb _
  rw [e] at h
  refine POIA.of_identDistrib (N := fun ω : PoissonSample X => Measure.sum fun i => POIA.piece (ω i))
    (P := poissonSample μ) h ?_
  have e2 : (fun ω : PoissonSample X => Measure.sum fun i => POIA.piece (ω i)) =
      fun ω => pointMeasure (samplePoints ω) := funext fun ω => (pointMeasure_samplePoints ω).symm
  rw [e2]
  refine ⟨(measurable_pointMeasure.comp measurable_samplePoints).aemeasurable,
    measurable_pointMeasure.aemeasurable, ?_⟩
  unfold poissonSeq
  rw [Measure.map_map measurable_pointMeasure measurable_samplePoints]
  rfl

end MoT.Pf.S27_L1
