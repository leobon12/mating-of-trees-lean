import MoT.POIA

/-!
# Section 2, piece B1a: Poisson processes, construction and Laplace formula

The construction, the Laplace functional, the uniqueness of the law, restriction, images and sums are in `MoT/POIA.lean`
(`MoT.POIA.exists_poisson_type`, `laplace`, `identDistrib`, `iIndepFun_restrict`, `isPoisson_map`, `isPoisson_add`,
`isPoisson_sum`). Here: the existence statement in the words of `LevOpen`, and the two consequences in which the
measurability of the process needs no hypothesis (countably generated space of points).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Pf.S02_B1a

/-- A Poisson process with a given σ-finite intensity exists (as a random measure). -/
theorem exists_poisson {S : Type} [MeasurableSpace S] (M : Measure S) [SigmaFinite M] :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (N : Ω' → Measure S), IsProbabilityMeasure P ∧ Measurable N ∧
      IsPoisson N M P :=
  MoT.POIA.exists_poisson M

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
  {N : Ω → Measure S} {M : Measure S} [SigmaFinite M] {P : Measure Ω}

/-- The law of a Poisson process is determined by its intensity. -/
theorem identDistrib_of_isPoisson {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {N' : Ω' → Measure S}
    (h : IsPoisson N M P) (h' : IsPoisson N' M P') : IdentDistrib N N' P P' :=
  MoT.POIA.identDistrib h h' (MoT.POIA.aemeasurable h) (MoT.POIA.aemeasurable h')

/-- The restrictions of a Poisson process to disjoint sets are independent. -/
theorem iIndepFun_restrict (h : IsPoisson N M P) {ι : Type*} {A : ι → Set S} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) : iIndepFun (fun i ω => (N ω).restrict (A i)) P :=
  MoT.POIA.iIndepFun_restrict h (MoT.POIA.aemeasurable h) hA hd

end MoT.Pf.S02_B1a
