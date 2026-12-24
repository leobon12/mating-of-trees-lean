import MoT.Pf.S27_F3l

/-!
# 27.F3: the marked process after stopping times and between passages

The typed statements of 27.F3 whose proofs carry other argument orders are restated here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

/-- **F3(a).** A filtration for the marked process exists. -/
theorem f3_marked_filtration (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t))
    (hD : HasMarks K X D P) :
    ∃ 𝓕 : Filtration ℝ≥0 mΩ, IsMarkedFilt 𝓕 X D P :=
  f3_marked_filtration_aux hp hX hXm hD

/-- **F3(a).** Strong Markov property of the marked process at a finite stopping time. -/
theorem f3_strong_markov (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P)
    {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsMarkedFilt 𝓕 X D P) (S : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω))
        (fun ω => markedAfter (path X ω) (fun r => D r ω) 0) P P ∧
      Indep hS.measurableSpace
        (MeasurableSpace.comap (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω)) inferInstance) P :=
  f3_strong_markov_aux hp hX hD h𝓕 S hS

/-- **F3(a).** The pieces of the marked path between the passages of increasing depths are independent. -/
theorem f3_pieces_indep (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) (y : ℕ → ℝ)
    (hy0 : y 0 = 0) (hy : StrictMono y) :
    iIndepFun (fun n ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) (y n))
      (lineTime (path X ω) (y (n + 1)))) P :=
  f3_pieces_indep_aux hp hX hD y hy0 hy

/-- **F3(a).** Two pieces of equal depth have the same law. -/
theorem f3_pieces_ident (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) (a a' d : ℝ)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hd : 0 ≤ d) :
    IdentDistrib
      (fun ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) a) (lineTime (path X ω) (a + d)))
      (fun ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) a') (lineTime (path X ω) (a' + d))) P P :=
  f3_pieces_ident_aux hp hX hD a a' d ha ha' hd

end MoT.Pf.S27_F3
