import MoT.S10

/-!
# Statement 10.1: equal lengths on a finite slit (text Lemma 10.1, `l:ordinarymatch`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (pathOf drive revMapBdry zeroMinus zeroPlus)
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

open S10

/-- **Lemma 10.1** (`paper/parts/12a-seam.tex`, with its preparation from "Fix a deterministic `T > 0`").
Let `U = γ B`, `T > 0`, let `G` be a free field on `ℍ` independent of `B` and `H` the pullback of
`G + (2/γ) log|z|` by the centered reverse map `F_{0,T}`, plus a constant `c`. Almost surely, simultaneously
for all `0 ≤ t ≤ T`, `ν_H([a_t, 0]) = ν_H([0, b_t])`, where `a_t ≤ 0 ≤ b_t` are the two real preimages of the
launch of the slit of `F_{0,t}`, both zero at `t = 0`. That there are exactly two preimages, one on each side,
and that the lengths are finite, and positive for `t > 0`, are parts of the statement.

Differences from the text: instead of the pin by the density `σ` any constant `c` is allowed, also a random
one which is not assumed measurable; the pin of the text is one choice. This is the statement of
`MoT.S10.equal_lengths`, repeated here so that the list of numbered statements is complete. -/
theorem anc_10_1 {γ T : ℝ} (hγ : γ ∈ Ioo 0 2) (hT : 0 < T) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {G : Ω → HField}
    (hB : IsBrownianReal B P) (hG : S03F1.IsFree hWin S03F1.kerH P G)
    (hBG : IndepFun (pathOf B) G P) (c : Ω → ℝ) :
    ∀ᵐ ω ∂P,
      zeroMinus (drive (γ ^ 2) B ω) 0 = 0 ∧ zeroPlus (drive (γ ^ 2) B ω) 0 = 0 ∧
      (∀ t ∈ Ioc 0 T, zeroMinus (drive (γ ^ 2) B ω) t < 0 ∧ 0 < zeroPlus (drive (γ ^ 2) B ω) t ∧
        ∀ x : ℝ, revMapBdry (drive (γ ^ 2) B ω) t x = 0 ↔
          x = zeroMinus (drive (γ ^ 2) B ω) t ∨ x = zeroPlus (drive (γ ^ 2) B ω) t) ∧
      ∀ t ∈ Icc 0 T,
        qLen γ (shift (slitField γ (drive (γ ^ 2) B ω) T (G ω)) (c ω))
            (Icc (zeroMinus (drive (γ ^ 2) B ω) t) 0) =
          qLen γ (shift (slitField γ (drive (γ ^ 2) B ω) T (G ω)) (c ω))
            (Icc 0 (zeroPlus (drive (γ ^ 2) B ω) t)) ∧
        qLen γ (shift (slitField γ (drive (γ ^ 2) B ω) T (G ω)) (c ω))
            (Icc (zeroMinus (drive (γ ^ 2) B ω) t) 0) < ⊤ ∧
        (0 < t → 0 < qLen γ (shift (slitField γ (drive (γ ^ 2) B ω) T (G ω)) (c ω))
            (Icc (zeroMinus (drive (γ ^ 2) B ω) t) 0)) :=
  MoT.S10.equal_lengths hγ hT hB hG hBG c

end MoT.Anc
