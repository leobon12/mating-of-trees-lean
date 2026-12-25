import MoT.Num.N23_5l_Plane
import MoT.Num.N23_5
import MoT.Num.N23_Chord

/-! # Lemma 23.5, complete: both sentences, with one constant

Text: "On compact interior parts of an independent ordinary chord, `M_h = c_k ν_h` for some deterministic `0 < c_k < ∞`, where `ν_h` is
ordinary bank length from either side. It suffices that locally the field is an independent GFF up to a continuous addition."

`n23_5_exists` is the first sentence, with the content measure of the chord in the conclusion. `n23_5_local` is the second one.
`lemma_23_5` gives them and `n23_5` with one constant. They rest on `n23_5` and on `chord_content` (the content of the chord exists). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23

open Local

/-- **Lemma 23.5, all parts with one constant** `c`: the statement `n23_5` (`StepAt`), the first sentence (`ExistsAt`) and the second one
(`LocalAt`). -/
theorem lemma_23_5 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∃ c : ℝ≥0, 0 < c ∧ StepAt γ c ∧ ExistsAt γ c ∧ LocalAt γ c := by
  obtain ⟨c, hc, h⟩ := n23_5 γ hγ
  obtain ⟨m, hm⟩ := chord_content γ hγ
  exact ⟨c, hc, h, existsAt_of_step h ⟨m, hm.2.1⟩, localAt_of hγ h hm⟩

/-- **Lemma 23.5, first sentence.** There is a constant `c > 0`, depending only on `γ`, such that for the free field `g` of the plane, an
independent chord `A` and any continuous addition `φ` (which may depend on both), almost surely: the chord has a content measure `m`; the
approximations of the chaos of `g + φ` over `m` converge vaguely in `ℍ` to a measure `M`; one measure `ν` is the quantum length of the chord
from both sides; and `M = c ν` on the interior times of the chord. -/
theorem n23_5_exists (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → PlaneField) (A : Ω → Curve) (φ : Ω → ℂ → ℝ),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P → (∀ x, Continuous (φ x)) →
      ∀ᵐ x ∂P, ∃ m : Measure ℝ, IsContentMeasure (dim γ) (A x) m ∧
        ∃ (M : Measure ℂ) (ν : Measure ℝ),
          QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x + regular ⊤ (φ x)) (m.map (point (A x)))) M ∧
          Sfc.IsCommonLength γ (g x + regular ⊤ (φ x)) (A x) ν ∧
          M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point (A x)) := by
  obtain ⟨c, hc, -, h, -⟩ := lemma_23_5 γ hγ
  exact ⟨c, hc, h⟩

/-- **Lemma 23.5, second sentence.** There is a constant `c > 0`, depending only on `γ`, with the following property. Let `V` be an open part of
`ℍ`, `k` a random field on `V` which is locally a free field plus a continuous function (`Anc.LocGFF`), and `A` an independent chord. Then
almost surely the chord has a content measure `m`, and for all open `W ⊆ V` and all continuous `φ` on `W` at once (they may depend on `k` and
`A`), for the field `k + φ` on `W`: the approximations of the chaos over `m` converge vaguely in `W` to a measure `M`; the part of the chord in `W` has
a quantum length `ν`, the same from both sides; and `M = c ν`. -/
theorem n23_5_local (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (V : Window)
      (k : Ω → Fld V) (A : Ω → Curve),
      V ≤ hWin → AEMeasurable k P → Anc.LocGFF V (P.map k) → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun k A P →
      ∀ᵐ x ∂P, ∃ m : Measure ℝ, IsContentMeasure (dim γ) (A x) m ∧
        ∀ (W : Window) (φ : ℂ → ℝ), W ≤ V → ContinuousOn φ (points W) →
          Prop235 γ c (restrictField W (k x) + regular W φ) (A x) m := by
  obtain ⟨c, hc, -, -, h⟩ := lemma_23_5 γ hγ
  exact ⟨c, hc, h⟩

end MoT.N23
