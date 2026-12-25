import MoT.Num.N23_OnePt
import MoT.Num.N23_C5
import MoT.Num.N23_C6
import MoT.Num.N23_C6Stop
import MoT.Num.N23_C7
import MoT.Num.N23_C8
import MoT.Num.N23_C9
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.N14_2FinTest
import IGBlueprint.Lib.N23_1Chordal

/-! # The pieces give the content of the chord

`chord_content_of_pairStep` has the conclusion of `chord_content` word for word. Its only hypothesis is `PairStep γ`. The open
statements which it uses are `onePoint`, `squareStep_of_pairStep`, `stepSq_scale`, `ae_boxLimits`, `squareMoment`, `ae_smallBoxes`,
`exists_arcMeasure`, `second_moment_boxLim`, `mean_boxLim_pos`, `ae_start_pos`, `ae_full`, `exists_measurable_arcMeasure`.
Order: limits, second moments without `G`, no atoms, arcs, then the last clause by stopping. The file `N23_Chord` is not imported. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

/-- Almost surely the chord is simple, runs from `0` to `∞` in the closed half-plane and meets the real line only at `0`. -/
theorem ae_chord_shape {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, A.Simple ∧ halfChord A ∧ A.realTrace = {0} := by
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hk : ordinary (γ ^ 2) := ⟨pow_pos hγ.1 2, h4.le⟩
  have h1 := Lib.N14_2Fin.ae_good (a := 0) (b := 0) hk (by norm_num) (by norm_num)
  have h2 := Lib.N23_1.ae_chordal_one_simple_and_avoid (p := ⟨γ ^ 2, 0, 0⟩) ⟨hk.1, by norm_num⟩ h4 .left (x := 0)
    (mem_insert _ _)
  have h3 : adjLaw (γ ^ 2) 0 0 = chordal (γ ^ 2) (.one .left 0 0) := by
    simpa [Side.select] using Lib.N14_2.one_pair hk.1 .left 0
  have h2' : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, A.realTrace = {0} := by
    rw [h3]
    filter_upwards [h2] with A hA
    refine hA.2 ?_
    show avoid (γ ^ 2) ≤ 0
    unfold avoid
    linarith
  filter_upwards [h1, h2'] with A hA hB
  exact ⟨hA.1, hA.2.1, hB⟩

theorem stepBound_of_squareStep {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h4 : SquareStep γ) : StepBound γ := by
  obtain ⟨C, β, hβ, h⟩ := h4
  intro n j k hk δ hδ
  refine ⟨(2 : ℝ) ^ (-(2 * dim γ) * (n : ℝ)) * C * Real.exp (β * (n * Real.log 2)), β, n * Real.log 2, hβ, fun r hr => ?_⟩
  rw [stepSq_scale hγ n j k hk]
  refine (mul_le_mul' le_rfl (h j k hk δ hδ _ (sub_nonneg.2 hr))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -β * (r - n * Real.log 2) = β * (n * Real.log 2) + -β * r by ring, Real.exp_add]
  ring

/-- **The content of the chord**, from the pieces and `PairStep`. -/
theorem chord_content_of_pairStep (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (h4 : PairStep γ) :
    ∃ m : Curve → Measure ℝ, Measurable m ∧
      (∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, IsContentMeasure (dim γ) A (m A)) ∧
      ∃ C : ℝ≥0, ∀ (n j : ℤ) (k : ℕ), 0 < k →
        ∫⁻ A, ((m A).map (point A) (dyadicSquare n j k)) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
          C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) *
            ∫⁻ z in dyadicSquare n j k, ENNReal.ofReal (green γ z) := by
  have h1 := onePoint hγ
  have hu := squareStep_of_pairStep hγ h4
  have hs := stepBound_of_squareStep hγ hu
  have h5 := ae_boxLimits hγ h1 hs
  have hq := squareMoment hγ hu h5
  have h6 := ae_smallBoxes hγ hq
  have hd : dim γ ∈ Ioo 1 2 := by
    have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
    have h0 : 0 < γ ^ 2 := pow_pos hγ.1 2
    constructor <;> unfold dim <;> linarith
  have h7 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ m : Measure ℝ, IsArcMeasure (dim γ) A m ∧ BoxMass (dim γ) A m := by
    filter_upwards [ae_chord_shape hγ, h5, h6] with A a b c
    exact exists_arcMeasure hd a.1 a.2.1 a.2.2 b c
  have h2 := second_moment_boxLim hγ h1 h5 hq h7
  have h8 := ae_full hγ (h7.mono fun A ⟨m, h, _⟩ => ⟨m, h⟩) (ae_start_pos hγ (mean_boxLim_pos hγ h1 hs h5) h7)
  obtain ⟨M, hM, hae⟩ := exists_measurable_arcMeasure (P := BoxMass (dim γ)) h7
  refine ⟨M, hM, ?_, ?_⟩
  · filter_upwards [hae, h8] with A h hf
    exact ⟨h.1.supp, h.1.content, h.1.finite, h.1.diffuse, hf _ h.1⟩
  · obtain ⟨C, hC⟩ := h2
    refine ⟨C, fun n j k hk => le_trans (le_of_eq (lintegral_congr_ae ?_)) (hC n j k hk)⟩
    filter_upwards [hae] with A h
    rw [h.2 n j k hk]

end MoT.N23
