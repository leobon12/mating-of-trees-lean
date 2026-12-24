import MoT.S32LM
import MoT.S32LMZb
import MoT.SGAPC

/-!
# 32.L6c: the converse of Lemma 32.1

Text `46-ladder.tex`, lines 195 to 215.

*Proof.* A path which is right continuous with left limits is coded by its values on a countable dense set of times (`code`). Lifetime,
sizes and times of the jumps are measurable in the code (parts B to D), for paths which stay away from zero before their end (`Good`).
So the concatenation is one measurable function `psi` of the coded point measure (parts F, I). The coded point measures of the given
process and of the excursions of `Y` are Poisson with one σ-finite intensity (parts H, K, 32.L6a), so they have the same law; the property
`Good` passes from the excursions of `Y` (part E, 32.L1b) to the given process. For the excursions the concatenation is the jump list
of `Y` by 32.L6b. `Y` is first replaced by a version whose values are measurable, with its augmented filtration (part G).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev MoT.Sk31

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]

/-- What the excursions of `Y` give, for one clock. -/
theorem sample (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => {t | jump (path Y ω) t < 0}) D
      (fun t ω => K (-jump (path Y ω) t))) :
    ∃ (J : Ω → Set ℝ≥0) (r : ℝ≥0 → Ω → Rec 𝓓) (M : Measure (ℝ≥0 × Rec 𝓓)), SigmaFinite M ∧
      (∀ f, Measurable f → ∫⁻ x, f x ∂M = ladderInt p K Y P f) ∧ IsPoisson (fun ω => markMeasure (J ω) (path r ω)) M P ∧
      (∀ᵐ ω ∂P, ∀ v ∈ J ω, IsCadlag (r v ω).2.2.1 ∧ Good (code (r v ω).2.2.1)) ∧
      ∀ᵐ ω ∂P, concatList (J ω) (path r ω) = flagList (path Y ω) fun t => D t ω := by
  have hcad : ∀ᵐ ω ∂P, IsCadlag (path Y ω) := by
    filter_upwards [hY.cadlag] with ω h
    have e : (Neg.neg ∘ path (fun t ω => -Y t ω) ω) = path Y ω := funext fun t => neg_neg (Y t ω)
    exact e ▸ h.continuous_comp continuous_neg
  have hinc : HasIndepIncrements Y P := by
    have := hY.indep.neg
    simpa [Pi.neg_def] using this
  have h0 : ∀ᵐ ω ∂P, Y 0 ω = 0 := by filter_upwards [hY.zero] with ω h using neg_eq_zero.1 h
  have h𝓕 := isIncrFilt_augFilt hm (indep_past hm h0 hinc)
  have hreg := MoT.S32L1A.n32_L1a hp hY h𝓕
  obtain ⟨β, hβ0, hβ1, ℓ, hℓ⟩ := MoT.Pf.S02_B6.lemma_2_1 hreg
  obtain ⟨M, hM1, hM2, hM3⟩ := MoT.S32LM.n32_L6a K hp hY h𝓕 D hD ⟨hβ0, hβ1⟩ hℓ
  have hjump := ((MoT.SGAP.isAsymStable_iff hp).2 ⟨1, one_pos, hY⟩).jumps
  refine ⟨fun ω => gapLabels (path ℓ ω), fun v ω => excRecord (path ℓ ω) (path Y ω) (fun t => D t ω) v, M, hM1, hM2, hM3, ?_,
    MoT.S32LM.n32_L6b hp hY h𝓕 D ⟨hβ0, hβ1⟩ hℓ⟩
  filter_upwards [hcad, hjump, (MoT.S32L1B.n32_L1b hp hY h𝓕).2, hℓ.clock, hreg.zero_mem] with ω a b c d e v hv
  refine exc_facts a (fun t => ?_) c d e hv
  have h1 : 0 ≤ jump (fun s => -path Y ω s) t := b t
  rw [jump_neg a] at h1
  linarith

end MoT.S32L6C
