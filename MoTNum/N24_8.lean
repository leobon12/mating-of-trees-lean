import MoTNum.N24_8Def

/-!
# 24.8: comparing two restrictions at a bank. OPEN

`paper/proof.tex`, lines 12148 to 12437 (label `l:commoncap`). The statement, with a plan of the proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

/-- **24.8.** `K = 16/γ² ∈ (4, 8)`. `V ⋐ V'` are round caps, `E₁`, `E₂` two disks with ordered ends outside a buffer of `V'` and with the same bank on `V'`; `z` a countable list of
seeds in `V`. Let `ν` be absolutely continuous with respect to both laws of the restriction of the field to `V' ∩ 𝔻`, and `κ₁`, `κ₂` the conditional laws of the whole
data given the restriction. For a restriction sampled from `ν` with independent completions, almost surely, for all seeds and both colours, the two directed arms agree
up to the first exit from `V` or to the matching attachment, whichever is first. (`through` stops at the first exit or else at the end of the arm. If one arm
attaches before it leaves `V`, the equality says that the other one attaches there too, at the same point of the same directed bank.)

TO BE PROVED (about 2500 lines): the plan of the text. (1) For each host, in one sample: point graphs on interior disks and the fresh helpers (`IGBlueprint.n27_5`, `n28_2`), 600;
(2) the open-bank tests: records of excursion ends, hits of closed arcs (`IGBlueprint.n25_5`; 24.7 is `MoT.Num.n24_7`), 700; (3) both sets of tests hold for `ν`, by
absolute continuity, and the completions do not change them, 300; (4) deterministic comparison: the first point of disagreement is not in the open disk, not at a continuing
visit of the bank (24.7) and not at a matching one, 900. -/
theorem n24_8 (K : ℝ) (hK : K ∈ Ioo (4 : ℝ) 8) (V V' : Set ℂ) (hV : RoundCap V) (hV' : RoundCap V') (hVV : closure V ⊆ V')
    (E₁ E₂ : DiskHost) (h₁ : EndsOff E₁ V') (h₂ : EndsOff E₂ V') (hE : SameBank E₁ E₂ V') (z : ℕ → ℂ) (hz : ∀ i, z i ∈ V ∩ Metric.ball 0 1)
    (ν : Measure (Fld (win V'))) [IsProbabilityMeasure ν] (hν₁ : ν ≪ E₁.restrLaw K V') (hν₂ : ν ≪ E₂.restrLaw K V')
    (κ₁ κ₂ : Fld (win V') → Measure HField) (hκ₁ : Given (Word.bare.field K) (E₁.restr K V') id κ₁) (hκ₂ : Given (Word.bare.field K) (E₂.restr K V') id κ₂) :
    ∀ᵐ x ∂ν, ∀ᵐ g ∂(κ₁ x).prod (κ₂ x), ∀ (i : ℕ) (s : Side),
      (E₁.arm K s (z i) g.1).through (pt '' V)ᶜ = (E₂.arm K s (z i) g.2).through (pt '' V)ᶜ := by
  sorry

end MoT.Num
