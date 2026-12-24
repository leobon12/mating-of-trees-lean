import MoTNum.N24_9Def

/-!
# 24.9: a local interval test. OPEN

`paper/proof.tex`, lines 12439 to 12562 (label `l:captest`). The statement, with a plan of the proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

/-- **24.9.** Caps, hosts and seeds as in 24.8. (1) For each choice of the ends the records of all pairs of distinct seeds are measurable from the field on `V' ∩ 𝔻`, up to null
sets. (2) For two hosts with the same bank on `V'` the rules agree at almost every restriction, for every law absolutely continuous with respect to both
restriction laws, jointly for all pairs.

TO BE PROVED from 24.8 (about 800 lines): (1) the joining arcs are in the interval image (fibres, Section 21), 200; (2) the seeds visited between `z` and `z'` are read off the arms
(order of the tree, `IGBlueprint.continuedOrder`), 300; the image is the closure of these seeds, 100; (3) measurability from two independent completions which give the same record, 200. -/
theorem n24_9 (K : ℝ) (hK : K ∈ Ioo (4 : ℝ) 8) (V V' : Set ℂ) (hV : RoundCap V) (hV' : RoundCap V') (hVV : closure V ⊆ V') (z : ℕ → ℂ)
    (hz : ∀ i, z i ∈ V ∩ Metric.ball 0 1) :
    (∀ E : DiskHost, EndsOff E V' → ∃ T, ReadsRecords K V V' E z T) ∧
    ∀ E₁ E₂ : DiskHost, EndsOff E₁ V' → EndsOff E₂ V' → SameBank E₁ E₂ V' → ∀ T₁ T₂, ReadsRecords K V V' E₁ z T₁ → ReadsRecords K V V' E₂ z T₂ →
      ∀ ν : Measure (Fld (win V')), ν ≪ E₁.restrLaw K V' → ν ≪ E₂.restrLaw K V' → ∀ᵐ x ∂ν, ∀ i j, z i ≠ z j → T₁ i j x = T₂ i j x := by
  sorry

end MoT.Num
