import MoT.Sk27Join

/-!
# Sections 28 and 29, the join, part 1: 27.3 and 27.6 for the middle of a cut surface

`middle_forests`: for any random chain with the chain law of `critOut γ`. From `For.prop27_3`, `For.thm27_6`, `S16RA.every_presentation`, `S16RB.weld_presentation`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk28

open MoT.For

variable {γ : ℝ}

/-! ## 27.3 and 27.6 for a random chain with this chain law -/

/-- **27.3 and 27.6 in every presentation**: the Borel maps `A`, `B` serve every random chain `m` whose chain of surfaces has the law of the
middle. -/
theorem middle_forests (hγ : γ ∈ Ioo (√2) 2) :
    ∃ (A : Chain (DBead γ 1) → Forest γ .left × Forest γ .right) (B : FSurf γ × FSurf γ → Chain (DBead γ 1)), Measurable A ∧ Measurable B ∧
      HasLawOn ((critOut γ).map (beads γ)) A ((forestLaw γ .left).prod (forestLaw γ .right)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : Ω → RawChain (Dec hWin 1)),
        HasLawOn P (fun ω => beads γ (m ω)) ((critOut γ).map (beads γ)) → ∀ᵐ ω ∂P, Cut27 γ A B (m ω) := by
  have hO := critOut_eq hγ
  obtain ⟨g1, g2, -, A₀, hA₀, g3⟩ := MoT.Sk27.join27_3 γ hγ
  obtain ⟨-, B₀, hB₀, g4⟩ := MoT.Sk27.join27_6 γ hγ
  have ht := measurable_chainMap (measurable_turn γ)
  have key : ∀ᵐ r ∂critOut γ, (∃! F, IsWelded γ r F) ∧ (forestsOf γ r .left, forestsOf γ r .right) = A₀ (chainMap (turn γ) (beads γ r)) ∧
      chainMap (turn γ) (B₀ (lineSurf (forestsOf γ r .left), lineSurf (forestsOf γ r .right))) = beads γ r := by
    have := Zip.HasLawOn.ae hO (g1.and (g3.and g4))
    filter_upwards [this] with r ⟨h1, h2, h3⟩
    rw [outwards_outwards] at h1 h2 h3
    refine ⟨h1, ?_, ?_⟩
    · rw [chainMap_turn]; exact h2.symm
    · rw [h3, chainMap_turn, outwards_outwards]
  refine ⟨A₀ ∘ chainMap (turn γ), chainMap (turn γ) ∘ B₀, hA₀.comp ht, ht.comp hB₀, ?_, fun P _ m hm => ?_⟩
  · refine ⟨(hA₀.comp ht).aemeasurable, ?_⟩
    have h5 := Zip.HasLawOn.trans' hO g2
    simp only [outwards_outwards] at h5
    rw [Measure.map_map (hA₀.comp ht) (measurable_beads γ 1), ← h5.2]
    exact Measure.map_congr (key.mono fun r hr => hr.2.1.symm)
  · refine MoT.S16RA.every_presentation (gt_of_range hγ) (midW_pos (gt_of_range hγ)) _ P m hm _ ?_
    filter_upwards [key, MoT.S16RB.weld_presentation γ hγ] with r ⟨⟨F, hF, hu⟩, h2, h3⟩ hJ r' hr'
    have e : forestsOf γ r = F := forestsOf_eq hF hu
    have e' : forestsOf γ r' = F := forestsOf_eq ((hJ r' hr' F).2 hF) fun F' h' => hu F' ((hJ r' hr' F').1 h')
    refine ⟨by rw [e']; exact (hJ r' hr' F).2 hF, ?_, ?_⟩
    · rw [e', ← e, h2, hr']; rfl
    · rw [e', ← e, hr']; exact h3

end MoT.Sk28
