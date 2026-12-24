import MoT.S31CHG
import MoT.S27CD

/-!
# 31.B1c: the actual future half at a fixed time (piece S31CH)

`C` reads the critical chords (25.Fl2) and reverses them, `κ` is the constant of 27.C4, and
`block`, `emb`, `mark` are chosen from the absolute traversal interval alone (`S31CHDef`), so one choice serves all times.
Parts: `S31CHDef` (words), A (one sample at zero), B (the interval determines the bead), C (seen from another time), D (the two chains agree),
E (gaps, lengths, choices), F (the clauses for one sample), G (almost every sample).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31CH

open MoT.For MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk27 MoT.Sk28

/-- **31.B1c.** What 25.1, 25.2, 22.C1 and 27.3 say about the actual future half at a fixed time. -/
theorem crit_half : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2),
    ∃ (C : Chain (DBead γ 1) → Chain (DBead γ 1)) (κ : ℝ≥0), Measurable C ∧ 0 < κ ∧ (halfLaw γ).map C = (critOut γ).map (beads γ) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∃ (block : Ω → ℝ → ℝ → Dec hWin 1) (emb : Ω → ℝ → ℝ → ℂ → ℂ) (mark : Ω → Side → ℝ → ℝ → RDisk γ),
          ∀ a : ℝ, ∀ᵐ ω ∂P, let η := quantumCurve γ (h ω) (ξ ω)
            let z := MoT.S31B1.incr (lengthPair γ (h ω) η) a
            ∀ (β : ℝ) (ℓ : ℝ≥0 → ℝ≥0), 0 < β → β < 1 → IsClock (ancFree z) ℓ → GapClock β (ancFree z) ℓ →
              ∀ r, IsHalf γ (h ω) η a .right r → ∀ m, beads γ m = C (beads γ r) →
                MoT.S31B1.CritHalf γ κ (h ω) η.η a z ℓ (block ω) (emb ω) (mark ω) m := by
  intro γ hγ
  obtain ⟨C₀, h1, h2, -, h3⟩ := MoT.S25BRB.n25_Fl2_read hγ
  obtain ⟨κ, hκ, hlaw⟩ := MoT.S27CD.n27_C4 hγ
  have ht : Measurable (chainMap (turn γ)) := measurable_chainMap (measurable_turn γ)
  have hB := measurable_beads γ 1
  refine ⟨chainMap (turn γ) ∘ C₀, κ, ht.comp h1, hκ, ?_, fun {Ω} _ P h ξ hC => ?_⟩
  · rw [← Measure.map_map ht h1, h2, Measure.map_map ht hB, ← critWedge_turn hγ, Measure.map_map hB measurable_outwards]
    exact congrArg (fun f => (critWedge γ).map f) (funext chainMap_turn)
  · refine ⟨fun x => block γ (h x) (quantumCurve γ (h x) (ξ x)), fun x => emb γ (h x) (quantumCurve γ (h x) (ξ x)),
      fun x _ => mark γ (h x) (quantumCurve γ (h x) (ξ x)), fun a => ?_⟩
    filter_upwards [h3 P h ξ hC a, ae_crit hγ hκ hlaw hC a] with x h4 h5
    intro η z β ℓ hβ hβ' hℓ hg r hr m hm
    refine h5 β ℓ hβ hβ' hℓ hg r hr m (hm.trans ?_)
    show chainMap (turn γ) (C₀ (beads γ r)) = _
    rw [h4 r hr, chainMap_turn]; rfl

end MoT.S31CH
