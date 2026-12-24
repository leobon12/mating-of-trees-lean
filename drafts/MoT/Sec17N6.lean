import MoT.SfcCone

/-!
17.N17.6, stationarity: STATEMENT ONLY. The proofs are `sorry`.
Text: docs/reading/sections-17-20.md, node N17.6; paper/proof.tex, "Stationarity" (Section 17), (1.10).

CONTENT. `h` is the field of the cone, `η` the contour in its quantum clock, `t` a fixed quantum time.
 * `n17_6` is `MoT.Sfc.thm17_1` of drafts/MoT/SfcCone.lean, letter by letter: the path decorated SURFACE (modulo
   `z ↦ a z`) has the same law after re-rooting at `η(t)`.
 * `n17_6_pair` is the same for the PAIR (field, contour), for users of functions of the contour (walks). Re-rooting
   alone does NOT preserve the law of the pair: `h(· + η(t))` is no longer in the embedding of `coneField`. So the map is
   re-rooting followed by a dilation by `a > 0` read off the pair, applied to field and contour together. One measurable
   map, measure preserving for the law of the pair; every measurable function of the pair follows. A user of a function of
   the contour has to know how it changes under `z ↦ a z`, `a > 0`.
   On the sample, `a = e^S` with `S` the first zero of the radial part of the re-rooted field (17.N17.5); this is not part
   of the statement.

INPUTS NOT YET PROVED. 17.N17.3, 17.N17.4, 17.N17.5, the rule for one fixed similarity (3.A4), and the typed
statements these rest on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.S17

open MoT.Sfc

/-- **17.N17.6**, Theorem 17.1 for the surface: the type of `MoT.Sfc.thm17_1`. -/
theorem n17_6 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let X := fun x => onSphere₁ γ (h x) (η x)
    let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
    AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y := by
  sorry

/-- **17.N17.6 for the pair.** Re-rooting at the quantum time `t`, followed by a normalising dilation `a > 0`, preserves
the law of (field, contour in quantum clock). -/
theorem n17_6_pair {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) :
    let Z := fun x => (h x, quantumCurve γ (h x) (ξ x))
    AEMeasurable Z P ∧ ∃ a : PlaneField × Contour → ℝ, Measurable a ∧ (∀ p, 0 < a p) ∧
      MeasurePreserving
        (fun p => (chg γ ⊤ (fun z => (a p : ℂ) * z) (rerootField γ p.1 p.2 t), dilate ((a p : ℂ)⁻¹) (reroot p.2 t)))
        (P.map Z) (P.map Z) := by
  sorry

/-- The pair again, jointly in the time: one scale for each time, and the family of maps
is measurable in time and pair together. Added to the two statements above, which are unchanged. -/
theorem n17_6_flow {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let Z := fun x => (h x, quantumCurve γ (h x) (ξ x))
    AEMeasurable Z P ∧ ∃ a : ℝ → PlaneField × Contour → ℝ, (∀ t p, 0 < a t p) ∧
      let T := fun (t : ℝ) (p : PlaneField × Contour) =>
        (chg γ ⊤ (fun z => (a t p : ℂ) * z) (rerootField γ p.1 p.2 t), dilate ((a t p : ℂ)⁻¹) (reroot p.2 t))
      (∀ t, Measurable (a t) ∧ MeasurePreserving (T t) (P.map Z) (P.map Z)) ∧
        AEMeasurable (fun w : ℝ × (PlaneField × Contour) => T w.1 w.2) (volume.prod (P.map Z)) := by sorry

end MoT.S17
