import MoT.Sk16Def
import MoT.SrfFan
import IGBlueprint.S77OrderedData

/-!
# Skeleton of Section 16, first part: pair of rays, lengths (rows 16.C2, 16.C3)

Text: `paper/parts/22-zip.tex`, lines 89 to 430. Reports: `docs/reading/sections-14-16.md` C2, C3, `docs/reading/sections-15-16-second.md` 2.1 to 2.3.
Every theorem is a piece to be proved. 16.C1 is proved in `Sk16C1.lean`; what 16.C2 gives for 16.C3 is proved in `Sk16Cut.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk16

/-! ## 16.C2: the pair of rays -/

/-- **16.C2l, a measurable list of the pieces.** The components of the complement of the ray can be listed, with charts from `(ℍ; 0, ∞)` and
labels in the order of the ray, so that everything is measurable in the ray, and the fields in the charts are measurable in field and ray.
Text: 22-zip 789 to 793 and 07-charts 51 to 94. Suppliers: 8.S1 (`coneCut_eq`; `Sk08.n8_S1b`: every component is a piece), 5.M2 (`S05M2`: `measurable_cpt`,
`measurable_rmap`, `measurable_bval_rmap_sph`), 5.M6 (`S05M6.aemeasurable_chg`). Label: the time at which the left bank opens. -/
theorem n16_C2l {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∃ E, MeasList γ W E := by
  sorry

/-- **16.C2, the pair of rays.** There is a pair `(A, B)` of outward rays with law `wpTrace k (W-2) 0` each, such that given `A` the other ray
crosses the pieces of the slit plane of `A` by independent chords `SLE_k(W/2-2; W/2-2)`, and the same with `A` and `B` exchanged; the lifts
are ordered, `a ≤ b ≤ a + 2πi`, without shared arcs.
Report: docs/reading/sections-14-16.md C2, R05B 2.1. `M = canonicalPair ⟨k, W·lam k, W·lam k/2⟩ 0`. Marginals: `n74_0`. Conditional laws and order: `n77_1` with the point
mass at `0`; that this is the mixture follows from the winding rate, `n76_7`. The lenses of the library are the lifted pieces. The word
`ChordsIn` is that of 28.K1. -/
theorem n16_C2 {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∃ M : Measure (Curve × Curve), IsProbabilityMeasure M ∧ M.map Prod.fst = outLaw γ W ∧ M.map Prod.snd = outLaw γ W ∧
      (∀ᵐ x ∂M, ∃ a b : Passage, orderedLifts a b x) ∧
      Conditional M Prod.fst Prod.snd (fun A ν => S28K1.ChordsIn (fun _ => A) (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) ν) ∧
      Conditional M Prod.snd Prod.fst (fun B ν => S28K1.ChordsIn (fun _ => B) (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) ν) := by
  sorry

/-- **16.C2c, from the conditional law to the chain.** If the second curve crosses the pieces of the first by independent chords of law `μ`, then,
with a cone field independent of both curves, there is a list `d` of the pieces and there are chords `c`, independent of the fields in the
list, which are the parts of the second curve in the charts (in the empty places of the list they are any independent chords). This is the
form which `anc_15_text_kernel` takes. Proof: `n16_C2l`; put independent chords into the empty places; the conditional law of all `c` given
the first curve is the product law. General `μ`, so that 28.K2 can use it. -/
theorem n16_C2c {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {μ : Measure Curve} [IsProbabilityMeasure μ] {M : Measure (Curve × Curve)}
    [IsProbabilityMeasure M] (h1 : M.map Prod.fst = outLaw γ W)
    (hc : Conditional M Prod.fst Prod.snd fun A ν => S28K1.ChordsIn (fun _ => A) μ ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → PlaneField) (x : Ω → Curve × Curve)
      (d : Ω → CutData) (c : Ω → ℕ → Fin 1 → Curve),
      HasLawOn P (fun ω => (h ω, x ω)) ((coneField γ W).prod M) ∧
      HasLawOn P (fun ω => ((d ω).out, c ω))
        ((P.map fun ω => (d ω).out).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve μ))) ∧
      ∀ᵐ ω ∂P, IsSlitCut γ (h ω, fun _ => (x ω).1) (d ω) ∧
        ∀ m, ((d ω).out m).isSome → S28K1.IsCrossing ((d ω).piece m) (x ω).2 (c ω m 0) := by
  sorry

/-! ## 16.C3: the lengths -/

/-- **16.C3a, equal lengths on the two shores.** The two shore measures agree, and the times at multiply visited points have no length.
Text: 22-zip 124 to 388; proof of R05B 2.3, steps 1 to 5, with the pair `n16_C2` and the cuts `cut_by_other` (`Sk16Cut.lean`) in both orders:
upper shore of `A` = outer lengths of the pieces between `a` and `b`; these pieces are also cut out by `B`, where the same bank is an inner
one, and there the two inner lengths agree. Repeated points of `A` are contacts with `B`, hence null.
Suppliers: 16.C2, 16.C2c, 16.C1, 15.B1 (`anc_15_text_kernel`, `anc_15_text_pieces`), 3.A4, 8.S1, 16.C4 (`once`), `S13C0.determined`. -/
theorem n16_C3a {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d, IsSlitCut γ q d →
      shoreLen γ d .left = shoreLen γ d .right ∧ ∀ s, shoreLen γ d s (multipleTimes (q.2 0)) = 0 := by
  sorry

/-- **16.C3b, the clock.** On each shore the cumulative length is a homeomorphism of the open time line onto `(0,∞)`; it reads the position on
the bank, in particular the pinches of a bead sit at the length of the beads before it. Text: 22-zip 390 to 415; R05B 2.3, step 6.
The two shores are not compared, so 15.4 and the pair of rays are not needed. Suppliers: 16.C1, 16.C4 (order of the beads, no interval of
contacts, beads near both ends if `W < k/2`: `S08D.components_gaps`), 4.S1 (`ae_thin`, `ae_thick_bank`, `ae_wedge_area_length`), 4.C2, 8.S1. -/
theorem n16_C3b {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d, IsSlitCut γ q d → SlitLengths γ d := by
  sorry

/-- **16.C3c, continuous changes of the field** (`anc_16_text_weyl`). Text: 24-ray, use in 18.1; R05B Section 4, addition to C3.
Proof: `u ∘ F` is continuous on the closed half-plane off `0`, since the ray is at `0` and at `∞` only at its ends; then
`LengthReadings.add` in every bead, on one event for all `u`. Suppliers: 16.C1, 4.S1 (`ae_wedge_area_length`), 3.A2, 3.A4, 8.S1, 16.C4 (`ends`). -/
theorem n16_C3c {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ u : ℂ → ℝ, ContinuousOn u {0}ᶜ → LocallyIntegrable u volume →
      (∃ d', IsSlitCut γ (q.1 + regular ⊤ u, q.2) d') ∧
      ∀ d d', IsSlitCut γ q d → IsSlitCut γ (q.1 + regular ⊤ u, q.2) d' → ∀ s,
        shoreLen γ d' s = (shoreLen γ d s).withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * u (value ((q.2 0).run t)))) := by
  sorry

end MoT.Sk16
