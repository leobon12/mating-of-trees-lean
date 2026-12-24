import MoT.Anc11Def

/-! # Anchor 11.1 (text Lemma 11.1, `l:zoom`, `paper/parts/13-roots.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Text 11.1 (zoom at boundary roots).** Finitely many roots `i`, each moved to `0` (`atRoot`), with
the fields `h i` near them; `θ i < Q`. Suppose that the joint law of the fields on radius `r` is
absolutely continuous with respect to the product of the laws of `G - θ i log|z|`, `G` free and pinned on
the unit semicircle. Then, as `b → ∞`, the zooms at the roots (the same `b` is added everywhere, each root
has its own gauge) are together on every bounded window as close as we like, in total variation, to
independent wedges of weights `k + 2 - γ θ i`, each in the chart in which its gauge is one.

The hypothesis is on the joint law of the actual fields, so every absolutely continuous change of
probability on the original data, and every mixture, is included (last sentence of the lemma). Lengths
and areas in the zoom are functions of the zoomed field on a slightly larger window, so the statement
contains them.

Repairs (`docs/reading/sections-11-13.md`):
* G2, order of limits: the window `R` is fixed, then `b → ∞`; `r` is only the radius on which the
  hypothesis holds;
* G3: the second limit is for a random height, uniform on `[N, 2N]` and independent; the height is kept
  in the joint law;
* G4: the gauge is a length on one side of the root. The area of the half-disk as gauge is used only by the text's proof of 31.1, which
  is replaced (`docs/reading/sections-31-33-second.md`).
The first clause says that the zooms are random variables; without it the image laws would mean nothing. -/
theorem anc_11_1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : ι → Ω → HField} (hm : ∀ i, AEMeasurable (h i) P)
    {θ : ι → ℝ} (hθ : ∀ i, θ i < Q γ) (g : ι → Gauge) (hg : ∀ i, ∃ s, g i = Gauge.len s) {r : ℝ} (hr : 0 < r)
    (hac : P.map (fun ω i => near r (h i ω)) ≪ Measure.pi fun i => (modelH (θ i)).map (near r)) :
    AEMeasurable (fun q : Ω × ℝ => fun i => zoom γ (g i) r q.2 (h i q.1)) (P.prod volume) ∧
    (∀ b, AEMeasurable (fun ω i => zoom γ (g i) r b (h i ω)) P) ∧
    ∀ R > 0,
      Tendsto (fun b => tvDist (P.map fun ω i => near R (zoom γ (g i) r b (h i ω)))
        (Measure.pi fun i => (unitWedge γ (γ ^ 2 + 2 - γ * θ i) (g i)).map (near R))) atTop (𝓝 0) ∧
      Tendsto (fun N : ℝ => tvDist
        ((P.prod (heightLaw N)).map fun q => (q.2, fun i => near R (zoom γ (g i) r q.2 (h i q.1))))
        ((heightLaw N).prod
          (Measure.pi fun i => (unitWedge γ (γ ^ 2 + 2 - γ * θ i) (g i)).map (near R))))
        atTop (𝓝 0) := by
  sorry

end MoT.Anc
