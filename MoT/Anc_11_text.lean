import MoT.S11ZC
import MoT.S11ZG

/-!
# Section 11, what later sections take from the text around 11.1

* `anc_11_text_zoom_plane`: 11.1 at a point of the plane, with the area as gauge (used in Section 17).
* `anc_11_text_germ`: the germ of the model fields is trivial (used in Sections 15, 17, 31).

The germ of the forced chord, also together with an independent field, is proved: `MoT.S11G.germ_trivial`,
`MoT.S11G.joint_germ_trivial`, `MoT.S11G.cutError_tendsto`. The size of a forward hull (the one line of 11.7
which is used later) is proved: `MoT.S11H.hull_size`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **11.1 at a point of the plane** (text §17, `23-clock.tex`: "the interior version of Lemma 11.1 ... to
put area one in the unit disk"). `θ < Q`; near the root, moved to `0`, the law of the field is absolutely
continuous with respect to `G - θ log|z|`, `G` the whole-plane field pinned on the unit circle. The zoom
with area gauge tends in total variation on every bounded disk to the cone with drift `Q - θ`, that is
of weight `2 γ (Q - θ) = 4 + k - 2 γ θ`, in the chart in which the unit disk has area one. For `θ = γ`
this is the cone of weight `4 - k`. -/
theorem anc_11_text_zoom_plane {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → PlaneField} (hm : AEMeasurable h P)
    {θ : ℝ} (hθ : θ < Q γ) {r : ℝ} (hr : 0 < r)
    (hac : P.map (fun ω => near r (h ω)) ≪ (modelC θ).map (near r)) :
    AEMeasurable (fun q : Ω × ℝ => zoomC γ r q.2 (h q.1)) (P.prod volume) ∧
    (∀ b, AEMeasurable (fun ω => zoomC γ r b (h ω)) P) ∧
    ∀ R > 0,
      Tendsto (fun b => tvDist (P.map fun ω => near R (zoomC γ r b (h ω)))
        ((unitCone γ (4 + γ ^ 2 - 2 * γ * θ)).map (near R))) atTop (𝓝 0) ∧
      Tendsto (fun N : ℝ => tvDist
        ((P.prod (heightLaw N)).map fun q => (q.2, near R (zoomC γ r q.2 (h q.1))))
        ((heightLaw N).prod ((unitCone γ (4 + γ ^ 2 - 2 * γ * θ)).map (near R)))) atTop (𝓝 0) :=
  MoT.S11ZC.zoom_plane hγ hm hθ hr hac

/-- **The germ of the model fields is trivial** (proof of 11.1: "The model field germ at zero is trivial
... The proof works on a direct sum for any finite product of the models"). For finitely many independent
model fields, on `ℍ` and on `ℂ`, with any insertions, an event which for every `δ > 0` is read from the
fields on radius `δ` about their roots has probability `0` or `1`. -/
theorem anc_11_text_germ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : ι → ℝ) (θ' : κ → ℝ) :
    IsTrivialSigma
      (⨅ δ : {δ : ℝ // 0 < δ}, MeasurableSpace.comap
        (fun p : (ι → HField) × (κ → PlaneField) =>
          ((fun i => near δ.1 (p.1 i)), fun j => near δ.1 (p.2 j))) inferInstance)
      ((Measure.pi fun i => modelH (θ i)).prod (Measure.pi fun j => modelC (θ' j))) :=
  MoT.S11ZG.germ_trivial θ θ'

end MoT.Anc
