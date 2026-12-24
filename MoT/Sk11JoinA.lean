import MoT.S11P
import MoT.S11T

/-!
# Join of Section 11, part A: 11.1, 11.3, 11.4 from the pieces
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk11

open Anc

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

instance (γ W : ℝ) (g : Anc.Gauge) : IsProbabilityMeasure (unitWedge γ W g) := by
  unfold unitWedge; infer_instance

theorem measurable_nearH (R : ℝ) : Measurable (near R : HField → Fld (ballWin hWin R)) := S11ZG.measurable_near R

/-- The zoom with a random radius, a random height and a random field. -/
theorem aem_zoom {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (s : Side) {E : Type} [MeasurableSpace E] {μ : Measure E} {r b : E → ℝ} {h : E → HField}
    (hr : AEMeasurable r μ) (hb : AEMeasurable b μ) (hm : AEMeasurable h μ) :
    AEMeasurable (fun e => zoom γ (.len s) (r e) (b e) (h e)) μ :=
  Measurable.comp_aemeasurable (g := fun q : ℝ × ℝ × HField => zoom γ (.len s) q.1 q.2.1 q.2.2)
    (f := fun e => (r e, b e, h e)) (MoT.S11ZA.zoom_borel hγ s).2.1 (hr.prodMk (hb.prodMk hm))

theorem aem_scale {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (s : Side) {E : Type} [MeasurableSpace E] {μ : Measure E} {r b : E → ℝ} {h : E → HField}
    (hr : AEMeasurable r μ) (hb : AEMeasurable b μ) (hm : AEMeasurable h μ) :
    AEMeasurable (fun e => zoomScale γ (.len s) (r e) (b e) (h e)) μ :=
  Measurable.comp_aemeasurable (g := fun q : ℝ × ℝ × HField => zoomScale γ (.len s) q.1 q.2.1 q.2.2)
    (f := fun e => (r e, b e, h e)) (MoT.S11ZA.zoom_borel hγ s).1 (hr.prodMk (hb.prodMk hm))

theorem aem_atRoot {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {E : Type} [MeasurableSpace E] {μ : Measure E} {y : E → ℝ} {h : E → HField}
    (hy : AEMeasurable y μ) (hm : AEMeasurable h μ) : AEMeasurable (fun e => atRoot γ (y e) (h e)) μ :=
  Measurable.comp_aemeasurable (g := fun q : ℝ × HField => atRoot γ q.1 q.2) (f := fun e => (y e, h e))
    (MoT.S11ZA.zoom_borel hγ .left).2.2 (hy.prodMk hm)

theorem aem_fst {Y : Type} [MeasurableSpace Y] {f : Ω → Y} (hf : AEMeasurable f P) :
    AEMeasurable (fun q : Ω × ℝ => f q.1) (P.prod volume) :=
  hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst

theorem aem_snd : AEMeasurable (fun q : Ω × ℝ => q.2) (P.prod volume) := measurable_snd.aemeasurable

/-! ## 11.1 -/

theorem join_11_1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : ι → Ω → HField} (hm : ∀ i, AEMeasurable (h i) P)
    {θ : ι → ℝ} (hθ : ∀ i, θ i < Q γ) (g : ι → Anc.Gauge) (hg : ∀ i, ∃ s, g i = Anc.Gauge.len s) {r : ℝ} (hr : 0 < r)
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
  choose s hs using hg
  obtain rfl : g = fun i => Anc.Gauge.len (s i) := funext hs
  have h1 : AEMeasurable (fun q : Ω × ℝ => fun i => zoom γ (.len (s i)) r q.2 (h i q.1)) (P.prod volume) :=
    AEMeasurable.of_eval fun i => aem_zoom hγ (s i) aemeasurable_const aem_snd (aem_fst (hm i))
  refine ⟨h1, fun b => AEMeasurable.of_eval fun i => aem_zoom hγ (s i) aemeasurable_const aemeasurable_const (hm i), fun R hR => ?_⟩
  have h2 := MoT.S11ZA.zoom_roots hγ hm hθ s hr hac R hR
  refine ⟨h2, avg_tendsto (F := fun q : Ω × ℝ => fun i => near R (zoom γ (.len (s i)) r q.2 (h i q.1))) ?_ h2⟩
  exact AEMeasurable.of_eval fun i => (measurable_nearH R).comp_aemeasurable (aem_zoom hγ (s i) aemeasurable_const aem_snd (aem_fst (hm i)))

/-! ## 11.3 -/

section

variable {γ w : ℝ} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin}

theorem aem_pair (hγ : γ ∈ Ioo 0 2) {E : Type} [MeasurableSpace E] {μ : Measure E} {y b : E → ℝ} {h : E → HField}
    (hy : AEMeasurable y μ) (hb : AEMeasurable b μ) (hm : AEMeasurable h μ) (R : ℝ) :
    AEMeasurable (fun e => pairZoom γ R (b e) (y e) (h e)) μ :=
  ((measurable_nearH R).comp_aemeasurable (aem_zoom hγ .left aemeasurable_const hb (aem_atRoot hγ aemeasurable_const hm))).prodMk
    ((measurable_nearH R).comp_aemeasurable (aem_zoom hγ .right hy hb (aem_atRoot hγ hy hm)))

theorem join_11_3 (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ)
    {y : Ω → ℝ} (hy : ∀ᵐ ω ∂P, 0 < y ω ∧ bdry (slitMap (S ω)) (y ω) = 0) :
    ∀ R > 0,
      AEMeasurable (fun q : Ω × ℝ => pairZoom γ R q.2 (y q.1) (fieldS γ w σ (S q.1) (G q.1)))
        (P.prod volume) ∧
      (∀ b, AEMeasurable (fun ω => pairZoom γ R b (y ω) (fieldS γ w σ (S ω) (G ω))) P) ∧
      Tendsto (fun b => tvDist
          (P.map fun ω => pairZoom γ R b (y ω) (fieldS γ w σ (S ω) (G ω)))
          (((unitWedge γ w (.len .left)).map (near R)).prod
            ((unitWedge γ 2 (.len .right)).map (near R)))) atTop (𝓝 0) ∧
      Tendsto (fun N : ℝ => tvDist
          ((P.prod (heightLaw N)).map fun q =>
            pairZoom γ R q.2 (y q.1) (fieldS γ w σ (S q.1) (G q.1)))
          (((unitWedge γ w (.len .left)).map (near R)).prod
            ((unitWedge γ 2 (.len .right)).map (near R)))) atTop (𝓝 0) := by
  intro R hR
  have := hS.field.prob
  have hm := (MoT.S11S1.prezip_law_aux hγ hw hS).2.2.1
  have hym := (MoT.S11M2.law_access' hγ hw hS hy).1
  have h1 : AEMeasurable (fun q : Ω × ℝ => pairZoom γ R q.2 (y q.1) (fieldS γ w σ (S q.1) (G q.1))) (P.prod volume) :=
    aem_pair hγ (y := fun q : Ω × ℝ => y q.1) (h := fun q : Ω × ℝ => fieldS γ w σ (S q.1) (G q.1)) (aem_fst hym) aem_snd (aem_fst hm) R
  have h2 := MoT.S11P.pair_zoom hγ hw hS hy R hR
  exact ⟨h1, fun b => aem_pair hγ hym aemeasurable_const hm R, h2, avg_tendsto' h1 h2⟩

/-! ## 11.4 -/

theorem join_11_4 (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) :
    AEMeasurable (fun q : Ω × ℝ => scaleJ γ w σ (S q.1) (G q.1) q.2) (P.prod volume) ∧
    (∀ R > 0, Tendsto (fun N : ℝ => tvDist
        ((P.prod (heightLaw N)).map fun q =>
          (near R (zoom γ (.len .left) 1 q.2 (fieldJ γ w σ (S q.1) (G q.1))),
            S11G.zoom (S q.1) (scaleJ γ w σ (S q.1) (G q.1) q.2)))
        (((unitWedge γ (w + 2) (.len .left)).map (near R)).prod
          ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1)))
      atTop (𝓝 0)) ∧
    ∀ δ > 0, Tendsto (fun N : ℝ => (P.prod (heightLaw N))
        {q | δ ≤ S11G.cutError (S q.1) (lastVisit (S q.1)) (scaleJ γ w σ (S q.1) (G q.1) q.2)})
      atTop (𝓝 0) := by
  have := hS.field.prob
  obtain ⟨h1, -, h3⟩ := MoT.S11T.terminal_zoom hγ hw hS
  exact ⟨aem_scale hγ .left (h := fun q : Ω × ℝ => fieldJ γ w σ (S q.1) (G q.1)) aemeasurable_const aem_snd
    (aem_fst (MoT.S11S1.prezip_law_aux hγ hw hS).2.1), h1, h3⟩

end

end MoT.Sk11
