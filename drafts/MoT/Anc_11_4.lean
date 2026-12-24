import MoT.Anc11Slit

/-! # Anchor 11.4 (text Lemma 11.4, `l:zipterminal`, `paper/parts/13-roots.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- The scale `ε₀` of the length zoom of `J` at `0`, with the negative ray as gauge. -/
def scaleJ (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) (b : ℝ) : ℝ :=
  zoomScale γ (.len .left) 1 b (fieldJ γ w σ a G)

/-- **Text 11.4 (zoom at the root of the slit).** `w > k/2`; the height `b` is uniform on `[N, 2N]` and
independent of the sample. In the length zoom of `J = K₀ - C` at `0`, with the negative ray as gauge:
1. on every bounded window the field, together with the whole rescaled chord `η/ε₀` in its capacity time
   on `[0, ∞]`, tends in total variation to a wedge of weight `w + 2` in the unit left chart with an
   independent complete chord `SLE_k(w-2; 0)`;
2. the slit is the chord stopped at its time `T/ε₀²`; its distance from the whole chord (uniform spherical
   distance on compactified capacity time, constant extension after the stop) tends to `0` in probability.

Together: the field and the stopped slit converge jointly in law, as the text says. The text also says
that the dependence on 9.1 is only through `eq:uniform`, which is `S11U.uniform_shift`. -/
theorem anc_11_4 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hS : SlitSample γ w P S G σ) :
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
  sorry

end MoT.Anc
