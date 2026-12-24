import MoT.Anc11Slit

/-! # Anchor 11.3 (text Lemma 11.3, `l:pairzoom`, `paper/parts/13-roots.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- The two zooms of 11.3, on the window of radius `R`: at `-1` with the outer (left) ray as gauge, at `y`
with the outer (right) ray as gauge; the same `b` is added. The other special points of `H` are at
distance at least `1` from `-1`, and at least `y` from `y`. -/
def pairZoom (γ R b y : ℝ) (h : HField) : Fld (ballWin hWin R) × Fld (ballWin hWin R) :=
  (near R (zoom γ (.len .left) 1 b (atRoot γ (-1) h)),
    near R (zoom γ (.len .right) y b (atRoot γ y h)))

/-- **Text 11.3 (zooms at the two accesses of the root).** `w > k/2`; `y > 0` is the second access of the
root of the slit (11.2). The length zooms of `H` at `-1` and at `y`, with the outer rays as gauges and the
same `b → ∞`, converge together, in total variation on bounded windows, to independent wedges of weights
`w` (unit left chart) and `2` (unit right chart). The second limit is for `b = b_N`, uniform on `[N, 2N]`
and independent, as it is used in 11.6 (repair G3 of `docs/reading/sections-11-13.md`). -/
theorem anc_11_3 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hS : SlitSample γ w P S G σ)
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
  sorry

end MoT.Anc
