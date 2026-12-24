import MoT.Anc_3_text2
import MoT.Anc11Def
import MoT.Anc4Def

/-!
# N17.5: the Lebesgue start (typed statement; bodies open)

Reading: `docs/reading/sections-17-20.md`, node N17.5; `paper/proof.tex`, "Stationarity". `W_x = B_x + d x + c`, `B` two-sided standard with
`B_0 = 0`, `c` Lebesgue, `d > 0`, `S` the first zero of `W`. The image of the measure under `(S, W_{S+·})` is `d·ds ⊗` the first-hit chart. For the
field: the image of `∫ dc law(G - γ log|·| + c)` under `(S, field in the frame e^S)` is `d·ds ⊗ coneField γ (4 - γ²)`, `d = Q - γ`.

Uses: 4.1 (`Lev.lemma_4_1_last`, `Lev.lemma_4_1_zero`), 4.L (`anc_4_text_level`), 3.F3 (`anc_3_text_radial`, `anc_3_text_symm`).

The radial part and the frame are functions of the field alone (`radialPart`, `frameTime`, `frameField`), as N17.6 needs them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S17

open MoT.Anc

/-- `W_x = B_x + d x + c`, at the sample `(c, B)`. -/
def startPath (d : ℝ) (p : ℝ × TwoSided) (x : ℝ) : ℝ := twoBM 1 p.2 x + d * x + p.1

/-- The radial part of a plane field, as a function of `x = log|z|`, with `Q x` added: the continuous `f` with
`h φ = ∫ (f(log|z|) - Q log|z|) φ(z) dz` for every radial test `φ`; junk if there is none. -/
def radialPart (γ : ℝ) (h : PlaneField) : C(ℝ, ℝ) :=
  Classical.epsilon fun f : C(ℝ, ℝ) => ∀ φ : PlaneTest, (∀ z, φ z = φ (‖z‖ : ℂ)) →
    h φ = ∫ z, (f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z

/-- `S`: the first zero of the radial part. -/
def frameTime (γ : ℝ) (h : PlaneField) : ℝ := firstTime (radialPart γ h) 0

/-- The field in the frame `e^S`: `h(e^S ·) + Q S`. -/
def frameField (γ : ℝ) (h : PlaneField) : PlaneField := chg γ ⊤ (fun z => (Real.exp (frameTime γ h) : ℂ) * z) h

/-- `∫ dc law(G - γ log|·| + c)`, `G` the whole-plane field pinned on the unit circle. -/
def lebesgueStart (γ : ℝ) : Measure PlaneField := (volume.prod (modelC γ)).map fun p => shift p.2 p.1

/-- N17.5 for the path: the first zero exists, and `(S, W_{S+·})` has the image `d·ds ⊗ law of the first-hit chart`. -/
theorem n17_5_path {d : ℝ} (hd : 0 < d) :
    (∀ᵐ p ∂(volume : Measure ℝ).prod twoSided, {x | startPath d p x = 0}.Nonempty ∧ BddBelow {x | startPath d p x = 0}) ∧
      ((volume : Measure ℝ).prod twoSided).map
          (fun p => (firstTime (startPath d p) 0, toR fun x => startPath d p (firstTime (startPath d p) 0 + x))) =
        (ENNReal.ofReal d • (volume : Measure ℝ)).prod (twoSided.map fun b => toR (firstHit 1 d b)) := by
  sorry

/-- N17.5 for the field: almost every field has a radial part with a first zero, and the image under `(S, field in the frame e^S)` is
`(Q - γ)·ds ⊗ coneField γ (4 - γ²)`. -/
theorem n17_5 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∀ᵐ h ∂lebesgueStart γ, (∀ φ : PlaneTest, (∀ z, φ z = φ (‖z‖ : ℂ)) →
          h φ = ∫ z, (radialPart γ h (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z) ∧
        {x | radialPart γ h x = 0}.Nonempty ∧ BddBelow {x | radialPart γ h x = 0}) ∧
      (lebesgueStart γ).map (fun h => (frameTime γ h, frameField γ h)) =
        (ENNReal.ofReal (Q γ - γ) • (volume : Measure ℝ)).prod (coneField γ (4 - γ ^ 2)) := by
  sorry

end MoT.S17
