import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.S32Contour
import MoT.Pf.S22_G5
import MoT.S04L2

/-!
# Bridge 22.G5: the form `S22BR.n22_G5` from the proof of other forms

Here `v = 2`; their equality of
laws under the normalized density is integrated against `F ⊗ G`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open MoT.Lev

namespace MoT.S22BR

open MoT.Pf.S22_G5

theorem lemma41Last : Lemma41Last := fun _ _ _ hv hd hb => S04L2.last_passage hv hd hb

/-- **22.G5**, text 30-gap 172-186: the Laplace transform of the last visit `T` of `R^{2,d}` to `y`, and the law tilted by `e^{-qT}`: up to `T` the path is
`R^{2,d'}` up to its last visit, `d' = √(d² + 4q)`, and the path after `T`, less `y`, is an independent `R^{2,d}`. -/
theorem n22_G5 : ∀ {d q y : ℝ} (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y),
    (∫ x, Real.exp (-q * lastVisit x y) ∂condPosLaw 2 d = Real.exp (-((√(d ^ 2 + 4 * q) - d) / 2 * y))) ∧
    ∀ (F : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ≥0∞) (G : C(ℝ≥0, ℝ) → ℝ≥0∞), Measurable F → Measurable G →
      ∫⁻ x, ENNReal.ofReal (Real.exp (-q * lastVisit x y)) * (F (lastVisit x y, toC fun u => x (Min.min u (lastVisit x y))) *
          G (toC fun u => x (lastVisit x y + u) - y)) ∂condPosLaw 2 d =
        ENNReal.ofReal (Real.exp (-((√(d ^ 2 + 4 * q) - d) / 2 * y))) *
          ((∫⁻ x, F (lastVisit x y, toC fun u => x (Min.min u (lastVisit x y))) ∂condPosLaw 2 (√(d ^ 2 + 4 * q))) * ∫⁻ x, G x ∂condPosLaw 2 d) := by
  intro d q y hd hq hy
  have e4 : d ^ 2 + 2 * 2 * q = d ^ 2 + 4 * q := by ring
  have eE : -(√(d ^ 2 + 4 * q) - d) * y / 2 = -((√(d ^ 2 + 4 * q) - d) / 2 * y) := by ring
  have h1 := laplace_lastVisit lemma41Last two_pos hd hq hy
  have h2 := tilt_lastVisit lemma41Last two_pos hd hq hy
  rw [e4, eE] at h1 h2
  refine ⟨h1, fun F G hF hG => ?_⟩
  set c : ℝ := Real.exp (-((√(d ^ 2 + 4 * q) - d) / 2 * y)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hl := measurable_lastVisit y
  have hpre : Measurable fun x : C(ℝ≥0, ℝ) => (lastVisit x y, toC fun u => x (min u (lastVisit x y))) :=
    hl.prodMk (measurable_toC (fun x => x.continuous.comp (by fun_prop)) fun u =>
      measurable_eval₂.comp (measurable_id.prodMk (measurable_const.min hl)))
  have hpost : Measurable fun x : C(ℝ≥0, ℝ) => toC fun u => x (lastVisit x y + u) - y := (measurable_M y).snd
  have hw : Measurable fun x : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (-q * (lastVisit x y : ℝ)) / c) := by fun_prop
  have hFG : Measurable fun p : (ℝ≥0 × C(ℝ≥0, ℝ)) × C(ℝ≥0, ℝ) => F p.1 * G p.2 :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hin : Measurable fun x : C(ℝ≥0, ℝ) => F (lastVisit x y, toC fun u => x (min u (lastVisit x y))) *
      G (toC fun u => x (lastVisit x y + u) - y) := hFG.comp (hpre.prodMk hpost)
  have h3 := congrArg (fun μ => ∫⁻ p, F p.1 * G p.2 ∂μ) h2
  rw [lintegral_map hFG (hpre.prodMk hpost), lintegral_withDensity_eq_lintegral_mul _ hw hin,
    lintegral_prod_mul hF.aemeasurable hG.aemeasurable, lintegral_map hF hpre] at h3
  rw [← h3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc (ENNReal.ofReal c), ← ENNReal.ofReal_mul hc0.le, mul_div_cancel₀ _ hc0.ne']

end MoT.S22BR
