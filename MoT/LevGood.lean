import MoT.Pf.S02_B7m
import MoT.Pf.S27_F7
import MoT.S27F6

/-!
# Probabilistic words, part 9: good paths, and the wider form of Lemma 2.2

* `IsGoodPath`: the deterministic properties of a path from which the looptree facts of §27 follow. It also serves
  left and right paths, shifted paths and the reversed paths of §35.
* `lemma_2_2_cadlag`: Lemma 2.2 for observed processes with jumps (the text uses it in §32: "Repeat Lemma 2.2").
* `S27F8.jumpClock`, `Pf.S27_F1.recovery`: the time and the path are read from the jumps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-! ## Good paths -/

/-- **Lemma 27.1**, the deterministic part. -/
theorem IsGoodPath.core {x : ℝ≥0 → ℝ} (h : IsGoodPath x) : IsLooptreeCore x :=
  MoT.S27F6.core h

/-- Circles of different jumps are disjoint, and no circle meets the line. -/
theorem IsGoodPath.disjoint {x : ℝ≥0 → ℝ} (h : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) :
    (∀ r' ∈ jumps x, r' ≠ r → ∀ u' ∈ Icc 0 (jump x r'), circlePt x r u ≠ circlePt x r' u') ∧
    ∀ y, 0 ≤ y → circlePt x r u ≠ linePt x y :=
  MoT.S27F6.isGoodPath_disjoint h hr hu

/-- A prescribed positive position of the line has just one contour time. -/
theorem line_single {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2)
    (hX : IsPosStable p 1 X P) {y : ℝ} (hy : 0 < y) :
    ∀ᵐ ω ∂P, ∀ s, contour (path X ω) s = linePt (path X ω) y → s = lineTime (path X ω) y :=
  MoT.Pf.S27_F7.f7_line_point hp hX y hy

/-! ## Lemma 2.2 with jumps -/

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- **Lemma 2.2** for an observed process which is only right continuous with left limits. -/
theorem lemma_2_2_cadlag {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P)
    {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∃ n : Measure ((ℝ≥0 → E) × ℝ≥0), SigmaFinite n ∧ n {q | q.2 = 0} = 0 ∧
      (∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (t ^ (-β) / Real.Gamma (1 - β))) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMarkD (path ℓ ω) (path X ω))) (leb.prod n) P :=
  MoT.Pf.S02_B7m.lemma_2_2_cadlag h h0 h1 hℓ

end MoT.Lev
