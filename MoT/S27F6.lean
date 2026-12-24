import MoT.S27F6H
import MoT.S27F6I

/-!
# Piece 27.F6: the looptree of a good path and the filled forest

`ae_reg`: almost every forested line has a good path and regular disks; everything else is deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27F6

open MoT.Lev MoT.For

variable {γ : ℝ} {s : Side}

theorem ae_reg (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ F : Forest γ s ∂forestLaw γ s, Reg F := by
  filter_upwards [ae_good (s := s) hγ, ae_disks (s := s) hγ] with F h1 h2
  exact ⟨h1.1, h2⟩

open scoped ProbabilityTheory Real in
/-- **27.F6 (a).** Lemma 27.1 without the geodesics. -/
theorem isGoodPath_core : ∀ {x : ℝ≥0 → ℝ} (h : IsGoodPath x), IsLooptreeCore x := fun h => core h

open scoped ProbabilityTheory Real in
/-- **27.F6 (b).** -/
theorem isGoodPath_disjoint : ∀ {x : ℝ≥0 → ℝ} (h : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)),
    (∀ r' ∈ jumps x, r' ≠ r → ∀ u' ∈ Icc 0 (jump x r'), circlePt x r u ≠ circlePt x r' u') ∧
    ∀ y, 0 ≤ y → circlePt x r u ≠ linePt x y := fun h _ hr _ hu => disjoint h hr hu

open scoped ProbabilityTheory Real in
/-- **27.F6 (e)**, the stages are compact. -/
theorem ae_filled : ∀ {γ : ℝ} {s : Side} (hγ : γ ∈ Ioo (√2) 2), ∀ᵐ F ∂forestLaw γ s,
    (∀ n : ℝ, IsCompact {x | x ∈ filled F ∧ x.1 ≤ n}) ∧ Continuous (contourPt γ bare F) ∧
      (∀ t t', contourPt γ bare F t = contourPt γ bare F t' ↔ Lev.contour F.path t = Lev.contour F.path t') := by
  intro γ s hγ
  filter_upwards [ae_reg hγ] with F H
  exact ⟨filled_stage H, contourPt_cont H, fun _ _ => contourPt_inj H⟩

end MoT.S27F6
