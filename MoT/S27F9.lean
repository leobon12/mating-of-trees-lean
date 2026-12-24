import MoT.S27F9B
import MoT.S27F9C
import MoT.S27F9A

/-!
# Piece 27.F9: the looptree of a good path is geodesic; Lemma 27.1 in full

* `geodesic` = `Lev.IsGoodPath.geodesic`, exactly its type;
* `lemma_27_1` = `Lev.lemma_27_1`, exactly its type: with the geodesics.
Text: `paper/parts/40-forest.tex` 143-272.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace MoT.S27F9

open MoT.Lev

open scoped ProbabilityTheory Filter Topology ENNReal Real Classical in
/-- **27.F9.** The looptree of a good path is geodesic: it is proper, and between two different points there is always a third one. -/
theorem geodesic : ∀ {x : ℝ≥0 → ℝ} (h : IsGoodPath x), IsGeodesic (Looptree x) := by
  intro x h
  have := Pf.S27_F5.properSpace h
  exact fun a b => exists_geodesic (exists_between h) a b

open scoped ProbabilityTheory Filter Topology ENNReal Real Classical in
/-- **Lemma 27.1**, with the geodesics. -/
theorem lemma_27_1 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P), ∀ᵐ ω ∂P, IsLooptreePath (path X ω) := by
  intro Ω mΩ P _ p X hp hX
  exact (ae_isGoodPath hp one_pos hX).mono fun _ h => { Pf.S27_F5.core h with geodesic := geodesic h }

end MoT.S27F9
