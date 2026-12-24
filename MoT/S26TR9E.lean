import MoT.S26TR9A
import MoT.S26TR6

/-!
# 26.Tr9, part E: the mark of the selected jump has the limit law

26.Tr6 is `S26TR6.n26_Tr6`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S26TR9

open MoT.Lev MoT.Sk24 MoT.Sk26
open MoT.S02C9 (Mk)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The size and the mark of the gap with the label `q.2`, coordinates exchanged. -/
def datum (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : Ω × ℝ≥0) : ℝ × Mk :=
  (jumpSize (path ℓ q.1) (path Z q.1) .left q.2, Sk02x.swapMark (gapMark (path ℓ q.1) (path Z q.1) q.2))

/-- Under `ℚ_{M,1}` the datum has the law `gapLaw`: 26.Tr6 with the exchange of the coordinates. -/
theorem datum_law {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ)
    (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hm : ∀ t, AEMeasurable (ℓ t) P)
    (hc : ∀ᵐ ω ∂P, IsClock (ancFree (path Z ω)) (path ℓ ω)) (hg : ∀ᵐ ω ∂P, GapClock (expo ρ / 2) (ancFree (path Z ω)) (path ℓ ω))
    {M : ℝ≥0} (hM : 0 < M) {N : Measure (Ω × ℝ≥0)} (hN : IsSelected P ℓ Z .left 1 M N) :
    AEMeasurable (datum ℓ Z) N ∧ N.map (datum ℓ Z) = Sk24.gapLaw σ ρ := by
  obtain ⟨-, -, -, -, h⟩ := S26TR6.n26_Tr6 hσ hρ hZ hm hc hg .left one_pos hM
  obtain ⟨h1, h2⟩ := h N hN
  have hs : Measurable fun d : ℝ × Mk => (d.1, Sk02x.swapMark d.2) := measurable_fst.prodMk (S02CE.measurable_swapMark.comp measurable_snd)
  have hd : AEMeasurable (datum ℓ Z) N := hs.comp_aemeasurable h1
  refine ⟨hd, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map' hf.aemeasurable hd, lintegral_gapLaw hσ hρ hf]
  refine (h2 _ (hf.comp hs)).trans ?_
  unfold limInt
  refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  have hl0 : (0 : ℝ) < l := zero_lt_one.trans hl
  have hf' : Measurable fun q : Mk => f (l, q) := hf.comp (measurable_const.prodMk measurable_id)
  simp only [Real.one_rpow, mul_one]
  rw [coneExc_axis hσ hρ hl0, lintegral_map hf' S02CE.measurable_swapMark]
  rfl

end MoT.S26TR9
