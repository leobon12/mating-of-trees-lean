import MoT.POIA

/-!
# 32.L5, part M: the point measure of marks (task S32L5)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L5

open MoT.Lev

/-- `IsPoisson` for an almost surely equal random measure. -/
theorem isPoisson_congr {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {N N' : Ω → Measure S} {M : Measure S}
    (h : IsPoisson N M P) (e : ∀ᵐ ω ∂P, N ω = N' ω) : IsPoisson N' M P where
  law A hA hM := (h.law A hA hM).congr (by filter_upwards [e] with ω h; rw [h])
  indep n A hA hM hd := (h.indep n A hA hM hd).congr fun i => by filter_upwards [e] with ω h; simp only [h]

theorem map_markMeasure {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] (J : Set ℝ≥0) (m : ℝ≥0 → S) {φ : S → T}
    (hφ : Measurable φ) : (markMeasure J m).map (Prod.map id φ) = markMeasure J fun v => φ (m v) := by
  have h : Measurable (Prod.map (id : ℝ≥0 → ℝ≥0) φ) := measurable_id.prodMap hφ
  rw [markMeasure, Measure.map_sum h.aemeasurable, markMeasure]
  congr 1
  funext v
  exact Measure.map_dirac' h _

theorem lintegral_markMeasure {S : Type*} [MeasurableSpace S] (J : Set ℝ≥0) (m : ℝ≥0 → S) {f : ℝ≥0 × S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂markMeasure J m = ∑' v : J, f (v, m v) := by
  rw [markMeasure, lintegral_sum_measure]
  exact tsum_congr fun v => lintegral_dirac' _ hf

/-- The sum over the labels `≤ v` as an integral. -/
theorem lintegral_mark_le {S : Type*} [MeasurableSpace S] (J : Set ℝ≥0) (m : ℝ≥0 → S) (v : ℝ≥0) {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, (Iic v ×ˢ univ).indicator (fun q : ℝ≥0 × S => g q.2) q ∂markMeasure J m = ∑' w : {w // w ∈ J ∧ w ≤ v}, g (m w) := by
  have hf : Measurable ((Iic v ×ˢ univ).indicator fun q : ℝ≥0 × S => g q.2) :=
    (hg.comp measurable_snd).indicator (measurableSet_Iic.prod .univ)
  rw [lintegral_markMeasure _ _ hf,
    tsum_subtype J fun w => (Iic v ×ˢ univ).indicator (fun q : ℝ≥0 × S => g q.2) (w, m w)]
  refine Eq.trans ?_ (tsum_subtype {w | w ∈ J ∧ w ≤ v} fun w => g (m w)).symm
  refine tsum_congr fun w => ?_
  by_cases h1 : w ∈ J <;> by_cases h2 : w ≤ v <;> simp [indicator, h1, h2]

/-- Only the marks at the labels count. -/
theorem markMeasure_congr {S : Type*} [MeasurableSpace S] {J : Set ℝ≥0} {m m' : ℝ≥0 → S} (h : ∀ v ∈ J, m v = m' v) :
    markMeasure J m = markMeasure J m' := by
  rw [markMeasure, markMeasure]
  congr 1
  funext v
  rw [h v v.2]

end MoT.S32L5
