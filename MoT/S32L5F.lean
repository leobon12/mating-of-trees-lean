import MoT.S32L5M
import MoT.Pf.S02_B3a

/-!
# 32.L5, part F: the sum of nonnegative marks with the stable intensity is the stable subordinator
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L5

open MoT.Lev MoT.Pf.S02_B3

theorem sub_of_marks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    {J : Ω → Set ℝ≥0} {h : Ω → ℝ≥0 → ℝ} (hN : IsPoisson (fun ω => markMeasure (J ω) fun v => (h ω v).toNNReal) (stableInt β) P)
    (h0 : ∀ᵐ ω ∂P, ∀ v ∈ J ω, 0 ≤ h ω v) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStableSub β 1 A P ∧ ∀ᵐ ω ∂P, StrictMono (path A ω) ∧ Tendsto (path A ω) atTop atTop ∧
      ∀ v, HasSum (fun w : {w // w ∈ J ω ∧ w ≤ v} => h ω w) (A v ω) := by
  refine ⟨_, sub_stable hβ hN, ?_⟩
  filter_upwards [ae_good hβ hN, h0] with ω hm h0
  refine ⟨fun a b hab => NNReal.coe_lt_coe.2 (strictMono_subT hm hab), NNReal.tendsto_coe_atTop.2 (tendsto_atTop_subT hm), fun v => ?_⟩
  have h1 : (subT (markMeasure (J ω) fun v => (h ω v).toNNReal) v : ℝ≥0∞) =
      ∑' w : {w // w ∈ J ω ∧ w ≤ v}, ((h ω w).toNNReal : ℝ≥0∞) := by
    rw [coe_subT hm, lab_apply _ measurableSet_Iic, ← lintegral_indicator (measurableSet_Iic.prod .univ)]
    exact lintegral_mark_le (J ω) (fun v => (h ω v).toNNReal) v measurable_coe_nnreal_ennreal
  have h2 : HasSum (fun w : {w // w ∈ J ω ∧ w ≤ v} => (h ω w).toNNReal) (subT (markMeasure (J ω) fun v => (h ω v).toNNReal) v) := by
    rw [← ENNReal.hasSum_coe, h1]
    exact ENNReal.summable.hasSum
  have h3 := NNReal.hasSum_coe.2 h2
  convert h3 using 1
  funext w
  exact (Real.coe_toNNReal _ (h0 w w.2.1)).symm

end MoT.S32L5
