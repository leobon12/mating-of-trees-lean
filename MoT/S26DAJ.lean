import IGBlueprint.Lib.N72_7FinAcsMea
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S03A4
import MoT.Pf.S24_N10

/-!
# 26.D, part J: the inversion and the affine charts of the half-plane

Short copies of facts of `S26BA` (26.B), whose imports reach join files.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Pf.S24_N10

variable {γ : ℝ}

/-- The inversion `z ↦ -1/z` of the half-plane. -/
def turn (z : ℂ) : ℂ := -z⁻¹

theorem ne_zero_of_mem {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := by
  have hz' : 0 < z.im := by
    have h1 : z ∈ IGBlueprint.H := Lib.N4_1.points_hWin ▸ hz
    exact h1
  rintro rfl; exact lt_irrefl _ hz'

theorem conf_turn : Conf turn hWin hWin where
  diff z hz := (differentiableAt_inv (ne_zero_of_mem hz)).neg.differentiableWithinAt
  inj z _ w _ h := inv_injective (neg_injective h)
  maps z hz := by
    have hz' : 0 < z.im := hz
    show 0 < (-z⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz' (Complex.normSq_pos.2 (ne_zero_of_mem hz))

theorem conf_chart {a : ℝ} (t : ℝ) (ha : 0 < a) : Conf (chart a t) hWin hWin where
  diff := by unfold chart; fun_prop
  inj z _ w _ h := by
    have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    exact mul_left_cancel₀ hac (add_right_cancel h)
  maps z hz := by
    show 0 < (chart a t z).im
    rw [chart_im]; exact mul_pos ha hz

theorem chart_inv {a : ℝ} (t : ℝ) (ha : 0 < a) (z : ℂ) : chart a t (chart a⁻¹ (-t / a) z) = z ∧ chart a⁻¹ (-t / a) (chart a t z) = z := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  unfold chart
  push_cast
  constructor <;> (field_simp; ring)

/-- The area in the chart `z ↦ a z + t`. -/
theorem area_aff (hγ : γ ∈ Ioo 0 2) {g : HField} (H : Sk03.AreaGood γ g) {a : ℝ} (t : ℝ) (ha : 0 < a) :
    qArea γ (chg γ hWin (chart a t) g) = (qArea γ g).map (chart a⁻¹ (-t / a)) := by
  obtain ⟨h1, h2⟩ := S03A4.area_chart hγ H (conf_chart t ha)
  have hm := (continuous_chart_map a⁻¹ (-t / a)).measurable
  have hHm : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have hH : ∀ z, chart a⁻¹ (-t / a) z ∈ points hWin ↔ z ∈ points hWin := fun z => by
    show 0 < (chart _ _ z).im ↔ 0 < z.im
    rw [chart_im, mul_pos_iff_of_pos_left (inv_pos.2 ha)]
  ext B hB
  rw [Measure.map_apply hm hB, ← measure_inter_conull (t := points hWin) h1.lim.1, h2 _ inter_subset_right (hB.inter hHm),
    ← measure_inter_conull (s := chart a⁻¹ (-t / a) ⁻¹' B) (t := points hWin) H.lim.1]
  congr 1
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hwH⟩, rfl⟩
    exact ⟨by rw [mem_preimage, (chart_inv t ha w).2]; exact hw, (conf_chart t ha).maps hwH⟩
  · rintro ⟨hz, hzH⟩
    exact ⟨_, ⟨hz, (hH z).2 hzH⟩, (chart_inv t ha z).1⟩

end MoT.S26DA
