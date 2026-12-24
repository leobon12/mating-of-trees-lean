import MoT.S09B2BG
import MoT.S34J1A
import MoT.Pf.S24_N10

/-!
# 26.B, part A: the area of every bead of the half has a median chart, also after the inversion of the half-plane

`Fine γ g`: the area of `g` is good (3.A4 applies), and if it is finite it is an area measure of 24.N10. `Fine₂`: so is the area in the chart
with `0` and `∞` exchanged. Both hold for almost every field of the class of Section 3 (3.1, 3.A2, 3.A8).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open QuantumZipper.CA (realMobius)

namespace MoT.S26B

open MoT.Pf.S24_N10 MoT.Anc

variable {γ : ℝ}

/-- The area is good, and it has a median chart as soon as it is finite. -/
structure Fine (γ : ℝ) (g : HField) : Prop where
  good : Sk03.AreaGood γ g
  half : IsFiniteMeasure (qArea γ g) → IsHalfArea (qArea γ g)

/-- The inversion `z ↦ -1/z`. -/
def turn : ℂ → ℂ := realMobius 0 (-1) 1 0

theorem turn_eq (z : ℂ) : turn z = -z⁻¹ := by simp [turn, realMobius, div_eq_mul_inv]

theorem conf_turn : Conf turn hWin hWin := S34J1.conf_mob (by norm_num)

/-- `Fine` in the given chart and in the one with `0` and `∞` exchanged. -/
def Fine₂ (γ : ℝ) (g : HField) : Prop := Fine γ g ∧ Fine γ (chg γ hWin turn g)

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

theorem Fine.aff (hγ : γ ∈ Ioo 0 2) {g : HField} (H : Fine γ g) {a : ℝ} (t : ℝ) (ha : 0 < a) : Fine γ (chg γ hWin (chart a t) g) := by
  refine ⟨(S03A4.area_chart hγ H.good (conf_chart t ha)).1, fun hf => ?_⟩
  have e := area_aff hγ H.good t ha
  rw [e] at hf ⊢
  refine isHalfArea_map (H.half ⟨?_⟩) (inv_pos.2 ha)
  have := hf.measure_univ_lt_top
  rwa [map_univ] at this

theorem mulChart_eq (a : ℝ) : mulChart (a : ℂ) = chart a 0 := by funext z; simp [mulChart, chart]

theorem Fine₂.dil (hγ : γ ∈ Ioo 0 2) {g : HField} (H : Fine₂ γ g) {a : ℝ} (ha : 0 < a) : Fine₂ γ (chg γ hWin (mulChart (a : ℂ)) g) := by
  rw [mulChart_eq]
  refine ⟨H.1.aff hγ 0 ha, ?_⟩
  have e : chg γ hWin turn (chg γ hWin (chart a 0) g) = chg γ hWin (chart a⁻¹ 0) (chg γ hWin turn g) := by
    rw [chg_comp γ (conf_chart 0 ha) conf_turn, chg_comp γ conf_turn (conf_chart 0 (inv_pos.2 ha))]
    refine S34J1.chg_eqOn (fun z _ => ?_) g
    simp only [Function.comp, turn_eq, chart, Complex.ofReal_zero, Complex.ofReal_inv, add_zero, mul_inv, inv_inv, mul_neg]
  rw [e]
  exact H.2.aff hγ 0 (inv_pos.2 ha)

/-- Almost every field of the class is fine. -/
theorem ae_fine (hγ : γ ∈ Ioo 0 2) {μ : Measure HField} (hμ : LocGFF hWin μ) : ∀ᵐ g ∂μ, Fine γ g := by
  filter_upwards [S09B2B.ae_readings hγ hμ, (S03A8.sections_null hγ hWin μ hμ).1, S03A8.horizontal_null hγ hWin μ hμ] with g h1 h2 h3
  exact ⟨h1.1, fun hf => ⟨hf, h1.2.limit.1, fun B hB ho hn => h1.2.diffuse.2 B hB ho hn, h2, h3⟩⟩

theorem ae_fine₂ (hγ : γ ∈ Ioo 0 2) {μ : Measure HField} (hμ : LocGFF hWin μ) : ∀ᵐ g ∂μ, Fine₂ γ g :=
  (ae_fine hγ hμ).and (ae_of_ae_map (measurable_chg γ conf_turn).aemeasurable (ae_fine hγ (S03S2.locGFF_chg γ conf_turn hμ)))

end MoT.S26B
