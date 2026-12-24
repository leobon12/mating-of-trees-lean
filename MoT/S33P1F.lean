import MoT.S33P1D
import MoT.S33P1E

/-!
# 33.P1, part F: the opening mark with coordinate `d`

For a nice field `h` of perimeter `l`, the point with coordinate `d ∈ (0,l)` cuts the boundary into banks of lengths `d` and `l - d`, and it is
a sample from the length measure if `d` is uniform. `openPosM` is a jointly measurable version of `openPos`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A1B For MoT.Sk33 MoT.Zip

variable {γ l d : ℝ} {h : HField} {e : Side}

theorem sign_sq (e : Side) : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]

theorem sign_opp (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.sign, Side.opp]

theorem measurable_along (e : Side) : Measurable (along e) := by unfold along; fun_prop

theorem along_along (e : Side) (x : ℝ) : along e (along e x) = x := by
  unfold along; linear_combination x * sign_sq e

/-- The length, read in the direction of the sweep. -/
def alongLen (γ : ℝ) (e : Side) (h : HField) : Measure ℝ := (rootLen γ h).map (along e)

theorem openPos_eq (γ : ℝ) (e : Side) (h : HField) (z : ℝ) : openPos γ e h z = along e (quant (alongLen γ e h) z) := by
  have : ∀ s : ℝ, alongLen γ e h (Iic s) = rootLen γ h {y | along e y ≤ s} := fun s => Measure.map_apply (measurable_along e) measurableSet_Iic
  unfold openPos quant
  simp only [this]
  rfl

theorem alongLen_univ (γ : ℝ) (e : Side) (h : HField) : alongLen γ e h univ = rootLen γ h univ := by
  rw [alongLen, Measure.map_apply (measurable_along e) MeasurableSet.univ, preimage_univ]

theorem alongLen_atom (H : Nice γ h) (x : ℝ) : alongLen γ e h {x} = 0 := by
  rw [alongLen, Measure.map_apply (measurable_along e) (measurableSet_singleton x)]
  refine measure_mono_null (fun y hy => ?_) (H.atom (along e x))
  have : along e y = x := hy
  rw [mem_singleton_iff, ← this, along_along]

theorem measurable_ray (s : Side) : MeasurableSet s.ray := measurableSet_lt measurable_const (by fun_prop)

/-- A bank of the disk with the opening mark `c`. -/
theorem bank_at0 (hγ : γ ∈ Ioo 0 2) (H : Nice γ h) (s : Side) (c : ℝ) : bankTotal γ (at0 γ h c) s = rootLen γ h {y | 0 < s.sign * (y - c)} := by
  rw [bankTotal_eq, at0, ← (H.aff hγ c one_pos).whole, (root_aff hγ H.ev c one_pos).2]
  rw [Measure.map_apply (by fun_prop) (measurable_ray s)]
  congr 1
  ext y
  simp [Side.ray]

/-- **The banks at the point with coordinate `d`.** -/
theorem banks_open (hγ : γ ∈ Ioo 0 2) (H : Nice γ h) (hl : rootLen γ h univ = ENNReal.ofReal l) (hd : d ∈ Ioo 0 l) :
    bankD γ e (at0 γ h (openPos γ e h d)) = d ∧ bankA γ e (at0 γ h (openPos γ e h d)) = l - d := by
  have hu := (alongLen_univ γ e h).trans hl
  have hf : IsFiniteMeasure (alongLen γ e h) := ⟨by rw [hu]; exact ENNReal.ofReal_lt_top⟩
  have hlt : ENNReal.ofReal d < alongLen γ e h univ := by
    rw [hu]; exact (ENNReal.ofReal_lt_ofReal_iff (hd.1.trans hd.2)).2 hd.2
  have h1 := quant_iio (alongLen_atom (e := e) H) hd.1 hlt
  set q := quant (alongLen γ e h) d with hq
  have hc : openPos γ e h d = along e q := openPos_eq γ e h d
  have e1 : {y | 0 < e.sign * (y - along e q)} = along e ⁻¹' Iio q := by
    ext y
    simp only [along, mem_ofPred_eq, mem_preimage, mem_Iio]
    have : e.sign * (y - -e.sign * q) = e.sign * y + q := by linear_combination q * sign_sq e
    rw [this]
    constructor <;> intro h <;> linarith
  have e2 : {y | 0 < e.opp.sign * (y - along e q)} = along e ⁻¹' Ioi q := by
    ext y
    simp only [along, mem_ofPred_eq, mem_preimage, mem_Ioi, sign_opp]
    have : -e.sign * (y - -e.sign * q) = -e.sign * y - q := by linear_combination -q * sign_sq e
    rw [this]
    constructor <;> intro h <;> linarith
  have h2 : alongLen γ e h (Ioi q) = ENNReal.ofReal (l - d) := by
    have h3 : alongLen γ e h (Iic q) = ENNReal.ofReal d := by
      rw [← h1, ← Iio_union_right]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [alongLen_atom H, add_zero])) (measure_mono subset_union_left)
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), hu, h3, ENNReal.ofReal_sub _ hd.1.le]
  constructor
  · rw [bankD, bank_at0 hγ H, hc, e1, ← Measure.map_apply (measurable_along e) measurableSet_Iio]
    exact (congrArg ENNReal.toReal h1).trans (ENNReal.toReal_ofReal hd.1.le)
  · rw [bankA, bank_at0 hγ H, hc, e2, ← Measure.map_apply (measurable_along e) measurableSet_Ioi]
    exact (congrArg ENNReal.toReal h2).trans (ENNReal.toReal_ofReal (by linarith [hd.2]))

/-- **The uniform coordinate gives a sample from the length.** -/
theorem lintegral_open (H : Nice γ h) (hl : rootLen γ h univ = ENNReal.ofReal l) (e : Side) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ c, F c ∂qLen γ h = ∫⁻ d in Ioo 0 l, F (openPos γ e h d) := by
  have hu := (alongLen_univ γ e h).trans hl
  obtain ⟨h1, h2⟩ := quant_map hu
  have h3 : rootLen γ h = (alongLen γ e h).map (along e) := by
    rw [alongLen, Measure.map_map (measurable_along e) (measurable_along e),
      show along e ∘ along e = id from funext (along_along e), Measure.map_id]
  rw [← H.whole, h3, lintegral_map hF (measurable_along e)]
  have h4 := lintegral_map' (f := fun x => F (along e x)) ((hF.comp (measurable_along e)).aemeasurable) h1
  rw [h2] at h4
  rw [h4]
  simp only [openPos_eq]

/-! ## Measurability -/

/-- The set on which the opening position is a true quantile. -/
def opSet (γ : ℝ) : Set (HField × ℝ) := {q | rootLen γ q.1 univ < ⊤ ∧ 0 < q.2 ∧ ENNReal.ofReal q.2 < rootLen γ q.1 univ}

/-- A jointly measurable version of `openPos`. -/
def openPosM (γ : ℝ) (e : Side) (q : HField × ℝ) : ℝ := if q ∈ opSet γ then openPos γ e q.1 q.2 else 0

theorem measurable_opSet : MeasurableSet (opSet γ) := by
  have h1 : Measurable fun q : HField × ℝ => rootLen γ q.1 univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp ((measurable_rootLen γ).comp measurable_fst)
  exact (measurableSet_lt h1 measurable_const).inter ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd.ennreal_ofReal h1))

theorem measurable_alongLen (γ : ℝ) (e : Side) : Measurable (alongLen γ e) :=
  (Measure.measurable_map _ (measurable_along e)).comp (measurable_rootLen γ)

theorem measurable_openPosM (γ : ℝ) (e : Side) : Measurable (openPosM γ e) := by
  have h1 : openPosM γ e = fun q => along e (if q ∈ opSet γ then quant (alongLen γ e q.1) q.2 else 0) := by
    funext q
    unfold openPosM
    split_ifs
    · exact openPos_eq γ e q.1 q.2
    · simp [along]
  rw [h1]
  refine (measurable_along e).comp (measurable_of_Iic fun s => ?_)
  have h2 : (fun q : HField × ℝ => if q ∈ opSet γ then quant (alongLen γ e q.1) q.2 else 0) ⁻¹' Iic s =
      (opSet γ ∩ {q | ENNReal.ofReal q.2 ≤ alongLen γ e q.1 (Iic s)}) ∪ ((opSet γ)ᶜ ∩ {_q | (0 : ℝ) ≤ s}) := by
    ext q
    by_cases hq : q ∈ opSet γ
    · have hf : IsFiniteMeasure (alongLen γ e q.1) := ⟨by rw [alongLen_univ]; exact hq.1⟩
      have := quant_le (ρ := alongLen γ e q.1) (s := s) hq.2.1 (by rw [alongLen_univ]; exact hq.2.2)
      simp [hq, this]
    · simp [hq]
  rw [h2]
  refine (measurable_opSet.inter (measurableSet_le measurable_snd.ennreal_ofReal ?_)).union (measurable_opSet.compl.inter (MeasurableSet.const _))
  exact (Measure.measurable_coe measurableSet_Iic).comp ((measurable_alongLen γ e).comp measurable_fst)

theorem openPosM_eq (hl : rootLen γ h univ = ENNReal.ofReal l) (hd : d ∈ Ioo 0 l) : openPosM γ e (h, d) = openPos γ e h d := by
  refine ite_eq_left ⟨?_, hd.1, ?_⟩
  · show rootLen γ h univ < ⊤
    rw [hl]; exact ENNReal.ofReal_lt_top
  · show ENNReal.ofReal d < rootLen γ h univ
    rw [hl]; exact (ENNReal.ofReal_lt_ofReal_iff (hd.1.trans hd.2)).2 hd.2

end MoT.S33P1
