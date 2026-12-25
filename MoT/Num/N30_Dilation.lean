import MoT.Num.N30_Clock
import MoT.S35J3B

/-!
# The clock under a dilation

`clock_dl`: the clock of the pair in the chart multiplied by `s` is the clock of the pair with all times multiplied by `s²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S35J3

variable {γ CA : ℝ} {x : HField × Curve} {s : ℝ≥0}

theorem big_dl (hγ : Zip.Range γ) (hs : 0 < s) (G : Good γ x) (t : ℝ≥0) (ε : ℝ) :
    bigDisks γ (dl γ s x) (s ^ 2 * t) ε = sc s '' bigDisks γ x t ε := by
  obtain ⟨h0, h2, -⟩ := rng hγ
  have hb := Zip.capOf_spec (drives_dl hs G.drv)
  obtain ⟨h1, -⟩ := scaled hs G.drv hb
  have hi : 0 < (s : ℝ)⁻¹ := inv_pos.2 (NNReal.coe_pos.2 hs)
  have hA : ∀ V ∈ comps x.2, qArea γ (dl γ s x).1 (sc s V) = qArea γ x.1 V := fun V hV => by
    have hVH : V ⊆ IGBlueprint.H := (S29N0.comp_sub hV).trans sdiff_subset
    have hVo : IsOpen V := by
      obtain ⟨t, ht⟩ := (G.cls V hV).2
      exact open_comp G.drv t ht
    have h3 := (S03A4.area_chart ⟨h0, h2⟩ G.area (conf_mul_half hi)).2 (sc s V)
      (by rintro _ ⟨z, hz, rfl⟩; exact (mul_H hs).2 (hVH hz)) ((mu hs).isOpenMap V hVo).measurableSet
    refine h3.trans (congrArg _ ?_)
    exact sc_sc hs V
  have hk : 0 < s ^ 2 := pow_pos hs 2
  ext U
  constructor
  · rintro ⟨a1, a2, a3⟩
    have e : sc s (sc s⁻¹ U) = U := sc_sc' hs U
    rw [← e] at a1 a2 a3
    have b1 : sc s⁻¹ U ∈ comps x.2 := (compl_iff hs h1).1 a1
    refine ⟨sc s⁻¹ U, ⟨b1, ?_, ?_⟩, e⟩
    · have a2' : Zip.closeCap (Zip.capOf (x.2.map (dilation s))) (sc s (sc s⁻¹ U)) ≤ s ^ 2 * t := a2
      rw [closeCap_dl hs h1] at a2'
      exact le_of_mul_le_mul_left a2' hk
    · rwa [hA _ b1] at a3
  · rintro ⟨V, ⟨a1, a2, a3⟩, rfl⟩
    refine ⟨(compl_iff hs h1).2 a1, ?_, ?_⟩
    · show Zip.closeCap (Zip.capOf (x.2.map (dilation s))) (sc s V) ≤ s ^ 2 * t
      rw [closeCap_dl hs h1]; exact mul_le_mul_right a2 _
    · rw [hA V a1]; exact a3

theorem app_dl (hγ : Zip.Range γ) (hs : 0 < s) (G : Good γ x) (t : ℝ≥0) (ε : ℝ) :
    areaCountApp γ CA (dl γ s x) (s ^ 2 * t) ε = areaCountApp γ CA x t ε := by
  unfold areaCountApp
  rw [big_dl hγ hs G, ncard_image_of_injective _ (sc_inj hs)]

/-- **The clock of the dilated pair.** -/
theorem clock_dl (hγ : Zip.Range γ) (hCA : 0 < CA) (hs : 0 < s) (h : Nice γ CA x) (t : ℝ≥0) :
    areaClock γ CA (dl γ s x) (Ioc 0 (s ^ 2 * t)) = areaClock γ CA x (Ioc 0 t) := by
  have hk : 0 < s ^ 2 := pow_pos hs 2
  have hk' : s ^ 2 ≠ 0 := hk.ne'
  have hm : Measurable fun t : ℝ≥0 => s ^ 2 * t := measurable_const.mul measurable_id
  have H := h.isArea hCA
  have e1 : ∀ t : ℝ≥0, (fun t : ℝ≥0 => s ^ 2 * t) ⁻¹' Iic t = Iic ((s ^ 2)⁻¹ * t) := fun t => by
    ext u
    show s ^ 2 * u ≤ t ↔ u ≤ (s ^ 2)⁻¹ * t
    rw [le_inv_mul_iff₀ hk]
  have e2 : ∀ t : ℝ≥0, s ^ 2 * ((s ^ 2)⁻¹ * t) = t := fun t => mul_inv_cancel_left₀ hk' t
  have h1 : IsAreaClock γ CA (dl γ s x) ((areaClock γ CA x).map fun t => s ^ 2 * t) := by
    refine ⟨fun t => ?_, fun t ε hε => ?_, ?_⟩
    · rw [Measure.map_apply hm measurableSet_Iic, e1]; exact H.fin _
    · rw [← e2 t, big_dl hγ hs h.1]; exact (H.cnt _ ε hε).image _
    · have h2 := H.lim.comp (fun t : ℝ≥0 => (s ^ 2)⁻¹ * t) (continuous_const.mul continuous_id)
      have e3 : (fun (ε : ℝ) (t : ℝ≥0) => areaCountApp γ CA (dl γ s x) t ε) = fun ε => (fun t => areaCountApp γ CA x t ε) ∘ fun t => (s ^ 2)⁻¹ * t := by
        funext ε t
        show _ = areaCountApp γ CA x ((s ^ 2)⁻¹ * t) ε
        rw [← app_dl hγ hs h.1, e2]
      have e4 : (fun t : ℝ≥0 => (((areaClock γ CA x).map fun t => s ^ 2 * t) (Iic t)).toReal) =
          (fun t => (areaClock γ CA x (Iic t)).toReal) ∘ fun t => (s ^ 2)⁻¹ * t := by
        funext t
        rw [Measure.map_apply hm measurableSet_Iic, e1]; rfl
      rw [e3, e4]; exact h2
  rw [area_eq h1, Measure.map_apply hm measurableSet_Ioc]
  congr 1; ext u
  show (0 < s ^ 2 * u ∧ s ^ 2 * u ≤ s ^ 2 * t) ↔ (0 < u ∧ u ≤ t)
  rw [mul_pos_iff_of_pos_left hk, mul_le_mul_iff_right₀ hk]

end MoT.N30
