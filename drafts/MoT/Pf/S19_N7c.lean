import MoT.Pf.S19_N7b
import IGBlueprint.Lib.CurveMeasBase
import MoT.Pf.S18_main

/-!
# 19.N19.7, third part: the increments are measurable in the time and the setting together

For almost every setting, the continuous version of 19.N19.6 equals `D(0, t)` at almost every time `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- A process with continuous paths is measurable in the setting and the time together. -/
theorem aemeasurable_uncurry_of_cont [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ × ℝ)
    (hc : ∀ x, Continuous fun t => Y t x) (hm : ∀ t, AEMeasurable (Y t) P) :
    AEMeasurable (fun p : Ω × ℝ => Y p.2 p.1) (P.prod volume) := by
  have hex : ∀ (n : ℕ) (k : ℤ), ∃ g : Ω → ℝ × ℝ, Measurable g ∧ Y ((k : ℝ) / (n + 1)) =ᵐ[P] g :=
    fun n k => hm _
  choose Z hZ1 hZ2 using hex
  have hZm : ∀ n : ℕ, Measurable fun p : Ω × ℝ => Z n ⌊p.2 * (n + 1)⌋ p.1 := by
    intro n
    have h1 : Measurable fun q : ℤ × Ω => Z n q.1 q.2 := measurable_from_prod_countable_right fun k => hZ1 n k
    have h2 : Measurable fun p : Ω × ℝ => (⌊p.2 * (n + 1)⌋, p.1) :=
      ((measurable_snd.mul_const _).floor).prodMk measurable_fst
    exact Measurable.comp (g := fun q : ℤ × Ω => Z n q.1 q.2) h1 h2
  have hae : ∀ᵐ x ∂P, ∀ (n : ℕ) (k : ℤ), Y ((k : ℝ) / (n + 1)) x = Z n k x :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => hZ2 n k
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hZm n).aemeasurable) ?_
  have hae' : ∀ᵐ p ∂P.prod (volume : Measure ℝ), ∀ (n : ℕ) (k : ℤ), Y ((k : ℝ) / (n + 1)) p.1 = Z n k p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hae
  filter_upwards [hae'] with p hp
  have e : (fun n : ℕ => Z n ⌊p.2 * (n + 1)⌋ p.1) = fun n : ℕ => Y (⌊p.2 * (n + 1)⌋ / (n + 1)) p.1 :=
    funext fun n => (hp n _).symm
  rw [e]
  refine ((hc p.1).tendsto p.2).comp ?_
  have hl : Tendsto (fun n : ℕ => p.2 - 1 / ((n : ℝ) + 1)) atTop (𝓝 p.2) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub p.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hn : (0 : ℝ) < n + 1 := by positivity
    rw [le_div_iff₀ hn, sub_mul, one_div_mul_cancel hn.ne']
    exact (Int.sub_one_lt_floor _).le
  · have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ hn]
    exact Int.floor_le _

/-- The continuous version equals `D(0, t)` at almost every time. -/
theorem ae_ae_eq (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (Y : ℝ → Ω → ℝ × ℝ)
    (hc : ∀ x, Continuous fun t => Y t x) (hm : ∀ t, AEMeasurable (Y t) P) (hY : ∀ t, Y t =ᵐ[P] Dx γ h ξ 0 t) :
    ∀ᵐ x ∂P, ∀ᵐ t : ℝ, Y t x = Dx γ h ξ 0 t x := by
  have := hC.prob
  have hG := aemeasurable_jointD hγ hC
  have hYm := aemeasurable_uncurry_of_cont (P := P) Y hc hm
  obtain ⟨G', hGm, hGe⟩ := hG
  obtain ⟨Y', hYm', hYe⟩ := hYm
  have eG : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, jointD γ h ξ (x, t) = G' (x, t) := Measure.ae_ae_of_ae_prod hGe
  have eY : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, Y t x = Y' (x, t) := Measure.ae_ae_of_ae_prod hYe
  have hswap : ∀ {p : Ω × ℝ → Prop}, (∀ᵐ z ∂P.prod (volume : Measure ℝ), p z) → ∀ᵐ t : ℝ, ∀ᵐ x ∂P, p (x, t) := by
    intro p hp
    have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := P)).quasiMeasurePreserving.ae hp
    exact Measure.ae_ae_of_ae_prod this
  have hS : MeasurableSet {z : Ω × ℝ | Y' z = G' z} :=
    measurableSet_eq_fun hYm' hGm
  have hYG : ∀ᵐ z ∂P.prod (volume : Measure ℝ), Y' z = G' z := by
    have h1 : ∀ᵐ t : ℝ, ∀ᵐ x ∂P, Y' (x, t) = G' (x, t) := by
      filter_upwards [hswap hGe, hswap hYe, Measure.ae_ne volume (0 : ℝ)] with t h1 h2 ht
      filter_upwards [h1, h2, hY t, ae_jointD_fixed hγ hC ht] with x a1 a2 a3 a4
      rw [← a2, ← a1, a3, a4]
    have hS' : MeasurableSet {w : ℝ × Ω | Y' w.swap = G' w.swap} := measurable_swap hS
    have h2 : ∀ᵐ w ∂(volume : Measure ℝ).prod P, Y' w.swap = G' w.swap := (Measure.ae_prod_iff_ae_ae hS').2 h1
    have := (Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h2
    simpa using this
  filter_upwards [eG, eY, Measure.ae_ae_of_ae_prod hYG, ae_jointD hγ hC] with x a1 a2 a3 a4
  filter_upwards [a1, a2, a3, a4] with t b1 b2 b3 b4
  rw [b2, b3, ← b1, b4]

end MoT.Pf.S19_N7
