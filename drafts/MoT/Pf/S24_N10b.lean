import MoT.Anc3Test
import MoT.Anc_3_1
import MoT.Anc_3_2
import MoT.Anc_3_text
import MoT.Pf.S24_N10

/-!
# 24.N10, the quantum area: it is one of the area measures of the median chart

This theorem is REDUCED to `anc_3_1`, `anc_3_2` and `anc_3_text_closed`, which are stated and not yet proved; it is kept apart from the
rest of `S24_N10`, which uses the standard axioms only. The area exists, is carried by `ℍ` and charges open sets (3.1); it does not
charge the vertical lines (3.2). The chart `w ↦ i w` of `{Re > 0}` onto `ℍ` turns the horizontal lines into vertical ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology IGBlueprint
open scoped ENNReal

namespace MoT.Pf.S24_N10

theorem qArea_isHalfArea {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (μ : Measure (Fld hWin)) (hμ : MoT.Anc.LocGFF hWin μ) :
    ∀ᵐ h ∂μ, IsFiniteMeasure (MoT.qArea γ h) → IsHalfArea (MoT.qArea γ h) := by
  -- the half plane `{Re > 0}` and its chart onto `ℍ`
  set V : Window := ⟨{z : ℂ | 0 < z.re}, isOpen_lt continuous_const Complex.continuous_re⟩ with hV
  set ψ : ℂ → ℂ := fun z => Complex.I * z with hψ
  have hconf : MoT.Conf ψ V hWin := by
    refine ⟨(differentiable_id.const_mul _).differentiableOn,
      (mul_right_injective₀ Complex.I_ne_zero).injOn, fun z (hz : 0 < z.re) => ?_⟩
    show 0 < (Complex.I * z).im
    simpa using hz
  have hrule := (MoT.Anc.anc_3_1 hγ).1 hWin μ hμ
  have hvert := ((MoT.Anc.anc_3_2 hγ).1 hWin μ hμ).1
  have hμV : MoT.Anc.LocGFF V (μ.map (MoT.chg γ V ψ)) := (MoT.Anc.anc_3_text_closed γ).2.1 ψ hconf hμ
  have hvert' := ae_of_ae_map (MoT.measurable_chg γ hconf).aemeasurable ((MoT.Anc.anc_3_2 hγ).1 V _ hμV).1
  filter_upwards [hrule, hvert, hvert'] with h H h1 h2 hfin
  have R := H.readings
  have hcar : MoT.qArea γ h QuantumZipper.Hᶜ = 0 := R.limit.1
  refine ⟨hfin, hcar, fun B hB hBo hBne => R.diffuse.2 B hB hBo hBne, h1, fun c => ?_⟩
  by_cases hc : 0 < c
  · have hsub : {z : ℂ | z.re = c} ⊆ points V := fun z (hz : z.re = c) => show 0 < z.re from hz ▸ hc
    have himg : ψ '' {z : ℂ | z.re = c} = {z : ℂ | z.im = c} := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        show (Complex.I * z).im = c
        simpa using hz
      · intro (hw : w.im = c)
        refine ⟨-Complex.I * w, ?_, ?_⟩
        · show (-Complex.I * w).re = c
          simpa using hw
        · show Complex.I * (-Complex.I * w) = w
          rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [← himg, ← R.chart V ψ hconf _ hsub (Complex.measurable_re (measurableSet_singleton c))]
    exact h2 c
  · refine measure_mono_null (fun z (hz : z.im = c) => ?_) hcar
    exact fun (hz' : 0 < z.im) => hc (hz ▸ hz')

end MoT.Pf.S24_N10
