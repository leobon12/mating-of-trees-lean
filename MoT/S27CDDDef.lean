import MoT.S27CDA
import MoT.SfcItemsDef
import MoT.Sk26tDef

/-! # Definitions and lemmas for `S27CDD` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk26t
open MoT.Sk33 (encList)
open MoT.S02C9 (Mk endp Ax measurableSet_Ax)
open MoT.Pf.S02_C0 (cr)
open MoT.Zip (pIdx)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

theorem corr_pos (hγ : γ ∈ Ioo (√2) 2) : 0 < Sk26t.corr γ ∧ Sk26t.corr γ < 1 := by
  have h0 := pos_range hγ
  have hs : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    exact ⟨by nlinarith [hγ.1, Real.sqrt_nonneg 2], by nlinarith [hγ.2, h0.1]⟩
  refine ⟨neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_), ?_⟩
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]
  · have h := (correlation_mem h0).2.2
    rwa [(correlation_mem h0).1] at h

theorem expo_corr (hγ : γ ∈ Ioo (√2) 2) : expo (Sk26t.corr γ) = pIdx γ := by
  have h0 := pos_range hγ
  exact Lev.expo_eq ⟨by have := h0.1; positivity, by nlinarith [h0.1, h0.2]⟩

end MoT.S27CD
