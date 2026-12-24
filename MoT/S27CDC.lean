import MoT.S27CDB
import MoT.S27CDA
import MoT.S15A1F

/-!
# 27.C4, part C: the intensity of the list of one forest

`polar`: the gap measure in polar form, `n = ∑_b ∫ c c_p l^{-1-p} (excursion to the point l of the axis b) dl`. With 26.Tr15a the image of `dv n(dq)`
under `toPt` is `κ c dv levyUp p(dl) rootedAt l`; for `κ = 1/c` this is the intensity of the forested line (`intensity`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27
open MoT.S02C9 (Mk endp Ax measurable_crJ measurableSet_Ax)
open MoT.Pf.S02_C0 (cr)
open MoT.Sk02x (axPt)
open MoT.S26TR6 (ax)
open MoT.Zip (pIdx)

variable {γ σ ρ c : ℝ} {n : Measure Mk}

/-- The polar form of the gap measure. -/
def Polar (σ ρ c : ℝ) (n : Measure Mk) : Prop := ∀ f : Mk → ℝ≥0∞, Measurable f → ∫⁻ q, f q ∂n =
  ∑ b, ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * l ^ (-1 - expo ρ)) * ∫⁻ q, f q ∂coneExc σ ρ (axPt b l)

/-- Integral over the marks which end on the axis `b`. -/
theorem int_axis (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hn : Polar σ ρ c n) (b : Bool) {f : Mk → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, (Ax b).indicator f q ∂n =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * l ^ (-1 - expo ρ)) * ∫⁻ q, f q ∂coneExc σ ρ (axPt b l) := by
  rw [hn _ (hf.indicator (measurableSet_Ax b)), Finset.sum_eq_single b (fun b' _ hb => ?_) fun h => absurd (Finset.mem_univ _) h]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    congr 1
    refine lintegral_congr_ae ((S26TR6.ae_endp hσ hρ b hl).mono fun q hq => ?_)
    refine indicator_of_mem (s := Ax b) (show 0 < cr b (endp q) ∧ cr (!b) (endp q) = 0 from ?_) f
    rw [hq, S26TR6.cr_axPt, S26TR6.cr_axPt, ite_eq_left rfl, ite_eq_right (by cases b <;> decide)]
    exact ⟨hl, rfl⟩
  · refine (setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_).trans lintegral_zero
    have h1 : ∫⁻ q, (Ax b).indicator f q ∂coneExc σ ρ (axPt b' l) = 0 := by
      refine (lintegral_congr_ae ((S26TR6.ae_endp hσ hρ b' hl).mono fun q hq => ?_)).trans lintegral_zero
      refine indicator_of_notMem (s := Ax b) (fun hx => ?_) f
      have h2 : 0 < cr b (endp q) := hx.1
      rw [hq, S26TR6.cr_axPt, ite_eq_right hb] at h2
      exact lt_irrefl _ h2
    rw [h1, mul_zero]

/-- **The intensity of the list of the side `s`.** -/
theorem intensity [SigmaFinite n] (hγ : γ ∈ Ioo (√2) 2) (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hp : expo ρ = pIdx γ) (hn : Polar σ ρ c n)
    {κ : ℝ≥0} (hκ : 0 < κ) (hc : κ * c = 1) {Ψ : Mk → TDisk} (hΨ : Measurable Ψ) (s : Side)
    (hR : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), (coneExc σ ρ (jumpVec s l)).map (fun q => (Ψ q).disk γ) = rootedAt γ l) :
    ((leb.prod n).restrict (univ ×ˢ Ax (ax s))).map (toPt γ κ Ψ (ax s)) = lineInt hγ := by
  have hT := measurable_toPt γ κ hΨ (ax s)
  have hA : MeasurableSet ((univ : Set ℝ≥0) ×ˢ Ax (ax s)) := MeasurableSet.univ.prod (measurableSet_Ax _)
  have hD : Measurable fun q : Mk => (Ψ q).disk γ := (measurable_disk γ).comp hΨ
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  set K := rootKer hγ with hK
  -- the integral over size and disk
  have ha : ∀ v : ℝ≥0, Measurable fun x : ℝ × RDisk γ => g (v, x) := fun v => hg.comp measurable_prodMk_left
  set G : ℝ≥0 → ℝ≥0∞ := fun v => ∫⁻ x, g (v, x) ∂(Sec27.levyUp (pIdx γ) ⊗ₘ K) with hG
  have hGm : Measurable G := hg.lintegral_prod_right'
  have h1 : ∀ v : ℝ≥0, ∫⁻ q, (Ax (ax s)).indicator (fun q => g (toPt γ κ Ψ (ax s) (v, q))) q ∂n = ENNReal.ofReal c * G (κ⁻¹ * v) := by
    intro v
    have hf : Measurable fun q : Mk => g (toPt γ κ Ψ (ax s) (v, q)) := (hg.comp hT).comp measurable_prodMk_left
    have hm : Measurable fun l : ℝ => ∫⁻ d, g (κ⁻¹ * v, l, d) ∂K l := (ha _).lintegral_kernel_prod_right'
    have hw : Measurable fun l : ℝ => ENNReal.ofReal (cStable (pIdx γ) * l ^ (-1 - pIdx γ)) := by fun_prop
    have hc0 : 0 ≤ c := by
      have : (0 : ℝ) < κ := NNReal.coe_pos.2 hκ
      by_contra h
      nlinarith [mul_neg_of_pos_of_neg this (not_le.1 h)]
    rw [int_axis hσ hρ hn _ hf, hG]
    dsimp only
    rw [Measure.lintegral_compProd (ha _), Sec27.levyUp,
      lintegral_withDensity_eq_lintegral_mul _ hw (g := fun l => ∫⁻ d, g (κ⁻¹ * v, l, d) ∂K l) hm, ← lintegral_const_mul _ (hw.mul hm)]
    refine lintegral_congr_ae ?_
    filter_upwards [hR, ae_restrict_mem measurableSet_Ioi] with l h2 hl
    rw [hp, Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul hc0, ← mul_assoc]
    congr 1
    rw [hK, rootKer_apply hγ hl, ← h2, lintegral_map (f := fun d => g (κ⁻¹ * v, l, d)) ((ha _).comp measurable_prodMk_left) hD]
    refine lintegral_congr_ae ((S26TR6.ae_endp hσ hρ (ax s) hl).mono fun q hq => ?_)
    dsimp only
    rw [toPt, hq, S26TR6.cr_axPt, ite_eq_left rfl, div_eq_inv_mul]
  have hF : Measurable (((univ : Set ℝ≥0) ×ˢ Ax (ax s)).indicator (fun x => g (toPt γ κ Ψ (ax s) x))) := (hg.comp hT).indicator hA
  rw [lintegral_map hg hT, ← lintegral_indicator hA, lintegral_prod _ hF.aemeasurable]
  have h3 : ∀ v : ℝ≥0, ∫⁻ q, ((univ : Set ℝ≥0) ×ˢ Ax (ax s)).indicator (fun x => g (toPt γ κ Ψ (ax s) x)) (v, q) ∂n =
      ENNReal.ofReal c * G (κ⁻¹ * v) := fun v => by
    rw [← h1 v]
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ Ax (ax s)
    · rw [indicator_of_mem hq, indicator_of_mem (show (v, q) ∈ (univ : Set ℝ≥0) ×ˢ Ax (ax s) from ⟨mem_univ _, hq⟩)]
    · rw [indicator_of_notMem hq, indicator_of_notMem fun h : (v, q) ∈ (univ : Set ℝ≥0) ×ˢ Ax (ax s) => hq h.2]
  have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
  rw [lintegral_congr h3, lintegral_const_mul (f := fun v => G (κ⁻¹ * v)) _ (hGm.comp (measurable_const_mul _)), S15A1.leb_scale hGm hκ', lineInt,
    lintegral_prod _ hg.aemeasurable, ← mul_assoc]
  have h4 : ENNReal.ofReal c * ((κ⁻¹ : ℝ≥0) : ℝ≥0∞)⁻¹ = 1 := by
    rw [← ENNReal.coe_inv hκ'.ne', inv_inv, ← ENNReal.ofReal_coe_nnreal, mul_comm, ← ENNReal.ofReal_mul κ.coe_nonneg, hc, ENNReal.ofReal_one]
  rw [h4, one_mul]

end MoT.S27CD
