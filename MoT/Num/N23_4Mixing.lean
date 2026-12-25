import MoT.Num.N23_4Pieces
import MoT.Num.N23_4Ergodic
import MoT.Num.N23_4Isotropy

/-! # Proposition 23.4 (e): mixing under dyadic scaling, reduced to the covariance of one construction of the curve

`n23_4_mixing` itself is not proved here. `mixing_of_semiconj` gives its conclusion from: a mixing system `(Ω, P, T)`
carrying the curve `F`, with `F (T x) = scale 2 (F x)` almost surely; a second moment of `ξ(1)`; and isotropy. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open IGBlueprint

namespace MoT.N23.Erg

lemma scale_iterate (c : Contour) (j : ℕ) : ((scale 2)^[j] c).η 1 = (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹ := by
  have h : ∀ (j : ℕ) (t : ℝ), ((scale 2)^[j] c).η t = (2 : ℝ) ^ j • c.η (t / (4 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro t
      rw [Function.iterate_succ_apply']
      change ((2 : ℝ) : ℂ) * ((scale 2)^[j] c).η (t / (2 : ℝ) ^ 2) = _
      rw [ih, ← Complex.real_smul, smul_smul, ← pow_succ']
      congr 2
      rw [div_div, pow_succ']
      norm_num [pow_succ']
  rw [h, one_div]

theorem mixing_of_semiconj {γ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Ω} (hT : MeasurePreserving T P P)
    (hmix : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)))
    {F : Ω → Contour} (hF : Measurable F) (hlaw : P.map F = Sfc.curveLaw γ)
    (hFT : ∀ᵐ x ∂P, F (T x) = scale 2 (F x))
    (hint : Integrable (fun c : Contour => ‖c.η 1‖ ^ 2) (Sfc.curveLaw γ))
    (κ : ℝ) (hiso : ∀ v : ℂ, ∫ c, ⟪v, c.η 1⟫ ^ 2 ∂Sfc.curveLaw γ = κ * ‖v‖ ^ 2) (v : ℂ) :
    Tendsto (fun n : ℕ => eLpNorm (fun c : Contour =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ⟪v, (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹⟫ ^ 2 - κ * ‖v‖ ^ 2) 1
      (Sfc.curveLaw γ)) atTop (𝓝 0) := by
  have heta : ∀ u : ℝ, Measurable fun c : Contour => c.η u := fun u =>
    (measurable_pi_apply u).comp (measurable_fst.comp (comap_measurable _))
  set f : Contour → ℝ := fun c => ⟪v, c.η 1⟫ ^ 2 with hf
  have hfm : Measurable f := ((heta 1).const_inner (c := v)).pow_const 2
  have hfi : Integrable f (Sfc.curveLaw γ) := by
    refine (hint.const_mul (‖v‖ ^ 2)).mono' hfm.aestronglyMeasurable (Eventually.of_forall fun c => ?_)
    rw [hf, Real.norm_eq_abs, abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hfF : Integrable (fun x => f (F x)) P :=
    (show Integrable f (P.map F) by rw [hlaw]; exact hfi).comp_measurable hF
  have hint' : ∫ x, f (F x) ∂P = κ * ‖v‖ ^ 2 := by
    rw [← hiso v, ← hlaw, integral_map hF.aemeasurable hfm.aestronglyMeasurable]
  have hit : ∀ᵐ x ∂P, ∀ j, F (T^[j] x) = (scale 2)^[j] (F x) := by
    have h1 : ∀ j, ∀ᵐ x ∂P, F (T (T^[j] x)) = scale 2 (F (T^[j] x)) := fun j =>
      (hT.iterate j).quasiMeasurePreserving.ae hFT
    filter_upwards [ae_all_iff.2 h1] with x hx j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hx j, ih, Function.iterate_succ_apply' (scale 2)]
  have G := good_of_mixing hT hmix hfF
  refine G.congr fun n => ?_
  have hsm : Measurable fun c : Contour =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ⟪v, (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹⟫ ^ 2 - κ * ‖v‖ ^ 2 :=
    ((Finset.measurable_sum _ fun j _ =>
      (((heta _).const_smul ((2 : ℝ) ^ j)).const_inner (c := v)).pow_const 2).const_mul _).sub_const _
  rw [← hlaw, eLpNorm_map_measure hsm.aestronglyMeasurable hF.aemeasurable]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hit] with x hx
  simp only [dev, hint', Function.comp_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hx j, hf]
  simp only [scale_iterate]

/-- The conclusion of `n23_4_mixing`, from the moments of the diameter, the invariances of the law and one mixing
construction of the curve. -/
theorem mixing_of_covariance {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hrot : ∀ θ : ℝ, (Sfc.curveLaw γ).map (Sfc.rotate θ) = Sfc.curveLaw γ)
    (hscale : ∀ a : ℝ, 0 < a → (Sfc.curveLaw γ).map (scale a) = Sfc.curveLaw γ)
    (hmom : ∫⁻ c, ENNReal.ofReal (Metric.diam (c.interval 0 1) ^ 2) ∂Sfc.curveLaw γ < ⊤)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω}
    (hT : MeasurePreserving T P P)
    (hmix : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)))
    {F : Ω → Contour} (hF : Measurable F) (hlaw : P.map F = Sfc.curveLaw γ)
    (hFT : ∀ᵐ x ∂P, F (T x) = scale 2 (F x)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ, Tendsto (fun n : ℕ => eLpNorm (fun c : Contour =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ⟪v, (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹⟫ ^ 2 - κ * ‖v‖ ^ 2) 1
      (Sfc.curveLaw γ)) atTop (𝓝 0) := by
  have hint := Iso.integrable_sq hγ hmom
  exact ⟨Iso.kappa γ, Iso.kappa_pos hγ hrot hscale hint, fun v =>
    mixing_of_semiconj hT hmix hF hlaw hFT hint _ (Iso.isotropy hrot) v⟩

end MoT.N23.Erg
