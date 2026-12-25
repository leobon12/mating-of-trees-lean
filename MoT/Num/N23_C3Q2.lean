import MoT.Num.N23_C3Def
import IGBlueprint.Lib.LbFin
import IGBlueprint.Lib.N20_2GapF
import IGBlueprint.Lib.N20_0GapAllCuts
import IGBlueprint.Lib.RMkMeas
import IGBlueprint.Lib.ExtBeffaraRadius

/-! # The tilted angle is the radial gap with `(q, ρ, μ) = (κ, 2, 0)` in another clock -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real

namespace MoT.N23

/-- **Clock change**, path by path: with `X_t = 2 θ_{κt/4}` and `B_t = (2/√κ) W_{κt/4}`, the path `θ` is a tilted angle driven by
`W` if and only if `X` solves the gap equation driven by `B` and does not touch `0` and `2π`. -/
theorem tiltEq_iff_gapEq {κ : ℝ≥0} (hκ : 0 < κ) (W θ : ℝ≥0 → ℝ) :
    TiltEq κ W θ ↔
      IGBlueprint.GapEq κ 2 0 (fun t => 2 / Real.sqrt κ * W (κ / 4 * t)) (fun t => 2 * θ (κ / 4 * t)) ∧
        ∀ s, θ s ∈ Ioo 0 π := by
  have hk : (0 : ℝ) < κ := by exact_mod_cast hκ
  set c : ℝ≥0 := κ / 4 with hc
  have hc0 : (c : ℝ) = κ / 4 := by rw [hc]; push_cast; ring
  have hc1 : (0 : ℝ) < c := by rw [hc0]; positivity
  have hcn : c ≠ 0 := by rw [hc]; exact (div_pos hκ (by norm_num)).ne'
  have hcot : ∀ t : ℝ≥0, IGBlueprint.cotInt (fun t => 2 * θ (c * t)) t =
      4 / κ * ∫ u in (0 : ℝ)..((c * t : ℝ≥0) : ℝ), Real.cot (θ u.toNNReal) := by
    intro t
    unfold IGBlueprint.cotInt
    have e : (fun u : ℝ => Real.cot (2 * θ (c * u.toNNReal) / 2)) =
        fun u : ℝ => (fun v : ℝ => Real.cot (θ v.toNNReal)) ((c : ℝ) * u) := by
      funext u
      show _ = Real.cot (θ ((c : ℝ) * u).toNNReal)
      rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.toNNReal_mul (NNReal.coe_nonneg c), Real.toNNReal_coe]
    rw [e, intervalIntegral.integral_comp_mul_left (fun v : ℝ => Real.cot (θ v.toNNReal)) hc1.ne', mul_zero,
      smul_eq_mul, NNReal.coe_mul, hc0, inv_div]
  have hsq : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hnoise : ∀ t : ℝ≥0, Real.sqrt κ * (2 / Real.sqrt κ * W (c * t)) = 2 * W (c * t) := by
    intro t; field_simp
  have hct : ∀ s : ℝ≥0, c * (s / c) = s := fun s => mul_div_cancel₀ s hcn
  constructor
  · rintro ⟨hθc, hθm, heq⟩
    refine ⟨?_, hθm⟩
    have hXc : Continuous fun t : ℝ≥0 => 2 * θ (c * t) := continuous_const.mul (hθc.comp (continuous_const.mul continuous_id))
    have hXm : ∀ t : ℝ≥0, 2 * θ (c * t) ∈ Ioo 0 (2 * π) := fun t =>
      ⟨by linarith [(hθm (c * t)).1], by linarith [(hθm (c * t)).2]⟩
    refine ⟨hXc, Ioo_subset_Icc_self (hXm 0), fun t => ⟨Ioo_subset_Icc_self (hXm t),
      ⟨ae_of_all _ fun u => hXm _, ?_, ?_⟩, ?_⟩⟩
    · exact ((hXc.comp continuous_real_toNNReal).inv₀ fun u => (hXm _).1.ne').intervalIntegrable _ _
    · exact ((continuous_const.sub (hXc.comp continuous_real_toNNReal)).inv₀
        fun u => (sub_pos.2 (hXm _).2).ne').intervalIntegrable _ _
    · rw [hcot t, hnoise t, mul_zero]
      simp only [mul_zero]
      rw [heq (c * t)]
      ring
  · rintro ⟨⟨hXc, -, heq⟩, hθm⟩
    have hθ : θ = fun s => 2 * θ (c * (s / c)) / 2 := by
      funext s; rw [hct]; ring
    refine ⟨?_, hθm, fun s => ?_⟩
    · rw [hθ]
      exact (hXc.comp (continuous_id.div_const c)).div_const 2
    · have h := (heq (s / c)).2.2
      rw [hcot, hnoise] at h
      simp only [mul_zero, hct] at h
      linear_combination h / 2

/-- The invariant laws correspond. -/
theorem map_gapLaw_eq_tiltLaw {κ : ℝ} (hκ : κ ∈ Ioo 0 4) :
    (IGBlueprint.gapLaw κ 2 0).map (fun x => x / 2) = tiltLaw κ := by
  have hh : Measurable fun x : ℝ => x * (2 : ℝ)⁻¹ := measurable_id.mul_const _
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.sin x ^ (8 / κ)) with hf
  have hfm : Measurable f := (Real.measurable_sin.pow_const _).ennreal_ofReal
  have hden : (fun x => ENNReal.ofReal (IGBlueprint.gapDensity κ 2 0 x)) = fun x => f (x * (2 : ℝ)⁻¹) := by
    funext x
    simp only [hf, IGBlueprint.gapDensity, mul_zero, zero_mul, Real.exp_zero, one_mul, ← div_eq_mul_inv]
    norm_num
  have hvol : (volume.restrict (Ioo 0 (2 * π))).map (fun x : ℝ => x * (2 : ℝ)⁻¹) =
      (2 : ℝ≥0∞) • volume.restrict (Ioo 0 π) := by
    have hp : (fun x : ℝ => x * (2 : ℝ)⁻¹) ⁻¹' Ioo 0 π = Ioo 0 (2 * π) := by
      ext x
      simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hp, ← Measure.restrict_map hh measurableSet_Ioo, Real.map_volume_mul_right (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
      Measure.restrict_smul]
    norm_num
  have hmap : (IGBlueprint.weight (volume.restrict (Ioo 0 (2 * π))) (IGBlueprint.gapDensity κ 2 0)).map
      (fun x : ℝ => x * (2 : ℝ)⁻¹) = (2 : ℝ≥0∞) •
        IGBlueprint.weight (volume.restrict (Ioo 0 π)) (fun x => Real.sin x ^ (8 / κ)) := by
    unfold IGBlueprint.weight
    rw [hden, ← hf]
    have : ((volume.restrict (Ioo 0 (2 * π))).withDensity fun x => f (x * (2 : ℝ)⁻¹)).map (fun x : ℝ => x * (2 : ℝ)⁻¹) =
        ((volume.restrict (Ioo 0 (2 * π))).map (fun x : ℝ => x * (2 : ℝ)⁻¹)).withDensity f := by
      ext A hA
      rw [Measure.map_apply hh hA, withDensity_apply _ (hh hA), withDensity_apply _ hA, setLIntegral_map hA hfm hh]
    rw [this, hvol, withDensity_smul_measure]
  have e : (fun x : ℝ => x / 2) = fun x => x * (2 : ℝ)⁻¹ := funext fun x => div_eq_mul_inv x 2
  unfold IGBlueprint.gapLaw tiltLaw IGBlueprint.normalize
  rw [e, Measure.map_smul]
  have hu := congrArg (fun m : Measure ℝ => m univ) hmap
  simp only [Measure.map_apply hh MeasurableSet.univ, preimage_univ, Measure.smul_apply, smul_eq_mul] at hu
  rw [hmap, hu, smul_smul, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_right_comm,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  exact hh.aemeasurable

/-- **Existence.** Every Brownian motion drives a tilted angle from every interior starting point. -/
theorem exists_isTiltedAngle {κ : ℝ} (hκ : κ ∈ Ioo 0 4) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (x : ℝ) (hx : x ∈ Ioo 0 π) :
    ∃ θ : ℝ≥0 → Ω → ℝ, IsTiltedAngle κ x P W θ := by
  obtain ⟨hκ0, hκ4⟩ := hκ
  set k : ℝ≥0 := κ.toNNReal with hk
  have hkc : (k : ℝ) = κ := Real.coe_toNNReal _ hκ0.le
  have hk0 : 0 < k := Real.toNNReal_pos.2 hκ0
  set c : ℝ≥0 := k / 4 with hc
  have hcn : c ≠ 0 := (div_pos hk0 (by norm_num)).ne'
  have hsc : Real.sqrt (c : ℝ) = Real.sqrt κ / 2 := by
    rw [hc, NNReal.coe_div, hkc, Real.sqrt_div hκ0.le]
    norm_num
  obtain ⟨G, hGm, hGc, hG0, hG, hae⟩ := QuantumZipper.RS.exists_good_version0 hW
  set D : ℝ≥0 → Ω → ℝ := fun t ω => -((Real.sqrt (c : ℝ))⁻¹ * G (c * t) ω) with hD
  have hDb : IsBrownianReal D P := (hG.smul hcn).neg
  have hDm : ∀ t, Measurable (D t) := fun t => ((hGm _).const_mul _).neg
  have hDc : ∀ ω, Continuous (D · ω) := fun ω =>
    (continuous_const.mul ((hGc ω).comp (continuous_const.mul continuous_id))).neg
  have hD0 : ∀ ω, D 0 ω = 0 := fun ω => by simp [hD, hG0]
  have h2x : (2 * x : ℝ) ∈ Ioo 0 (2 * π) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2x' : (2 * x : ℝ) ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self h2x
  have hρ : (-2 : ℝ) < 2 := by norm_num
  set X : Ω → ℝ≥0 → ℝ := fun ω => IGBlueprint.Lib.OneLaw.gapPath κ 2 0 (2 * x) D ω with hX
  have hH := IGBlueprint.Lib.LbFin.lbHyp (q := κ) (μ := 0) hDb hDm hDc hD0 hρ h2x'
  have hnc := hH.ae_noCollision (by norm_num) (by rw [neg_sq, Real.sq_sqrt hκ0.le]; linarith) h2x
  have hGd : ∀ᵐ ω ∂P, ω ∈ IGBlueprint.Lib.LbFin.Gd κ 2 0 (2 * x) D P := by
    rw [ae_iff]
    exact IGBlueprint.Lib.LbFin.measure_compl_Gd (q := κ) (μ := 0) hDb hDm hDc hρ h2x'
  have hgood : ∀ᵐ ω ∂P, (∀ s : ℝ≥0, X ω (s / c) / 2 ∈ Ioo 0 π) ∧ X ω 0 = 2 * x ∧
      IGBlueprint.GapEq κ 2 0 (fun t => -D t ω) (X ω) ∧ ∀ t, X ω t ∈ Ioo 0 (2 * π) := by
    filter_upwards [hGd, hnc] with ω hω hn
    have hg := IGBlueprint.Lib.LbFin.goodGap_of_mem hDc hρ hω
    have hE := IGBlueprint.Lib.N20_0.gapEq_of_goodGap hg (hD0 ω)
    have hin : ∀ t, X ω t ∈ Ioo 0 (2 * π) := fun t => by
      have := hn hω t
      rwa [IGBlueprint.Lib.LbFin.Xg_of_mem hω] at this
    have h0 : X ω 0 = 2 * x := by
      have h := hg.2.2.2 0
      simpa [hD0, IGBlueprint.cotInt] using h
    refine ⟨fun s => ?_, h0, hE, hin⟩
    have := hin (s / c)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  refine ⟨fun s ω => X ω (s / c) / 2, hW, fun s => ?_, ?_, ?_⟩
  · have hm := IGBlueprint.Lib.RMk.measurable_gapPath2 (q := κ) (ρ := 2) (μ := 0) hDm hDc hκ0 hρ (s / c)
    have hp : Measurable fun ω : Ω => ((2 * x : ℝ), ω) := Measurable.prodMk measurable_const measurable_id
    exact (hm.comp hp).div_const 2
  · filter_upwards [hgood] with ω h
    rw [zero_div, h.2.1]
    ring
  · filter_upwards [hgood, hae] with ω h hGW
    have e := tiltEq_iff_gapEq hk0 (fun s => W s ω) (fun s => X ω (s / c) / 2)
    rw [hkc] at e
    refine e.2 ⟨?_, h.1⟩
    have e1 : (fun t : ℝ≥0 => 2 / Real.sqrt κ * W (k / 4 * t) ω) = fun t => -D t ω := by
      funext t
      simp only [hD, neg_neg, hsc, hGW, ← hc, inv_div]
    have e2 : (fun t : ℝ≥0 => 2 * (X ω (k / 4 * t / c) / 2)) = X ω := by
      funext t
      rw [← hc, mul_div_cancel_left₀ _ hcn]
      ring
    rw [e1, e2]
    exact h.2.2.1

end MoT.N23
