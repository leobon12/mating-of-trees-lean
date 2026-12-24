import MoT.S27UBI

/-!
# Piece 27.U2: the pair of forests and the filled gaps determine the path after time 0

One Borel function of the two forests and of the marked measure of the filled gaps returns,
almost surely, the path `futPath` of boundary lengths of the curve after time `0`.

Two samples with the same data have the same path (`determined`, parts A to G). On a sample over a standard Borel space the conditional law of the
sample given the data is therefore carried by one path, and this path is a Borel function of the data; by `exists_data` (parts H, I) the function
does not depend on the sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27

/-- **27.U2.** There is one Borel function `Ψ` which, for almost every sample, gives back the whole
path of boundary lengths after time `0` from the two forests cut out by the curve and the marked
measure of the fillings of the gaps between the times without an ancestor. -/
theorem n27_U2 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ}
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ),
    ∃ Ψ : (Forest γ .left × Forest γ .right) × Measure (ℝ≥0 × TDisk) → ℝ≥0 → ℝ × ℝ, Measurable Ψ ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        Ψ (halfPair γ κ (h x) η (path ℓ x), fillings γ κ (h x) η (path ℓ x)) = futPath γ (h x) η := by
  intro γ hγ Ω _ P h ξ σ ℓ hS κ hκ
  have hthin : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have : PolishSpace C(ℝ≥0, ℝ × ℝ) := LQGMetric.polishSpace_continuousMap _ _
  obtain ⟨μ, T, hT, hdat⟩ := exists_data hγ hκ
  obtain ⟨g, hg⟩ := ae_cut hγ hκ
  obtain ⟨Ω₀, _, _, P₀, h₀, ξ₀, σ₀, ℓ₀, hS₀⟩ := S27GD.exists_std_sample hγ
  have := hS₀.coupled.prob
  have : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure P₀
  obtain ⟨Y₀, hY₀, hl₀, hd₀⟩ := hdat hS₀
  have hB : Measurable fun x => T (Y₀ x) := hT.comp hY₀
  obtain ⟨pick, hpick, hpick1⟩ := S03A11.exists_pick C(ℝ≥0, ℝ × ℝ)
  set K := condDistrib id (fun x => T (Y₀ x)) P₀ with hK
  set f : Dat → C(ℝ≥0, ℝ × ℝ) := fun d => pick ((K d).map Y₀) with hf
  have hfm : Measurable f := hpick.comp ((Measure.measurable_map Y₀ hY₀).comp K.measurable)
  -- the path is read from the data, on the standard sample
  have hp := (hg hS₀).and hd₀
  have key : ∀ᵐ x ∂P₀, f (T (Y₀ x)) = Y₀ x := by
    have h1 := ae_of_ae_map hB.aemeasurable (S16RA.ae_fibre (μ := P₀) hB (J := id) measurable_id hp)
    filter_upwards [h1, hp] with x k1 k2
    have : IsProbabilityMeasure ((K (T (Y₀ x))).map Y₀) := (Measure.isProbabilityMeasure_map_iff hY₀.aemeasurable).2 inferInstance
    refine hpick1 _ _ ((ae_map_iff hY₀.aemeasurable (measurableSet_singleton _)).2 ?_)
    filter_upwards [k1] with r hr
    obtain ⟨⟨r1, r2, r3⟩, r4⟩ := hr
    obtain ⟨x1, x2, x3⟩ := k2
    refine DFunLike.coe_injective ?_
    rw [r2, x2]
    exact determined hthin r1 x1 (r3.symm.trans ((show T (Y₀ r) = T (Y₀ x) from r4).trans x3))
  have hμ : ∀ᵐ y ∂μ, f (T y) = y := by
    rw [← hl₀]
    exact (ae_map_iff hY₀.aemeasurable (measurableSet_eq_fun (hfm.comp hT) measurable_id)).2 key
  -- every sample
  obtain ⟨Y, hY, hl, hd⟩ := hdat hS
  refine ⟨fun w t => f (Rd γ w) t, measurable_pi_iff.2 fun t => ?_, ?_⟩
  · exact (ContinuousMap.measurable_iff_eval.1 measurable_id t).comp (hfm.comp (measurable_Rd γ))
  · filter_upwards [ae_of_ae_map hY.aemeasurable (hl.symm ▸ hμ), hd] with x k1 k2
    show (fun t => f (sdat γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) t) = _
    rw [← k2.2, k1]
    exact k2.1

end MoT.S27UB
