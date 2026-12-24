import MoT.S26TR12EB
import MoT.S26TR12EA

/-!
# 26.Tr12, part EC: the law of area and size, colour `L`

`law_area`: under the law of the selected jump of colour `L` the area of the timed disk and the size of the jump have the law of the centred area and the
perimeter of the disk with perimeter larger than one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical

namespace MoT.S26TR12

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For MoT.Pf.S24_N10 MoT.S26TR11
open MoT.S02C9 (Mk)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

theorem finite_centred {m : Measure ℂ} (hm : IsHalfArea m) : IsFiniteMeasure (centred m) := by
  have := hm.1; unfold centred; infer_instance

/-- The observation of the tagged bead is measurable. -/
theorem meas_obs (hγ : γ ∈ Ioo (√2) 2) (φ : ℕ → C(Sph, ℝ)) (r : ℝ) :
    AEMeasurable (fun p : HField × ℝ => (tests φ (ENNReal.ofReal (r⁻¹ ^ 2) • centred (qArea γ p.1)), r⁻¹ * (bankTotal γ p.1 .right).toReal)) (Sk24.tagBead γ) := by
  obtain ⟨t, ht, hte⟩ := exists_tests φ
  obtain ⟨c, hc, hce⟩ := exists_centred
  have hA : Measurable (qArea γ : HField → Measure ℂ) := S08K.area_meas γ hWin
  refine ⟨fun p => (t (ENNReal.ofReal (r⁻¹ ^ 2) • c (qArea γ p.1)), r⁻¹ * (bankTotal γ p.1 .right).toReal),
    (ht.comp ((measurable_smul_meas _).comp (hc.comp (hA.comp measurable_fst)))).prodMk
      (((Lim.measurable_bank γ .right).comp measurable_fst).ennreal_toReal.const_mul _), ?_⟩
  filter_upwards [ae_tag hγ] with p hp
  have h1 := finite_centred hp.2
  have h2 : IsFiniteMeasure (ENNReal.ofReal (r⁻¹ ^ 2) • centred (qArea γ p.1)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  show _ = (t (ENNReal.ofReal (r⁻¹ ^ 2) • c (qArea γ p.1)), _)
  rw [hce _ hp.2, hte _ h2]

/-- The limit of the observations along the coupling. -/
theorem obs_lim (hγ : γ ∈ Ioo (√2) 2) {φ : ℕ → C(Sph, ℝ)} (hφ : DenseRange φ) {R : ℕ → ℝ≥0} {Q : Measure (Joint Ω)} {O : ℕ → Joint Ω → HField × ℝ}
    (hO : TagData γ h ξ m R Q O) (Φ : (ℕ → ℝ) × ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, Φ (tests φ (ENNReal.ofReal ((R n : ℝ)⁻¹ ^ 2) • centred (qArea γ (O n w).1)), (R n : ℝ)⁻¹ * (bankTotal γ (O n w).1 .right).toReal) ∂Q)
      atTop (𝓝 (∫ h, Φ (tests φ (centred (qArea γ h)), perimeter γ h) ∂cond (diskField γ 2) {h | 1 < perimeter γ h})) := by
  have hC : 0 < ‖Φ‖ + 1 := by positivity
  have h1 := hO.lim (fun r p => (‖Φ‖ + 1)⁻¹ * Φ (tests φ (ENNReal.ofReal (r⁻¹ ^ 2) • centred (qArea γ p.1)), r⁻¹ * (bankTotal γ p.1 .right).toReal))
    ((‖Φ‖ + 1)⁻¹ * ∫ h, Φ (tests φ (centred (qArea γ h)), perimeter γ h) ∂cond (diskField γ 2) {h | 1 < perimeter γ h})
    (fun r => (Φ.continuous.measurable.comp_aemeasurable (meas_obs hγ φ r)).const_mul _) (fun r x => ?_) ?_
  · have h2 := h1.const_mul (‖Φ‖ + 1)
    simp only [integral_const_mul] at h2
    simpa only [mul_inv_cancel_left₀ hC.ne'] using h2
  · rw [abs_mul, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC, mul_one]
    exact (Φ.norm_coe_le_norm _).trans (by linarith)
  · simp only [integral_const_mul]
    exact (tag_weak hγ hφ Φ).const_mul _

/-- **The law of area and size.** -/
theorem law_area (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) {v₀ : ℝ≥0}
    (hv : 0 < v₀) {N : Measure (Ω × ℝ≥0)} (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}
    (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) {Ψ : Mk → TDisk} (hΨ : Decodes γ P h ξ Ψ) {X : Ω × ℝ≥0 → Measure ℂ × ℝ}
    (hXe : ∀ q, X q = (qArea γ (Ψ (gapMark (path ℓ q.1) (path (futZ γ h ξ) q.1) q.2)).1, jumpSize (path ℓ q.1) (path (futZ γ h ξ) q.1) .left q.2))
    (hX : AEMeasurable X N) :
    N.map X = (cond (diskField γ 2) {h | 1 < perimeter γ h}).map fun D => (centred (qArea γ D), perimeter γ D) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have := hS.coupled.prob
  have := hN.prob
  have := hQ.prob
  set D₀ := cond (diskField γ 2) {h | 1 < perimeter γ h} with hD₀
  obtain ⟨p1, p2, -⟩ := Lim.per_cond hγ'
  have i1 : IsProbabilityMeasure D₀ := cond_isProbabilityMeasure_of_finite p1.ne' p2.ne
  obtain ⟨φ, hφ⟩ := exists_dense
  obtain ⟨t, ht, hte⟩ := exists_tests φ
  obtain ⟨c, hc, hce⟩ := exists_centred
  have hA : Measurable (qArea γ : HField → Measure ℂ) := S08K.area_meas γ hWin
  have hdisk : ∀ᵐ D ∂D₀, IsHalfArea (qArea γ D) := cond_absolutelyContinuous.ae_le ((ae_disk hγ').mono fun D h => h.2)
  have hY : AEMeasurable (fun D => (centred (qArea γ D), perimeter γ D)) D₀ :=
    ⟨fun D => (c (qArea γ D), perimeter γ D), (hc.comp hA).prodMk (Lim.measurable_perimeter γ), hdisk.mono fun D hD => by
      show _ = (c (qArea γ D), perimeter γ D); rw [hce _ hD]⟩
  have hsel := ae_sel hγ hS hv hN hΨ.reads
  have hF : MeasurableSet {p : Measure ℂ × ℝ | IsFiniteMeasure p.1} := by
    have e : {p : Measure ℂ × ℝ | IsFiniteMeasure p.1} = {p | p.1 univ < ⊤} := by ext p; exact ⟨fun h => h.1, fun h => ⟨h⟩⟩
    rw [e]; exact measurableSet_lt ((Measure.measurable_coe .univ).comp measurable_fst) measurable_const
  have hXfin : ∀ᵐ q ∂N, IsFiniteMeasure (X q).1 := hsel.mono fun q hq => by rw [hXe]; exact (hq.1 _ _ hq.2.2).area.1
  have hYfin : ∀ᵐ D ∂D₀, IsFiniteMeasure (centred (qArea γ D)) := hdisk.mono fun D hD => finite_centred hD
  have htm : Measurable fun p : Measure ℂ × ℝ => (t p.1, p.2) := (ht.comp measurable_fst).prodMk measurable_snd
  refine law_ext hφ (t := fun p => t p.1) ((ae_map_iff hX hF).2 hXfin) ((ae_map_iff hY hF).2 hYfin) (ht.comp measurable_fst) (fun p hp => hte _ hp) ?_
  rw [AEMeasurable.map_map_of_aemeasurable htm.aemeasurable hX, AEMeasurable.map_map_of_aemeasurable htm.aemeasurable hY]
  have hfst : AEMeasurable (Prod.fst : Joint Ω → Ω × ℝ≥0) Q := measurable_fst.aemeasurable
  have hTX : AEMeasurable ((fun p : Measure ℂ × ℝ => (t p.1, p.2)) ∘ X) (Q.map Prod.fst) := by
    rw [hQ.actual]; exact htm.comp_aemeasurable hX
  rw [← hQ.actual, AEMeasurable.map_map_of_aemeasurable hTX hfst]
  -- the limit along the coupling
  obtain ⟨O, hO⟩ := exists_tagData hγ hS hm hQ
  obtain ⟨ψ, hψ, hlim⟩ := coupled_lim hγ hS hm hv hN hQ hO φ
  refine lim_law (X := fun k w => (tests φ (ENNReal.ofReal ((R (ψ k) : ℝ)⁻¹ ^ 2) • centred (qArea γ (O (ψ k) w).1)),
    (R (ψ k) : ℝ)⁻¹ * (bankTotal γ (O (ψ k) w).1 .right).toReal)) (fun k => ?_) (hTX.comp_aemeasurable hfst) (htm.comp_aemeasurable hY) ?_ fun Φ => ?_
  · obtain ⟨f, hf, he⟩ := meas_obs hγ φ (R (ψ k) : ℝ)
    exact (hf.comp_aemeasurable (hO.meas (ψ k))).congr ((hO.prop he).mono fun w hw => (hw (ψ k)).symm)
  · have h2 := ae_of_ae_map (f := (Prod.fst : Joint Ω → Ω × ℝ≥0)) hfst (by rw [hQ.actual]; exact hsel)
    filter_upwards [hlim, h2] with w a b
    have hd := b.1 _ _ b.2.2
    have h3 := a _ hd
    have h4 := (hd.area).1
    show Tendsto _ atTop (𝓝 (t (X w.1).1, (X w.1).2))
    have h5 : t (qArea γ (Ψ (gapMark (path ℓ w.1.1) (path (futZ γ h ξ) w.1.1) w.1.2)).1) = _ := hte _ h4
    rw [hXe, h5, ← size_mark b.2.1 b.2.2.lt.le .left]
    exact h3
  · have h1 := (obs_lim hγ hφ hO Φ).comp hψ
    suffices e : ∫ h, Φ (tests φ (centred (qArea γ h)), perimeter γ h) ∂D₀ = ∫ v, Φ (((fun p : Measure ℂ × ℝ => (t p.1, p.2)) ∘
        fun D => (centred (qArea γ D), perimeter γ D)) v) ∂D₀ by
      rw [← e]; exact h1
    refine integral_congr_ae (hdisk.mono fun D hD => ?_)
    show Φ (tests φ (centred (qArea γ D)), _) = Φ (t (centred (qArea γ D)), _)
    rw [hte _ (finite_centred hD)]

end MoT.S26TR12
