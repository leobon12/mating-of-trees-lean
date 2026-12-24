import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.FullED
import MoT.FullEC

/-!
# Items for every embedding, part E: area, clock and curve in another chart

`area_mul`: the area of the field in the chart `z ↦ m⁻¹ z`. `curve_mul`: the curve timed by this area is `m` times the old one. `exists_moved`: a sample of
`AnyCoupled` is, with one uniform variable, a sample `(h₀, η₀)` of the first-hit chart moved by `z ↦ m z`; `ae_times_any`: a null event of the curve is not
seen from almost every quantum time, in the given chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

local notation "I" => unitInterval

open MoT.Sfc MoT.Pf.S17_N17_2 MoT.S26TRA

variable {γ : ℝ}

theorem mul_me {m : ℂ} (hm : m ≠ 0) : MeasurableEmbedding fun z : ℂ => m * z := (Homeomorph.mulLeft₀ m hm).measurableEmbedding

/-- **The area in the chart `z ↦ m⁻¹ z`** is the image of the area under `z ↦ m z`. -/
theorem area_mul (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {m : ℂ} (hm : m ≠ 0) :
    planeArea γ (chg γ ⊤ (fun z => m⁻¹ * z) h) = (planeArea γ h).map fun z => m * z := by
  have hs := inv_ne_zero hm
  have hf := S05M4.conf_del hs
  have hf' := S05M4.conf_del (inv_ne_zero hs)
  obtain ⟨H1, h1⟩ := S03A4.area_chart hγ H hf
  have hU : MeasurableSet (points deletedPlane) := deletedPlane.isOpen.measurableSet
  have e : restrictField deletedPlane (chg γ ⊤ (mulChart m⁻¹) h) = chg γ deletedPlane (mulChart m⁻¹) (restrictField deletedPlane h) := by
    rw [S03S2.rest_chg γ (conf_mul_plane hs) le_top, ← S03S2.chg_rest γ hf le_top]
  ext B hB
  rw [(mul_me hm).map_apply]
  show qArea γ (restrictField deletedPlane (chg γ ⊤ (mulChart m⁻¹) h)) B = qArea γ (restrictField deletedPlane h) _
  have e2 : (fun z : ℂ => m * z) ⁻¹' B = mulChart m⁻¹ '' B := by
    ext z
    constructor
    · intro hz; exact ⟨m * z, hz, inv_mul_cancel_left₀ hm z⟩
    · rintro ⟨w, hw, rfl⟩
      show m * (m⁻¹ * w) ∈ B
      rwa [mul_inv_cancel_left₀ hm]
  rw [e, S05M4.qArea_dom H1, h1 _ inter_subset_right (hB.inter hU), image_inter (show Function.Injective (mulChart m⁻¹) from mul_right_injective₀ hs),
    S05M4.image_dom hs hf hf', e2, ← S05M4.qArea_dom H]

theorem interval_dilate (m : ℂ) (c : Contour) (s t : ℝ) : (dilate m c).interval s t = (fun z => m * z) '' c.interval s t := by
  show (fun u => m * c.η u) '' Icc s t = _ '' (c.η '' Icc s t)
  rw [image_image]

theorem time_dilate {μ : Measure ℂ} {c : Contour} (h : MeasureTime μ c) {m : ℂ} (hm : m ≠ 0) :
    MeasureTime (μ.map fun z => m * z) (dilate m c) := fun s t hst => by
  rw [interval_dilate, (mul_me hm).map_apply, preimage_image_eq _ (mul_right_injective₀ hm), h s t hst]

theorem dilate_retime (m : ℂ) (c : Contour) (τ : ℝ → ℝ) : dilate m (retime c τ) = retime (dilate m c) τ := rfl

theorem reroot_dilate (m : ℂ) (c : Contour) (t : ℝ) : reroot (dilate m c) t = dilate m (reroot c t) :=
  congrArg Contour.mk (funext fun _ => (mul_sub _ _ _).symm)

/-- **The curve timed by the area** in the new chart, and the change of clock. -/
theorem curve_mul (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {ξ : Contour} (hξ : ξ ∈ Md) {m : ℂ} (hm : m ≠ 0)
    (hT : MeasureTime (planeArea γ h) (quantumCurve γ h ξ)) {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (hτ : ξ = retime (quantumCurve γ h ξ) τ) :
    quantumCurve γ (chg γ ⊤ (fun z => m⁻¹ * z) h) (clocked volume (dilate m ξ)) = dilate m (quantumCurve γ h ξ) ∧
      ∃ σ : ℝ ≃o ℝ, σ 0 = 0 ∧ clocked volume (dilate m ξ) = retime (dilate m (quantumCurve γ h ξ)) σ := by
  have hn : 0 < (‖m‖ ^ 2)⁻¹ := by positivity
  let σ : ℝ ≃o ℝ := (OrderIso.mulLeft₀ _ hn).trans τ
  have hσ0 : σ 0 = 0 := by show τ (_ * 0) = 0; rw [mul_zero, h0]
  have e : clocked volume (dilate m ξ) = retime (dilate m (quantumCurve γ h ξ)) σ := by
    rw [clocked_dilate hξ hm]
    conv_lhs => rw [hτ]
    rfl
  refine ⟨?_, σ, hσ0, e⟩
  show clocked (planeArea γ (chg γ ⊤ (fun z => m⁻¹ * z) h)) _ = _
  rw [area_mul hγ H hm]
  exact clocked_unique (time_dilate hT hm) σ hσ0 e

/-- What is known of a sample and its image in another chart. -/
structure Moved (γ : ℝ) (m : ℂ) (h₀ : PlaneField) (ξ₀ : Contour) (h : PlaneField) (ξ : Contour) : Prop where
  ne : m ≠ 0
  field : h = chg γ ⊤ (fun z => m⁻¹ * z) h₀
  curve : quantumCurve γ h ξ = dilate m (quantumCurve γ h₀ ξ₀)
  area : planeArea γ h = (planeArea γ h₀).map fun z => m * z
  time : MeasureTime (planeArea γ h) (quantumCurve γ h ξ)
  clock : ∃ σ : ℝ ≃o ℝ, σ 0 = 0 ∧ ξ = retime (quantumCurve γ h ξ) σ
  proper : (quantumCurve γ h₀ ξ₀).proper
  onto : Function.Surjective (quantumCurve γ h₀ ξ₀).η
  zero : (quantumCurve γ h₀ ξ₀).η 0 = 0
  md : ξ ∈ Md
  md₀ : ξ₀ ∈ Md
  lebesgue : ξ = clocked volume (dilate m ξ₀)

theorem Moved.sim {m : ℂ} {h₀ h : PlaneField} {ξ₀ ξ : Contour} (H : Moved γ m h₀ ξ₀ h ξ) :
    (h, quantumCurve γ h ξ) = similar γ m (h₀, quantumCurve γ h₀ ξ₀) := Prod.ext H.field H.curve

/-- **A cone in any embedding with an independent curve** is a sample of the first-hit chart moved by a similarity. -/
theorem exists_moved (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : AnyCoupled γ P h ξ) :
    ∃ (h₀ : Ω × I → PlaneField) (ξ₀ : Ω × I → Contour), Coupled γ (P.prod (volume : Measure I)) h₀ ξ₀ ∧
      ∀ᵐ q ∂P.prod (volume : Measure I), ∃ m : ℂ, Moved γ m (h₀ q) (ξ₀ q) (h q.1) (ξ q.1) := by
  obtain ⟨h₀, ξ₀, hC₀, H⟩ := exists_coupling hγ hC
  have := hC.prob
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hA : ∀ᵐ q ∂P.prod (volume : Measure I), Sk03.AreaGood γ (restrictField deletedPlane (h₀ q)) := by
    refine ae_of_ae_map (p := fun g => Sk03.AreaGood γ (restrictField deletedPlane g)) hC₀.field.1 ?_
    rw [hC₀.field.2]; exact S05M4.ae_cone hγ hW
  have hM : ∀ᵐ x ∂P, ξ x ∈ Md := by
    refine ae_of_ae_map (p := fun c => c ∈ Md) hC.curve.1 ?_
    rw [hC.curve.2]; exact ae_Md hγ
  refine ⟨h₀, ξ₀, hC₀, ?_⟩
  filter_upwards [H, hA, MoT.Pf.S17_N17_3.quantum_clock γ hγ _ _ _ hC₀, ae_add hM] with q ⟨m, hm, e1, hMd, e2⟩ h1 h2 h3
  obtain ⟨hT, hp, hs, -, hz, τ, -, h0, hτ⟩ := h2
  obtain ⟨g1, σ, hσ, g2⟩ := curve_mul hγ h1 hMd hm hT h0 hτ
  have g3 := area_mul hγ h1 hm
  rw [← e1] at g1 g3
  rw [← e2] at g1 g2
  exact ⟨m, hm, e1, g1, g3, by rw [g1, g3]; exact time_dilate hT hm, ⟨σ, hσ, by rw [g1]; exact g2⟩, hp, hs, hz, h3, hMd, e2⟩

theorem retime_inv {c d : Contour} {σ : ℝ ≃o ℝ} (h : c = retime d σ) : d = retime c σ.symm := by rw [h, S17BR.retime_symm]

/-- From almost every point of the area to almost every time. -/
theorem times_core {N : Contour → Prop} {μ : Measure ℂ} {c d : Contour} {σ : ℝ ≃o ℝ} (hc : c.atArea) (hσ : d = retime c σ)
    (hmap : μ = volume.map d.η) (hmul : μ {z | (d.η ⁻¹' {z}).Nontrivial} = 0) (h1 : ∀ᵐ z ∂μ, N (S17BR.moved (z, c))) :
    ∀ᵐ s : ℝ, N (clocked volume (reroot d s)) := by
  have hcont : Continuous d.η := by rw [hσ]; exact hc.1.1.comp σ.continuous
  have hz := h1.and (measure_eq_zero_iff_ae_notMem.1 hmul)
  rw [hmap] at hz
  filter_upwards [ae_of_ae_map hcont.measurable.aemeasurable hz] with s hs
  obtain ⟨h5, h6⟩ := hs
  have hval : d.η s = c.η (σ s) := by rw [hσ]; rfl
  have hfib : c.η ⁻¹' {d.η s} = {σ s} := by
    refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · have hx' : c.η x = d.η s := hx
      have h7 : σ.symm x ∈ d.η ⁻¹' {d.η s} := by
        show d.η (σ.symm x) = _
        rw [← hx', hσ]
        exact congrArg c.η (σ.apply_symm_apply x)
      have h8 : σ.symm x = s := not_nontrivial_iff.1 h6 h7 rfl
      show x = σ s
      rw [← h8, σ.apply_symm_apply]
    · rw [mem_singleton_iff.1 hx]; exact hval.symm
  have hthr : c.through (d.η s) = σ s := by
    show sInf _ = _
    rw [hfib, csInf_singleton]
  rw [S17BR.moved_eq ⟨hc.1, hc.2.1⟩, hthr] at h5
  rw [hσ, (S17BR.clocked_reroot hc σ s).2]
  exact h5

/-- **The curve at almost every quantum time**, in any embedding. -/
theorem ae_times_any (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : AnyCoupled γ P h ξ) {N : Contour → Prop} (hN : ∀ᵐ c ∂curveLaw γ, N c) :
    ∀ᵐ x ∂P, ∀ᵐ s : ℝ, N (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) s)) := by
  have := hC.prob
  have hj : P.map (fun x => (h x, ξ x)) = (P.map h).prod (curveLaw γ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.meas hC.curve.1).1 hC.indep, hC.curve.2]
  have h1 := ae_of_ae_map (p := fun p : PlaneField × Contour => ∀ᵐ z ∂planeArea γ p.1, N (S17BR.moved (z, p.2))) (hC.meas.prodMk hC.curve.1)
    (by rw [hj]; exact ae_any hγ hN)
  obtain ⟨h₀, ξ₀, hC₀, H⟩ := exists_moved hγ hC
  refine ae_strip (ν := (volume : Measure I)) ?_
  filter_upwards [ae_add h1, H, MoT.Pf.S17_N17_3.n17_3_area γ hγ _ _ _ hC₀] with q h2 ⟨m, hm⟩ h3
  obtain ⟨hmap, -, hmul, -⟩ := h3
  obtain ⟨σ, -, hσ⟩ := hm.clock
  have hcont := hm.proper.1
  refine times_core ⟨hm.md.1.1.1, hm.md.1.1.2, area_of_md hm.md⟩ (retime_inv hσ) ?_ ?_ h2
  · rw [hm.area, hmap, Measure.map_map (mul_me hm.ne).measurable hcont.measurable, hm.curve]; rfl
  · rw [hm.area, (mul_me hm.ne).map_apply, hm.curve]
    refine measure_mono_null (fun z hz => ?_) hmul
    have e : (dilate m (quantumCurve γ (h₀ q) (ξ₀ q))).η ⁻¹' {m * z} = (quantumCurve γ (h₀ q) (ξ₀ q)).η ⁻¹' {z} := by
      ext t; exact (mul_right_injective₀ hm.ne).eq_iff
    show (_ : Set ℝ).Nontrivial
    rw [← e]; exact hz

end MoT.Full
