import MoT.S26TRAA
import MoT.S17BRD

/-!
# Items for every embedding, part D: the walks at the root and complex factors

`EqvC k c`: `c` is a good curve and for almost every factor `m : ℂ` the walks of the dilated curve are the dilated walks (`S26TRA.Eqv` has positive factors only).
Two good curves which are dilations of each other have dilated walks (`walks_of_eqvC`). `ae_any`: a null event of the curve is not seen at almost every
point of the area, for a field of any law independent of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b MoT.S26TRA
open IGBlueprint.Lib IGBlueprint.Lib.N32_3Fin IGBlueprint.Lib.N32_2Fin

/-- `c` is a good curve, and for almost every `m : ℂ` the walks of the dilated curve are the dilated walks. -/
def EqvC (k : ℝ) (c : Contour) : Prop :=
  c ∈ Md ∧ ∀ᵐ m : ℂ, m ≠ 0 → rootWalks k (clocked volume (dilate m c)) = dp m (rootWalks k c)

/-- A Borel version of the dilation in area time, in curve and factor. -/
def dvC (q : Contour × ℂ) : Contour := ⟨fun t => q.2 * cur ((‖q.2‖ ^ 2)⁻¹ * t) q.1⟩

theorem dvC_eq {c : Contour} (hc : c ∈ Md) {m : ℂ} (hm : m ≠ 0) : dvC (c, m) = clocked volume (dilate m c) := by
  rw [clocked_dilate hc hm]
  refine congrArg Contour.mk (funext fun t => ?_)
  show m * cur _ c = m * c.η _
  rw [cur, ite_eq_left hc.1.1]

theorem measurable_dvC : Measurable dvC := by
  have hu : Measurable fun q : ℝ × Contour => cur q.1 q.2 := meas_cur
  have hc : ∀ q : Contour × ℂ, Continuous (dvC q).η := fun q => by
    refine continuous_const.mul ?_
    by_cases h : q.1 ∈ Gd
    · simp only [cur, ite_eq_left h]
      exact h.1.1.comp (continuous_const.mul continuous_id)
    · simp only [cur, ite_eq_right h]
      exact continuous_const
  refine meas_contour _ (fun t => ?_) ?_
  · have h1 : Measurable fun q : Contour × ℂ => q.2 := measurable_snd
    exact h1.mul (hu.comp ((((h1.norm.pow_const 2).inv).mul_const t).prodMk measurable_fst))
  · have e : (fun q : Contour × ℂ => decide (Continuous (dvC q).η)) = fun _ => true := funext fun q => decide_eq_true (hc q)
    rw [e]; exact measurable_const

/-- The good pairs of curve and factor. -/
def EsC (k : ℝ) : Set (Contour × ℂ) := {q | rootWalks k (dvC q) = dp (S16RA.nz q.2) (rootWalks k q.1)}

theorem meas_EsC {k : ℝ} (hw : Measurable (rootWalks k)) : MeasurableSet (EsC k) := by
  have h1 : Measurable fun q : Contour × ℂ => rootWalks k (dvC q) := hw.comp measurable_dvC
  have h2 : Measurable fun q : Contour × ℂ => (q.2, rootWalks k q.1) := measurable_snd.prodMk (hw.comp measurable_fst)
  have h3 := measurable_dp.comp h2
  exact measurableSet_eq_fun h1 h3

theorem mem_EsC {k : ℝ} {c : Contour} (hc : c ∈ Md) {m : ℂ} (hm : m ≠ 0) :
    (c, m) ∈ EsC k ↔ rootWalks k (clocked volume (dilate m c)) = dp m (rootWalks k c) := by
  show rootWalks k (dvC (c, m)) = dp (S16RA.nz m) (rootWalks k c) ↔ _
  rw [dvC_eq hc hm, S16RA.nz_eq hm]

theorem fubiniC {μ : Measure Contour} [SFinite μ] {E : Set (Contour × ℂ)} (hE : MeasurableSet E)
    (h : ∀ m : ℂ, m ≠ 0 → ∀ᵐ c ∂μ, (c, m) ∈ E) : ∀ᵐ c ∂μ, ∀ᵐ m : ℂ, m ≠ 0 → (c, m) ∈ E := by
  have h0 : ∀ᵐ m : ℂ, m ≠ 0 := Measure.ae_ne volume 0
  have h1 : ∀ᵐ m : ℂ, ∀ᵐ c ∂μ, (c, m) ∈ E := h0.mono h
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure ℂ)) (ν := μ) (p := fun m c => (c, m) ∈ E) (hE.preimage measurable_swap)).1 h1
  exact h2.mono fun c hc => hc.mono fun m hm _ => hm

/-- **Almost every curve is good for almost every complex dilation.** -/
theorem ae_eqvC {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, EqvC (γ ^ 2) c := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hP : IsProbabilityMeasure (curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hw : Measurable (rootWalks (γ ^ 2)) := (rootWalks_spec hk).1
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md hk
  have h2 := fubiniC (meas_EsC hw) fun m hm => by
    filter_upwards [walks_dilate γ hγ m hm, hmd] with c h2 h3
    exact (mem_EsC h3 hm).2 h2
  filter_upwards [h2, hmd] with c h3 h4
  exact ⟨h4, h3.mono fun m hm hm0 => (mem_EsC h4 hm0).1 (hm hm0)⟩

/-- Two dilations, back in area time. -/
theorem clocked_dd {A B : Contour} (hA : A ∈ Md) (hB : B ∈ Md) {s m : ℂ} (hs : s ≠ 0) (hm : m ≠ 0) (h : A = clocked volume (dilate s B)) :
    clocked volume (dilate m A) = clocked volume (dilate (m * s) B) := by
  rw [clocked_dilate hA hm, clocked_dilate hB (mul_ne_zero hm hs), h, clocked_dilate hB hs]
  refine congrArg Contour.mk (funext fun t => ?_)
  show m * (s * B.η _) = m * s * B.η _
  rw [norm_mul, mul_assoc]
  congr 3
  rw [mul_pow, mul_inv]; ring

theorem qmp_mulC {s : ℂ} (hs : s ≠ 0) : Measure.QuasiMeasurePreserving (fun m : ℂ => m * s) volume volume := by
  have h0 : Measurable fun m : ℂ => m * s := measurable_id.mul_const s
  refine ⟨h0, Measure.AbsolutelyContinuous.mk fun N hN h1 => ?_⟩
  rw [Measure.map_apply h0 hN]
  have e : (fun m : ℂ => m * s) ⁻¹' N = (fun z : ℂ => s⁻¹ * z) '' N := by
    ext z
    constructor
    · intro hz; exact ⟨z * s, hz, by show s⁻¹ * (z * s) = z; field_simp⟩
    · rintro ⟨w, hw, rfl⟩
      show s⁻¹ * w * s ∈ N
      rwa [mul_right_comm, inv_mul_cancel₀ hs, one_mul]
  rw [e]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (((differentiable_id (𝕜 := ℂ)).const_mul s⁻¹).restrictScalars ℝ).differentiableOn h1

/-- **Any complex dilation between two good curves** carries the walks to the walks. -/
theorem walks_of_eqvC {k : ℝ} {A B : Contour} (hA : EqvC k A) (hB : EqvC k B) {s : ℂ} (hs0 : s ≠ 0)
    (h : A = clocked volume (dilate s B)) : rootWalks k A = dp s (rootWalks k B) := by
  obtain ⟨m, ⟨h3, h4⟩, hm0⟩ := ((hA.2.and ((qmp_mulC hs0).ae hB.2)).and (Measure.ae_ne volume (0 : ℂ))).exists
  have h5 := h3 hm0
  have h6 := h4 (mul_ne_zero hm0 hs0)
  rw [clocked_dd hA.1 hB.1 hs0 hm0 h, h6] at h5
  have e2 : ∀ X : Curve, X.map (dl (m * s)) = (X.map (dl s)).map (dl m) := fun X => (map_dl hm0 hs0 X).symm
  have h7 := Prod.ext_iff.1 h5
  simp only [dp, e2] at h7
  exact Prod.ext (map_dl_inj hm0 h7.1.symm) (map_dl_inj hm0 h7.2.symm)

/-! ## The curve at the points of the area, for any law of the field -/

/-- For a field of any law `μ` and the independent curve: a null event of the curve is not seen from almost every point of the area. -/
theorem ae_any {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {μ : Measure PlaneField} [SFinite μ] {N : Contour → Prop} (hN : ∀ᵐ c ∂curveLaw γ, N c) :
    ∀ᵐ p ∂μ.prod (curveLaw γ), ∀ᵐ z ∂planeArea γ p.1, N (S17BR.moved (z, p.2)) := by
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hN)
  have hN0 : ∀ᵐ c ∂curveLaw γ, c ∈ Zᶜ := measure_eq_zero_iff_ae_notMem.1 hZ0
  have hin : ∀ c ∈ Zᶜ, N c := fun c hc => by by_contra h; exact hc (hZ h)
  obtain ⟨κ, hκ, he⟩ := MoT.Pf.S17_N17_3b.sfinite (MoT.Pf.S17_N17_3c.inputs hγ).meas
  set κ' : Kernel (PlaneField × Contour) ℂ := κ.comap Prod.fst measurable_fst with hκ'
  have hD : MeasurableSet {w : (PlaneField × Contour) × ℂ | S17BR.moved (w.2, w.1.2) ∈ Z} :=
    hZm.preimage (S17BR.meas_moved.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hQ : MeasurableSet {p : PlaneField × Contour | κ' p {z | S17BR.moved (z, p.2) ∈ Z} ≠ 0} :=
    (measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hD) measurable_const).compl
  have h1 : ∀ h : PlaneField, ∀ᵐ c ∂curveLaw γ, ∀ᵐ z ∂κ h, S17BR.moved (z, c) ∈ Zᶜ := fun h => by
    have : SFinite (κ h) := inferInstance
    exact (Measure.ae_ae_comm (μ := curveLaw γ) (ν := κ h) (p := fun c z => S17BR.moved (z, c) ∈ Zᶜ)
      (hZm.compl.preimage (S17BR.meas_moved.comp measurable_swap))).2 (Eventually.of_forall fun z => S17BR.ae_moved hγ hN0 z)
  have h2 : (μ.prod (curveLaw γ)) {p : PlaneField × Contour | κ' p {z | S17BR.moved (z, p.2) ∈ Z} ≠ 0} = 0 := by
    refine (Measure.measure_prod_null hQ).2 (Eventually.of_forall fun h => ?_)
    refine measure_mono_null ?_ (ae_iff.1 (h1 h))
    intro c hc hc'
    refine hc (measure_mono_null (fun z hz => ?_) (ae_iff.1 hc'))
    exact fun h => h hz
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with p hp
  rw [show planeArea γ p.1 = κ p.1 from (he p.1).symm]
  exact (measure_eq_zero_iff_ae_notMem.1 (not_not.1 hp)).mono fun z hz => hin _ hz

end MoT.Full
