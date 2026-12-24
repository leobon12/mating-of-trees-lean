import MoT.Pf.S17_N17_3
import MoT.Pf.S17_N17_3b
import MoT.Pf.S18_WalkMeas

/-!
# Walks at quantum times, and typical points

For almost every sample the walk at a quantum time `s` whose point is visited once is `walkFrom` at `η s`
(`walk_quantum`), almost every quantum time is such a time (`ae_once_time`), and a Borel property of the curve and a point
which holds almost surely at each fixed point holds at `η s` for almost every quantum time `s` (`ae_typical`). The last
one uses that the field and the curve are independent and that the area of a fixed Lebesgue-null set vanishes.

Reduced to the open statements used by the quantum clock (17.N17.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_WalkTime

open MoT MoT.Sfc MoT.Pf.S18_WalkMeas
open MoT.Pf.S17_N17_3b

/-- The walk at a quantum time whose point is visited once. -/
theorem walk_quantum {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ s : ℝ, η.η ⁻¹' {η.η s} = {s} → ∀ i : Side, walk (γ ^ 2) η s i = walkFrom (γ ^ 2) i (ξ x, η.η s) := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.ae_coupled hγ hC] with x hx hg
  obtain ⟨-, hat, -⟩ := hg
  intro η s hs i
  obtain ⟨-, -, -, -, -, τ, -, -, hξ⟩ := hx
  change ξ x = retime η τ at hξ
  have hξu : ∀ u, (ξ x).η u = η.η (τ u) := fun u => by rw [hξ]; rfl
  have hη : η = retime (ξ x) τ.symm := by
    rw [hξ]
    show (⟨η.η⟩ : Contour) = ⟨(η.η ∘ τ) ∘ τ.symm⟩
    congr 1
    funext u
    simp
  have hfib : (ξ x).η ⁻¹' {η.η s} = {τ.symm s} := by
    refine eq_singleton_iff_unique_mem.2 ⟨?_, fun u hu => ?_⟩
    · show (ξ x).η (τ.symm s) = η.η s
      rw [hξu, τ.apply_symm_apply]
    · have h1 : τ u ∈ η.η ⁻¹' {η.η s} := by
        show η.η (τ u) = η.η s
        rw [← hξu]
        exact hu
      rw [hs, mem_singleton_iff] at h1
      rw [← h1, τ.symm_apply_apply]
  have hrr : S18_N8.rr (ξ x, η.η s) = reroot (ξ x) (τ.symm s) := by
    have hG : ξ x ∈ IGBlueprint.Lib.N32_3Fin.Gd := ⟨hat.1, hat.2.1⟩
    rw [S18_N8.rr_eq hG, Contour.through, hfib, csInf_singleton]
  obtain ⟨τ', hτ0, hτ⟩ := reroot_retime (ξ x) τ.symm s
  rw [← hη] at hτ
  have hcl : clocked volume (reroot η s) = reroot (ξ x) (τ.symm s) := by
    rw [hτ]
    exact clocked_unique ((measureTime_volume _).2 (areaTime_reroot hat.2.2 _)) τ' hτ0 rfl
  unfold walk walkFrom
  dsimp only
  rw [hcl, hrr]

/-- Almost every quantum time is the only visit of its point. -/
theorem ae_once_time {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ᵐ s : ℝ, η.η ⁻¹' {η.η s} = {s} := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC] with x hx ha
  intro η
  have hcont : Continuous η.η := hx.2.1.1
  have hmap : planeArea γ (h x) = volume.map η.η := ha.1
  have h1 : ∀ᵐ z ∂planeArea γ (h x), ¬(η.η ⁻¹' {z}).Nontrivial := measure_eq_zero_iff_ae_notMem.1 ha.2.2.1
  rw [hmap] at h1
  filter_upwards [ae_of_ae_map hcont.measurable.aemeasurable h1] with s hs
  refine eq_singleton_iff_unique_mem.2 ⟨rfl, fun u hu => ?_⟩
  by_contra hne
  exact hs ⟨u, hu, s, rfl, hne⟩

/-- The area of a fixed Lebesgue-null set vanishes. -/
theorem coneF_area {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Z : Set ℂ} (hZ : MeasurableSet Z) (hv : volume Z = 0) :
    ∀ᵐ h ∂coneField γ (4 - γ ^ 2), planeArea γ h Z = 0 := by
  have hI := MoT.Pf.S17_N17_3c.inputs hγ
  have : IsProbabilityMeasure (fieldSample ⊤ latC) := by infer_instance
  obtain ⟨F, hF, heq⟩ := MoT.Pf.S17_N17_3.aemeas_coneF γ
  obtain ⟨κ, hκ, hκe⟩ := sfinite hI.meas
  rw [coneField_eq, Measure.map_congr heq]
  have hS : MeasurableSet {h : PlaneField | planeArea γ h Z = 0} := by
    have e : {h : PlaneField | planeArea γ h Z = 0} = {h | κ h Z = 0} := by
      ext h
      rw [mem_ofPred_eq, mem_ofPred_eq, hκe]
      rfl
    rw [e]
    exact measurableSet_eq_fun (κ.measurable_coe hZ) measurable_const
  refine (ae_map_iff hF.aemeasurable hS).2 ?_
  have hD : MeasurableSet (points deletedPlane) := deletedPlane.isOpen.measurableSet
  have h0 : ∀ᵐ Y ∂gaussField ⊤ latC, A0 γ Y Z = 0 := by
    have hv' : volume (Z ∩ points deletedPlane) = 0 := measure_mono_null inter_subset_left hv
    filter_upwards [hI.null _ (hZ.inter hD) inter_subset_right hv'] with Y hY
    have h1 : A0 γ Y (points deletedPlane)ᶜ = 0 := by
      unfold A0; exact qArea_compl γ _
    rw [← measure_inter_conull h1]
    exact hY
  have h0' : ∀ᵐ p ∂fieldSample ⊤ latC, A0 γ p.2 Z = 0 := by
    unfold fieldSample
    exact Measure.quasiMeasurePreserving_snd.ae h0
  filter_upwards [heq, ae_sample hI, h0'] with p he hp hz
  rw [← he]
  obtain ⟨e1, -⟩ := plane_eq γ (cont_R γ hp.start) hp.loc p.2 hp.rule
  show planeArea γ (radField γ (R γ p.1) p.2) Z = 0
  rw [e1]
  exact withDensity_absolutelyContinuous _ _ hz

/-- A Borel property of the curve and a point which holds almost surely at each fixed point holds at `η s` for
almost every quantum time `s`. -/
theorem ae_typical {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (B : Set (Contour × ℂ)) (hB : MeasurableSet B)
    (h0 : ∀ w : ℂ, ∀ᵐ c ∂curveLaw γ, (c, w) ∉ B) :
    ∀ᵐ x ∂P, ∀ᵐ s : ℝ, (ξ x, (quantumCurve γ (h x) (ξ x)).η s) ∉ B := by
  have := hC.prob
  have hcurve : IsProbabilityMeasure (curveLaw γ) := curve_prob hγ
  have hfield : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have hvol : ∀ᵐ c ∂curveLaw γ, volume (Prod.mk c ⁻¹' B) = 0 := by
    have h1 : MeasurableSet {q : ℂ × Contour | (q.2, q.1) ∉ B} := (measurable_swap hB).compl
    have h2 := (Measure.ae_ae_comm (μ := volume) (ν := curveLaw γ) (p := fun w c => (c, w) ∉ B) h1).1
      (Eventually.of_forall h0)
    exact h2.mono fun c hc => measure_eq_zero_iff_ae_notMem.2 hc
  have hprod : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), planeArea γ p.1 (Prod.mk p.2 ⁻¹' B) = 0 := by
    obtain ⟨κ, hκ, hκe⟩ := sfinite (MoT.Pf.S17_N17_3c.inputs hγ).meas
    have hS : MeasurableSet {p : PlaneField × Contour | planeArea γ p.1 (Prod.mk p.2 ⁻¹' B) = 0} := by
      have hs : MeasurableSet {x : (PlaneField × Contour) × ℂ | (x.1.2, x.2) ∈ B} :=
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hB
      have hm := Kernel.measurable_kernel_prodMk_left (κ := κ.comap (Prod.fst : PlaneField × Contour → PlaneField)
        measurable_fst) hs
      have e : {p : PlaneField × Contour | planeArea γ p.1 (Prod.mk p.2 ⁻¹' B) = 0} =
          {p | κ p.1 (Prod.mk p.2 ⁻¹' B) = 0} := by
        ext p
        rw [mem_ofPred_eq, mem_ofPred_eq, hκe]
        rfl
      rw [e]
      exact measurableSet_eq_fun hm measurable_const
    have h1 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ h ∂coneField γ (4 - γ ^ 2), planeArea γ h (Prod.mk c ⁻¹' B) = 0 := by
      filter_upwards [hvol] with c hc
      exact coneF_area hγ (measurable_prodMk_left hB) hc
    have h2 := (Measure.ae_ae_comm (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ)
      (p := fun h c => planeArea γ h (Prod.mk c ⁻¹' B) = 0) hS).2 h1
    exact (Measure.ae_prod_iff_ae_ae hS).2 h2
  have hX : ∀ᵐ x ∂P, planeArea γ (h x) (Prod.mk (ξ x) ⁻¹' B) = 0 := by
    have hXm : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
    have hlaw : P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
    rw [← hlaw] at hprod
    exact ae_of_ae_map hXm hprod
  filter_upwards [hX, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC]
    with x hx hq ha
  have hcont : Continuous (quantumCurve γ (h x) (ξ x)).η := hq.2.1.1
  have hmap : planeArea γ (h x) = volume.map (quantumCurve γ (h x) (ξ x)).η := ha.1
  have h1 := measure_eq_zero_iff_ae_notMem.1 hx
  rw [hmap] at h1
  exact ae_of_ae_map hcont.measurable.aemeasurable h1

end MoT.Pf.S18_WalkTime
