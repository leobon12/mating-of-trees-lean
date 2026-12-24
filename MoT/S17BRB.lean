import MoT.S17BRA
import MoT.Sec17N6
import MoT.SfcInverse
import MoT.Pf.S17_N17_3

/-!
# S17BR, second part: `n17_6` at random times

`mv γ a t p`: the pair `p` re-rooted at the time `t` and then normalised by the dilation `a`. The family of maps of `MoT.S17.n17_6_flow` is
measurable in time and pair for Lebesgue measure on the times. Here: the same for every law `ρ` of the time (`exists_flow`), by the
composition of the moves by `u` and `t - u` at a well chosen `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc
open IGBlueprint.Lib.N32_2Fin (meas_eval)
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd)

namespace MoT.S17BR

local notation "X" => PlaneField × Contour

/-- Re-rooting at `t`, then the dilation `a`. -/
def mv (γ a t : ℝ) (p : PlaneField × Contour) : PlaneField × Contour :=
  (chg γ ⊤ (fun z => (a : ℂ) * z) (rerootField γ p.1 p.2 t), dilate ((a : ℂ)⁻¹) (reroot p.2 t))

theorem conf_aff {a : ℂ} (ha : a ≠ 0) (b : ℂ) : Conf (fun z => a * z + b) ⊤ ⊤ where
  diff := ((differentiable_id.const_mul a).add_const b).differentiableOn
  inj := ((add_left_injective b).comp (mul_right_injective₀ ha)).injOn
  maps _ _ := trivial

theorem conf_mul {a : ℂ} (ha : a ≠ 0) : Conf (fun z => a * z) ⊤ ⊤ := conf_mul_plane ha

theorem conf_add (b : ℂ) : Conf (fun z => z + b) ⊤ ⊤ := by simpa using conf_aff one_ne_zero b

theorem mv_mv (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) (p : PlaneField × Contour) :
    mv γ b v (mv γ a u p) = mv γ (a * b) (u + v) p := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  refine Prod.ext ?_ (congrArg Contour.mk (funext fun s => ?_))
  · show chg γ ⊤ (fun z => (b : ℂ) * z) (chg γ ⊤ (fun z => z + (a : ℂ)⁻¹ * (p.2.η (u + v) - p.2.η u))
        (chg γ ⊤ (fun z => (a : ℂ) * z) (chg γ ⊤ (fun z => z + p.2.η u) p.1))) =
      chg γ ⊤ (fun z => ((a * b : ℝ) : ℂ) * z) (chg γ ⊤ (fun z => z + p.2.η (u + v)) p.1)
    rw [chg_comp γ (conf_add _) (conf_mul ha'), chg_comp γ ((conf_add _).comp (conf_mul ha')) (conf_add _),
      chg_comp γ (((conf_add _).comp (conf_mul ha')).comp (conf_add _)) (conf_mul hb'),
      chg_comp γ (conf_add _) (conf_mul (Complex.ofReal_ne_zero.2 (mul_pos ha hb).ne'))]
    congr 1
    funext z
    simp only [Function.comp_apply, Complex.ofReal_mul]
    field_simp
    ring
  · show (b : ℂ)⁻¹ * ((a : ℂ)⁻¹ * (p.2.η (u + (v + s)) - p.2.η u) - (a : ℂ)⁻¹ * (p.2.η (u + v) - p.2.η u)) =
      ((a * b : ℝ) : ℂ)⁻¹ * (p.2.η (u + v + s) - p.2.η (u + v))
    rw [Complex.ofReal_mul, mul_inv, add_assoc]
    ring

theorem similar_mv (γ : ℝ) {a : ℝ} (ha : 0 < a) (t : ℝ) (p : PlaneField × Contour) :
    similar γ (a : ℂ) (mv γ a t p) = (rerootField γ p.1 p.2 t, reroot p.2 t) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine Prod.ext ?_ (congrArg Contour.mk (funext fun s => ?_))
  · show chg γ ⊤ (fun z => (a : ℂ)⁻¹ * z) (chg γ ⊤ (fun z => (a : ℂ) * z) (rerootField γ p.1 p.2 t)) = _
    rw [chg_comp γ (conf_mul ha') (conf_mul (inv_ne_zero ha'))]
    have : (fun z => (a : ℂ) * z) ∘ (fun z => (a : ℂ)⁻¹ * z) = id := funext fun z => mul_inv_cancel_left₀ ha' z
    rw [this, chg_id]
  · exact mul_inv_cancel_left₀ ha' _

/-- **The moves at a time with an arbitrary law `ρ`.** -/
theorem exists_flow (γ : ℝ) (M : Measure (PlaneField × Contour)) [IsProbabilityMeasure M] (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (a : ℝ → PlaneField × Contour → ℝ) (ha : ∀ t p, 0 < a t p)
    (H : ∀ t, MeasurePreserving (fun p => mv γ (a t p) t p) M M)
    (HJ : AEMeasurable (fun w : ℝ × (PlaneField × Contour) => mv γ (a w.1 w.2) w.1 w.2) (volume.prod M)) :
    ∃ b : ℝ × (PlaneField × Contour) → ℝ, (∀ w, 0 < b w) ∧
      AEMeasurable (fun w : ℝ × (PlaneField × Contour) => mv γ (b w) w.1 w.2) (ρ.prod M) ∧
      (ρ.prod M).map (fun w => (w.1, mv γ (b w) w.1 w.2)) = ρ.prod M := by
  set T : ℝ × X → X := fun w => mv γ (a w.1 w.2) w.1 w.2 with hT
  -- the measurable version of the flow, at the times `t - u`
  have hsub : ∀ t : ℝ, Measure.QuasiMeasurePreserving (fun u : ℝ => t - u) volume volume := fun t =>
    (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving
  have hbad : ∀ᵐ u : ℝ, ∀ᵐ w ∂ρ.prod M, T (w.1 - u, w.2) = HJ.mk T (w.1 - u, w.2) := by
    obtain ⟨S, hS, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 HJ.ae_eq_mk)
    have h1 : ∀ᵐ s : ℝ, M (Prod.mk s ⁻¹' S) = 0 := (Measure.measure_prod_null hSm).1 hS0
    have hf : Measurable fun s : ℝ => M (Prod.mk s ⁻¹' S) := measurable_measure_prodMk_left hSm
    have h2 : ∀ᵐ u : ℝ, ∀ᵐ t ∂ρ, M (Prod.mk (t - u) ⁻¹' S) = 0 := by
      refine (Measure.ae_ae_comm (μ := volume) (ν := ρ) (p := fun u t => M (Prod.mk (t - u) ⁻¹' S) = 0)
        (measurableSet_eq_fun (hf.comp (measurable_snd.sub measurable_fst)) measurable_const)).2 ?_
      exact Eventually.of_forall fun t => (hsub t).ae h1
    filter_upwards [h2] with u hu
    have hm : Measurable fun w : ℝ × X => (w.1 - u, w.2) := (measurable_fst.sub_const u).prodMk measurable_snd
    have h3 : (ρ.prod M) ((fun w : ℝ × X => (w.1 - u, w.2)) ⁻¹' S) = 0 := (Measure.measure_prod_null (hm hSm)).2 hu
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with w hw
    by_contra hc
    exact hw (hS hc)
  obtain ⟨u, hu⟩ := hbad.exists
  have hmp : MeasurePreserving (fun w : ℝ × X => (w.1, T (u, w.2))) (ρ.prod M) (ρ.prod M) :=
    (MeasurePreserving.id ρ).prod (H u)
  have hcomp : ∀ w : ℝ × X, T (w.1 - u, T (u, w.2)) = mv γ (a u w.2 * a (w.1 - u) (T (u, w.2))) w.1 w.2 := fun w => by
    show mv γ _ (w.1 - u) (mv γ _ u w.2) = _
    rw [mv_mv γ (ha _ _) (ha _ _), add_sub_cancel]
  have hae : ∀ᵐ w ∂ρ.prod M, T (w.1 - u, T (u, w.2)) = HJ.mk T (w.1 - u, T (u, w.2)) := hmp.quasiMeasurePreserving.ae hu
  have hm1 : Measurable fun w : ℝ × X => HJ.mk T (w.1 - u, T (u, w.2)) :=
    HJ.measurable_mk.comp ((measurable_fst.sub_const u).prodMk (measurable_snd.comp hmp.measurable))
  refine ⟨fun w => a u w.2 * a (w.1 - u) (T (u, w.2)), fun w => mul_pos (ha _ _) (ha _ _), ?_, ?_⟩
  · refine ⟨_, hm1, ?_⟩
    filter_upwards [hae] with w hw
    rw [← hw, hcomp]
  · have h1 : ∀ᵐ t ∂ρ, M.map (fun p => HJ.mk T (t - u, T (u, p))) = M := by
      filter_upwards [Measure.ae_ae_of_ae_prod hae] with t ht
      rw [← Measure.map_congr (f := fun p => T (t - u, T (u, p))) ht]
      exact ((H (t - u)).comp (H u)).map_eq
    have h2 := (MeasurePreserving.id ρ).skew_product (μc := M) (μd := M) (g := fun t p => HJ.mk T (t - u, T (u, p))) hm1 h1
    refine Eq.trans (Measure.map_congr ?_) h2.map_eq
    filter_upwards [hae] with w hw
    show (w.1, _) = (w.1, HJ.mk T (w.1 - u, T (u, w.2)))
    rw [← hw, hcomp]

/-! ## The coupling -/

/-- The law of field and curve. -/
def pairLaw (γ : ℝ) : Measure (PlaneField × Contour) := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ)

theorem cone_prob {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
  have hI := MoT.Pf.S17_N17_3c.inputs hγ
  obtain ⟨F, hF, he⟩ := MoT.Pf.S17_N17_3.aemeas_coneF γ
  have : IsProbabilityMeasure (fieldSample ⊤ latC) := by infer_instance
  rw [MoT.Pf.S17_N17_3b.coneField_eq]
  rw [Measure.map_congr he]
  infer_instance

theorem pair_prob {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (pairLaw γ) := by
  have := cone_prob hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  unfold pairLaw; infer_instance

variable {Ω : Type} [MeasurableSpace Ω]

theorem pair_law {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    HasLawOn P (fun x => (h x, ξ x)) (pairLaw γ) := by
  have := hC.prob
  refine ⟨hC.field.1.prodMk hC.curve.1, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  rfl

theorem coupled_of_law {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → PlaneField} {ξ : Ω → Contour}
    (H : HasLawOn P (fun x => (h x, ξ x)) (pairLaw γ)) : Coupled γ P h ξ := by
  have := cone_prob hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have h1 : AEMeasurable h P := measurable_fst.comp_aemeasurable H.1
  have h2 : AEMeasurable ξ P := measurable_snd.comp_aemeasurable H.1
  have e1 : P.map h = coneField γ (4 - γ ^ 2) := by
    have := AEMeasurable.map_map_of_aemeasurable (g := Prod.fst) measurable_fst.aemeasurable H.1
    rw [H.2] at this
    exact this.symm.trans measurePreserving_fst.map_eq
  have e2 : P.map ξ = curveLaw γ := by
    have := AEMeasurable.map_map_of_aemeasurable (g := Prod.snd) measurable_snd.aemeasurable H.1
    rw [H.2] at this
    exact this.symm.trans measurePreserving_snd.map_eq
  exact ⟨inferInstance, ⟨h1, e1⟩, ⟨h2, e2⟩, (indepFun_iff_map_prod_eq_prod_map_map h1 h2).2 (by rw [e1, e2]; exact H.2)⟩

/-- The coupling on the product itself. -/
theorem coupled_pair {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    Coupled γ (pairLaw γ) (fun p : PlaneField × Contour => p.1) fun p => p.2 := by
  have := pair_prob hγ
  exact coupled_of_law hγ ⟨aemeasurable_id, Measure.map_id⟩

/-- The curve in the quantum clock is a change of clock of `ξ`, which is read back from it. -/
theorem coupled_timed {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, (ξ x).atArea ∧ ∃ σ : ℝ ≃o ℝ, σ 0 = 0 ∧ quantumCurve γ (h x) (ξ x) = retime (ξ x) σ := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.ae_coupled hγ hC] with x h1 h2
  obtain ⟨-, -, -, -, -, τ, -, h0, e⟩ := h1
  refine ⟨h2.2.1, τ.symm, symm_zero h0, ?_⟩
  conv_rhs => rw [e]
  exact (retime_symm _ τ).symm

/-- **17.N17.6, measurability**, first part. -/
theorem meas_curve {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    AEMeasurable (fun p : PlaneField × Contour => quantumCurve γ p.1 p.2) (pairLaw γ) :=
  measurable_snd.comp_aemeasurable (MoT.S17.n17_6_pair γ hγ _ _ _ (coupled_pair hγ) 0).1

end MoT.S17BR
