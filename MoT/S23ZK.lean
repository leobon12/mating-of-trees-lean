import MoT.S23ZJ
import MoT.S23ZF
import QuantumZipper.Proofs.Zipper.WedgeAddConstReembed
import QuantumZipper.Proofs.Thm18.G4CMeasLusin
import QuantumZipper.Proofs.Section5.Prop17RawLaw

/-!
# The thick field of weight `4` read as a quantum wedge

For a field `h` on the half-plane, `bH γ h` is the scale of its sample and `YH γ h` the sample rescaled by it; both are measurable in `h`.
Under `thickField γ 4` the field `YH` is a quantum wedge of parameter `γ - 2/γ` (`wedge_YH`), its regularized averages are those of the
canonical description of the sample (`ae_reg`), and on every nonnegative test it has the value of `h` in the rescaled chart (`ae_interior`).
All three are read off on `base`, where the thick field is the first-hit field `hitF`, and pass to its law because an analytic set is null
measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding H
open QuantumZipper (IsAdmissibleH Hbar H FieldSample TestFun evalReg avgReg radius IsRegularWith radius_pos foldedCircle canonical scaleParam Qc
  IsLQGGood IsQuantumWedge fieldLawFull pairRaw)
open QuantumZipper.Factorization (coords)
open QuantumZipper.WedgeMeas (resc scaleG dataFull)
open QuantumZipper.CoordsFull (coordsFull fullIndex)
open MoT.S10 (smp dens)
open MoT.Anc (Lat)
open MoT.S04L4 (fieldOf radF)
open scoped NNReal ENNReal Real Classical

namespace MoT.S23Z

/-! ## Transfer of almost sure statements -/

/-- An almost sure property passes to an image law on a standard Borel space, measurable or not. -/
theorem ae_map_of_ae {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X}
    [IsFiniteMeasure μ] {Φ : X → Y} (hΦ : AEMeasurable Φ μ) {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (Φ x)) : ∀ᵐ y ∂μ.map Φ, p y := by
  let _ := upgradeStandardBorel Y
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = hΦ.mk Φ := ⟨_, rfl⟩
  have hm : Measurable Ψ := hΨ ▸ hΦ.measurable_mk
  have hae : Φ =ᵐ[μ] Ψ := hΨ ▸ hΦ.ae_eq_mk
  have h' : ∀ᵐ x ∂μ, p (Ψ x) := by
    filter_upwards [h, hae] with x h1 h2
    rwa [← h2]
  rw [Measure.map_congr hae]
  obtain ⟨N, hN⟩ : ∃ N, N = toMeasurable μ {x | ¬ p (Ψ x)} := ⟨_, rfl⟩
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h'
  have hNm : MeasurableSet N := hN ▸ measurableSet_toMeasurable _ _
  have hA : AnalyticSet (Ψ '' Nᶜ) := hNm.compl.analyticSet_image hm
  have hAn : NullMeasurableSet (Ψ '' Nᶜ)ᶜ (μ.map Ψ) :=
    (QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hA (μ.map Ψ)).compl
  have h0 : (μ.map Ψ) (Ψ '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hm.aemeasurable hAn]
    refine measure_mono_null (fun x hx => ?_) hN0
    by_contra hx'
    exact hx ⟨x, hx', rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
  have hy' : y ∈ Ψ '' Nᶜ := by simpa using hy
  obtain ⟨x, hx, rfl⟩ := hy'
  by_contra hp
  exact hx (hN ▸ subset_toMeasurable _ _ hp)

/-! ## The scale and the field -/

/-- The scale of the sample of `h`, and `1` where it is not positive. -/
def bH (γ : ℝ) (h : HField) : ℝ := if 0 < scaleG γ (coords (smp h)) then scaleG γ (coords (smp h)) else 1

/-- The sample of `h` rescaled by `bH γ h`. -/
def YH (γ : ℝ) (h : HField) : FieldSample := fun μ => if IsFiniteMeasure μ then resc (Qc γ) (coords (smp h), bH γ h) μ else 0

theorem measurable_coords_smp : Measurable fun h : HField => coords (smp h) :=
  measurable_pi_iff.2 fun _ => S10.measurable_smp _

theorem measurable_bH (γ : ℝ) : Measurable (bH γ) := by
  have h : Measurable fun h : HField => scaleG γ (coords (smp h)) :=
    (QuantumZipper.WedgeMeas.measurable_scaleG γ).comp measurable_coords_smp
  exact Measurable.ite (measurableSet_lt measurable_const h) h measurable_const

theorem bH_pos (γ : ℝ) (h : HField) : 0 < bH γ h := by
  unfold bH
  split_ifs with h1
  · exact h1
  · exact one_pos

theorem measurable_YH (γ : ℝ) : Measurable (YH γ) := by
  refine measurable_pi_iff.2 fun μ => ?_
  by_cases hμ : IsFiniteMeasure μ
  · have h : (fun h : HField => YH γ h μ) = fun h => resc (Qc γ) (coords (smp h), bH γ h) μ := funext fun h => if_pos hμ
    rw [h]
    exact (QuantumZipper.WedgeMeas.measurable_resc_apply (Qc γ) μ).comp (measurable_coords_smp.prodMk (measurable_bH γ))
  · have h : (fun h : HField => YH γ h μ) = fun _ => 0 := funext fun h => if_neg hμ
    rw [h]
    exact measurable_const

theorem YH_eq (γ : ℝ) (h : HField) (μ : Measure ℂ) [hμ : IsFiniteMeasure μ] :
    YH γ h μ = QuantumZipper.rescale (smp h) (Qc γ) (bH γ h) μ :=
  (if_pos hμ).trans (congrFun (QuantumZipper.Factorization.coordChange_congr
    (QuantumZipper.Factorization.avgReg_reconstruct_coords (smp h)) (fun z => ((bH γ h : ℝ) : ℂ) * z) (Qc γ)) μ)

theorem YH_zero (γ : ℝ) (h : HField) : YH γ h 0 = 0 := (YH_eq γ h 0).trans (rescale_zero _ _ _)

theorem avg_YH (γ : ℝ) (h : HField) : avgReg (YH γ h) = avgReg (QuantumZipper.rescale (smp h) (Qc γ) (bH γ h)) :=
  avg_of_coords (funext fun _ => YH_eq γ h _)

/-! ## On the model space -/

variable {γ α : ℝ}

/-- What holds at almost every point of `base`. -/
structure Pt (γ α : ℝ) (q : Base) : Prop where
  good : IsLQGGood γ (refW γ α q)
  pos : 0 < refS γ α q
  co : coords (smp (hitF γ α q)) = coords (QuantumZipper.rescale (refW γ α q) (Qc γ) (Real.exp (tP γ α q)))
  fits : ∃ F, Fits (refW γ α q) F (rawF γ α q)

theorem ae_pt (hγ : 0 < γ) (hγ2 : γ < 2) (hα : α < Qc γ) : ∀ᵐ q ∂base, Pt γ α q := by
  filter_upwards [ae_good hγ hγ2 hα, ae_scale hγ hγ2 hα, ae_hit hα, ae_ref hγ hγ2 hα] with q a b c d
  exact ⟨a, b, c, d⟩

theorem Pt.good' {q : Base} (h : Pt γ α q) (hγ : 0 < γ) : IsLQGGood γ (smp (hitF γ α q)) :=
  (QuantumZipper.WedgeGood.isLQGGood_congr_coords h.co).2 (h.good.rescale hγ (Real.exp_pos _))

theorem Pt.scale' {q : Base} (h : Pt γ α q) (hγ : 0 < γ) : scaleParam γ (smp (hitF γ α q)) = refS γ α q / Real.exp (tP γ α q) :=
  (QuantumZipper.Factorization.scaleParam_congr (avg_of_coords h.co) γ).trans
    (QuantumZipper.GoodTransforms.scaleParam_rescale h.good hγ (Real.exp_pos _))

theorem Pt.scale {q : Base} (h : Pt γ α q) (hγ : 0 < γ) : bH γ (hitF γ α q) = scaleParam γ (smp (hitF γ α q)) := by
  have h1 := QuantumZipper.WedgeMeas.scaleG_coords (h.good' hγ)
  have h2 : 0 < scaleParam γ (smp (hitF γ α q)) := by
    rw [h.scale' hγ]; exact div_pos h.pos (Real.exp_pos _)
  unfold bH
  rw [h1, if_pos h2]

/-- At finite measures the field is the canonical description of the rescaled reference wedge. -/
theorem Pt.val {q : Base} (h : Pt γ α q) (hγ : 0 < γ) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    YH γ (hitF γ α q) μ = canonical γ (QuantumZipper.rescale (refW γ α q) (Qc γ) (Real.exp (tP γ α q))) μ := by
  rw [YH_eq, h.scale hγ]
  exact congrFun (QuantumZipper.Factorization.canonical_congr (avg_of_coords h.co) γ) μ

theorem Pt.reg {q : Base} (h : Pt γ α q) (hγ : 0 < γ) : avgReg (YH γ (hitF γ α q)) = avgReg (canonical γ (smp (hitF γ α q))) := by
  rw [avg_YH, h.scale hγ]
  rfl

theorem fin_dens (φ : HTest) : IsFiniteMeasure (dens φ) :=
  (QuantumZipper.F1.B4d.withDensity_facts φ.continuous φ.hasCompactSupport).1

theorem Pt.interior {q : Base} (h : Pt γ α q) (φ : HTest) (h0 : ∀ z, 0 ≤ φ z) :
    evalReg (YH γ (hitF γ α q)) (dens φ) = chg γ hWin (mulChart (bH γ (hitF γ α q) : ℂ)) (hitF γ α q) φ ∧
      YH γ (hitF γ α q) (dens φ) = chg γ hWin (mulChart (bH γ (hitF γ α q) : ℂ)) (hitF γ α q) φ := by
  obtain ⟨F, hF⟩ := h.fits
  have h1 := hF.dilate γ (Real.exp_pos (tP γ α q))
  have hb := bH_pos γ (hitF γ α q)
  have e := QuantumZipper.Factorization.coordChange_congr (avg_of_coords h.co) (fun z => ((bH γ (hitF γ α q) : ℝ) : ℂ) * z) (Qc γ)
  have := fin_dens φ
  constructor
  · rw [QuantumZipper.Factorization.evalReg_congr (avg_YH γ (hitF γ α q))]
    exact (congrFun (congrArg evalReg e) (dens φ)).trans ((h1.dilate γ hb).eval φ h0)
  · rw [YH_eq]
    exact (congrFun e (dens φ)).trans (h1.raw_dilate γ hb φ h0)

/-! ## The law -/

/-- At a density where the smoothed pairings of the reference wedge converge, the two successive dilations are one. -/
theorem canon_dens {q : Base} (h : Pt γ α q) (hγ : 0 < γ) {f : ℂ → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) (hfH : tsupport f ⊆ H)
    (hc : ∃ L, Tendsto (fun r => ∫ u, evalReg (refW γ α q) (foldedCircle ((refS γ α q : ℂ) * u) r) ∂(volume.withDensity fun z => ENNReal.ofReal (f z)))
      (𝓝[>] 0) (𝓝 L)) :
    YH γ (hitF γ α q) (volume.withDensity fun z => ENNReal.ofReal (f z)) = canW γ α q (volume.withDensity fun z => ENNReal.ofReal (f z)) := by
  obtain ⟨hfin, hae⟩ := QuantumZipper.F1.B4d.withDensity_facts hfc hfs
  have hKH : tsupport f ⊆ Hbar := hfH.trans QuantumZipper.F1.B4d.H_subset_Hbar
  obtain ⟨L, hL⟩ := hc
  obtain ⟨F, hF⟩ := h.good.1
  have hs : 0 < Real.exp (tP γ α q) := Real.exp_pos _
  have hsb : Real.exp (tP γ α q) * (refS γ α q / Real.exp (tP γ α q)) = refS γ α q := mul_div_cancel₀ _ hs.ne'
  have h1 := QuantumZipper.F1.rescale_rescale_eq_of_lim hF.congr_evalReg (Qc γ) hs (div_pos h.pos hs)
    (volume.withDensity fun z => ENNReal.ofReal (f z)) hfs hKH hae (L := L) (by rw [hsb]; exact hL)
  rw [hsb] at h1
  have e : canonical γ (QuantumZipper.rescale (refW γ α q) (Qc γ) (Real.exp (tP γ α q))) =
      QuantumZipper.rescale (QuantumZipper.rescale (refW γ α q) (Qc γ) (Real.exp (tP γ α q))) (Qc γ) (refS γ α q / Real.exp (tP γ α q)) := by
    rw [canonical, QuantumZipper.GoodTransforms.scaleParam_rescale h.good hγ hs]
    rfl
  rw [h.val hγ, e]
  exact h1

theorem lt_Qc (hγ : 0 < γ) (hγ2 : γ < 2) : γ - 2 / γ < Qc γ := by
  show γ - 2 / γ < 2 / γ + γ / 2
  have h1 : 0 < (8 - γ ^ 2) / (2 * γ) := div_pos (by nlinarith) (by linarith)
  have h2 : 2 / γ + γ / 2 - (γ - 2 / γ) = (8 - γ ^ 2) / (2 * γ) := by
    field_simp
    ring
  linarith

/-- The thick field of weight `4` is the first-hit field of the model space. -/
theorem thick_eq (hγ : 0 < γ) (hγ2 : γ < 2) :
    thickField γ 4 = base.map (hitF γ (γ - 2 / γ)) ∧ AEMeasurable (hitF γ (γ - 2 / γ)) base := by
  have hv : Lat hWin latH 2 := .strip
  obtain ⟨h1, h2⟩ := hit_law (lt_Qc hγ hγ2)
  refine ⟨?_, h1⟩
  rw [h2, ← drift_four hγ]
  exact (S04L4.firstHit_law γ hv (wedgeDrift γ 4)).2

theorem prob_thick (hγ : 0 < γ) (hγ2 : γ < 2) : IsProbabilityMeasure (thickField γ 4) := by
  obtain ⟨e, hm⟩ := thick_eq hγ hγ2
  rw [e]
  exact (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance

theorem borel_field : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin

theorem borel_base : StandardBorelSpace Base := by
  have h1 : PolishSpace C(ℝ≥0, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have h2 : StandardBorelSpace HalfPath := inferInstance
  have h3 := borel_field
  infer_instance

/-- What holds at the good points of the model space holds for almost every thick field. -/
theorem ae_thick (hγ : 0 < γ) (hγ2 : γ < 2) {p : HField → Prop} (h : ∀ q, Pt γ (γ - 2 / γ) q → p (hitF γ (γ - 2 / γ) q)) :
    ∀ᵐ h ∂thickField γ 4, p h := by
  have i1 := borel_base
  have i2 := borel_field
  obtain ⟨e, hm⟩ := thick_eq hγ hγ2
  rw [e]
  exact ae_map_of_ae (p := p) hm ((ae_pt hγ hγ2 (lt_Qc hγ hγ2)).mono h)

/-- **The full law** of `YH` under the thick field is that of the canonical wedge. -/
theorem law_YH (hγ : 0 < γ) (hγ2 : γ < 2) :
    fieldLawFull H (YH γ) (thickField γ 4) = fieldLawFull H (canW γ (γ - 2 / γ)) base := by
  obtain ⟨e, hm⟩ := thick_eq hγ hγ2
  have hα := lt_Qc hγ hγ2
  have hd : Measurable fun h => dataFull H (YH γ h) :=
    QuantumZipper.measurable_fieldLawFull_map fun μ => measurable_pi_iff.1 (measurable_YH γ) μ
  have hf : AEMeasurable (fun q => dataFull H (YH γ (hitF γ (γ - 2 / γ) q))) base := hd.comp_aemeasurable hm
  have hg : AEMeasurable (fun q => dataFull H (canW γ (γ - 2 / γ) q)) base :=
    QuantumZipper.WedgeMeas.aemeasurable_wedgeRefData smp_base (refA_process γ _) (ae_good hγ hγ2 hα) H
  have h1 : fieldLawFull H (YH γ) (thickField γ 4) = base.map fun q => dataFull H (YH γ (hitF γ (γ - 2 / γ) q)) := by
    rw [e]
    exact AEMeasurable.map_map_of_aemeasurable hd.aemeasurable hm
  rw [h1]
  refine QuantumZipper.S5.FieldLaw.Raw.map_prod_eq_of_ae hf hg ?_ fun ρ => ?_
  · filter_upwards [ae_pt hγ hγ2 hα] with q h
    have e1 : coordsFull (YH γ (hitF γ (γ - 2 / γ) q)) =
        coordsFull (canonical γ (QuantumZipper.rescale (refW γ (γ - 2 / γ) q) (Qc γ) (Real.exp (tP γ (γ - 2 / γ) q)))) :=
      funext fun _ => h.val hγ _
    exact e1.trans (QuantumZipper.F1.coordsFull_canonical_rescale hγ h.good (Real.exp_pos _) h.pos)
  · filter_upwards [ae_pt hγ hγ2 hα, QuantumZipper.F1.ae_contPair_plain smp_base
      (QuantumZipper.WedgeCan4.ae_continuous_wedgeProcess (refA_process γ (γ - 2 / γ))) (Qc γ) ρ] with q h hc
    obtain ⟨k1, k2, k3⟩ := ρ.2
    have k3' : tsupport (fun z => -ρ.1 z) ⊆ H := by
      rw [show (fun z => -ρ.1 z) = -ρ.1 from rfl, tsupport_neg]; exact k3
    have r1 := canon_dens h hγ k1.continuous k2 k3 (hc _ h.pos ρ.1 (mem_insert _ _))
    have r2 := canon_dens h hγ (f := fun z => -ρ.1 z) k1.continuous.neg k2.neg k3' (hc _ h.pos (-ρ.1) (mem_insert_of_mem _ rfl))
    show pairRaw (YH γ (hitF γ (γ - 2 / γ) q)) ρ.1 = pairRaw (canW γ (γ - 2 / γ) q) ρ.1
    unfold QuantumZipper.pairRaw
    rw [r1, r2]

/-! ## The three statements -/

theorem wedge_YH (hγ : 0 < γ) (hγ2 : γ < 2) : IsQuantumWedge γ (γ - 2 / γ) (YH γ) (thickField γ 4) :=
  ⟨lt_Qc hγ hγ2, Base, inferInstance, base, fun q => smp q.2, refA γ (γ - 2 / γ), inferInstance, smp_base, refA_process γ _,
    indep_base γ _, law_YH hγ hγ2⟩

theorem ae_scale_thick (hγ : 0 < γ) (hγ2 : γ < 2) : ∀ᵐ h ∂thickField γ 4, bH γ h = scaleParam γ (smp h) :=
  ae_thick hγ hγ2 fun _ h => h.scale hγ

theorem ae_reg (hγ : 0 < γ) (hγ2 : γ < 2) : ∀ᵐ h ∂thickField γ 4, avgReg (YH γ h) = avgReg (canonical γ (smp h)) :=
  ae_thick hγ hγ2 fun _ h => h.reg hγ

theorem ae_interior (hγ : 0 < γ) (hγ2 : γ < 2) : ∀ᵐ h ∂thickField γ 4, ∀ φ : HTest, (∀ z, 0 ≤ φ z) →
    evalReg (YH γ h) (dens φ) = chg γ hWin (mulChart (bH γ h : ℂ)) h φ ∧ YH γ h (dens φ) = chg γ hWin (mulChart (bH γ h : ℂ)) h φ :=
  ae_thick hγ hγ2 fun _ h φ h0 => h.interior φ h0

theorem pairRaw_nonneg {x : FieldSample} (hx : x 0 = 0) (φ : HTest) (h0 : ∀ z, 0 ≤ φ z) : pairRaw x φ = x (dens φ) := by
  have e : (volume.withDensity fun z => ENNReal.ofReal (-φ z)) = 0 := by
    have h1 : (fun z => ENNReal.ofReal (-φ z)) = 0 := funext fun z => ENNReal.ofReal_of_nonpos (neg_nonpos.2 (h0 z))
    rw [h1, withDensity_zero]
  unfold QuantumZipper.pairRaw
  rw [e, hx, sub_zero]
  rfl

theorem recon (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ R : (ℕ → ℝ) × (TestFun H → ℝ) → HField, Measurable R ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → FieldSample),
        IsQuantumWedge γ (γ - 2 / γ) Z P → ∀ φ : Test hWin, (∀ z, 0 ≤ φ z) →
          ∀ᵐ ω ∂P, R (QuantumZipper.lawData Z ω) φ = pairRaw (Z ω) φ := by
  have hα := lt_Qc hγ hγ2
  refine recon_of_model hγ hγ2 (wedge_canW hα)
    (QuantumZipper.WedgeMeas.aemeasurable_wedgeRefData smp_base (refA_process γ _) (ae_good hγ hγ2 hα) H) ?_
  filter_upwards [ae_dict hγ hγ2 hα] with q h
  exact ⟨canF γ (γ - 2 / γ) q, fun φ h0 => (pairRaw_nonneg h.2 φ h0).trans (h.1 φ h0).1⟩

end MoT.S23Z
