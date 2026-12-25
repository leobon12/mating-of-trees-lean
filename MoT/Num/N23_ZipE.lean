import MoT.Num.N23_ZipA
import MoT.Num.N23_ZipD
import MoT.Num.N23_ZipS
import MoT.SrfGroup
import IGBlueprint.Lib.N21_2FinPush

/-! # `n23_zip`: the two pairs, their equality in law and the fields read from them

`zData` is read from the pair `x`, `zData'` from the pair cut at the time `zTime`; they have the same law,
and one measurable map reads from them the two fields of weight `4`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open IGBlueprint.Lib.N21_2Fin (IsPush)
open QuantumZipper (FieldSample evalReg coordChange fwdMapInv Qc scaleParam rescale TestFun pairRaw
  lawData IsQuantumWedge drive)
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

/-! ## Test functions and densities -/

theorem integral_dens (χ : Test hWin) (hχ : ∀ z, 0 ≤ χ z) (g : ℂ → ℝ) :
    ∫ z, g z ∂dens χ = ∫ z, g z * χ z := by
  rw [dens, integral_withDensity_eq_integral_toReal_smul χ.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (hχ z), mul_comm]

theorem finite_dens (χ : Test hWin) : IsFiniteMeasure (dens χ) := by
  unfold dens
  exact isFiniteMeasure_withDensity_ofReal
    (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).2

/-- The image of a density under a conformal map is a density. -/
theorem push_dens {f : ℂ → ℂ} (hf : Conf f hWin hWin) (φ : Test hWin) (hφ : ∀ z, 0 ≤ φ z) :
    ∃ ψ : Test hWin, IsPush f hWin φ ψ ∧ (∀ z, 0 ≤ ψ z) ∧ (dens φ).map f = dens ψ := by
  obtain ⟨ψ, hψ, -⟩ := IGBlueprint.Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  have hψ0 : ∀ y, 0 ≤ ψ y := by
    intro y
    by_cases hy : y ∈ f '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have h2 : 0 < ‖deriv f z‖ ^ 2 := by
        have := hf.deriv_ne hz
        positivity
      exact nonneg_of_mul_nonneg_left (by rw [hψ.val z hz]; exact hφ z) h2
    · exact (hψ.off y hy).ge
  have hU : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have hres : (dens φ).restrict (points hWin) = dens φ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [dens, ae_withDensity_iff φ.continuous.measurable.ennreal_ofReal]
    refine Eventually.of_forall fun z hz => ?_
    by_contra h
    exact hz (by
      rw [image_eq_zero_of_notMem_tsupport (fun ht => h (φ.tsupport_subset ht)), ENNReal.ofReal_zero])
  have hfm : AEMeasurable f (dens φ) := by
    rw [← hres]
    exact hf.diff.continuousOn.aemeasurable hU
  refine ⟨ψ, hψ, hψ0, Measure.ext fun A hA => ?_⟩
  have := finite_dens φ
  have := finite_dens ψ
  rw [← measureReal_eq_measureReal_iff, ← integral_indicator_one hA, ← integral_indicator_one hA,
    integral_map hfm (measurable_one.indicator hA).aestronglyMeasurable, integral_dens ψ hψ0,
    integral_dens φ hφ]
  exact (hψ.integral hf.diff hf.inj hf.maps _).symm

theorem chg_push (γ : ℝ) {f : ℂ → ℂ} (hf : Conf f hWin hWin) {φ ψ : Test hWin} (h : IsPush f hWin φ ψ)
    (hφ : ∀ z, 0 ≤ φ z) (k : HField) :
    chg γ hWin f k φ = k ψ + Qc γ * ∫ z, Real.log ‖deriv f z‖ ∂dens φ := by
  unfold chg
  rw [h.apply hf.diff hf.inj hf.maps (hf.corr_cont γ) k, integral_dens φ hφ, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [corr, MoT.Q]
  ring

theorem pairRaw_dens (Z : FieldSample) (hZ : Z 0 = 0) (φ : Test hWin) (hφ : ∀ z, 0 ≤ φ z) :
    pairRaw Z φ = Z (dens φ) := by
  have h0 : (volume.withDensity fun z => ENNReal.ofReal (-φ z)) = 0 := by
    have : (fun z => ENNReal.ofReal (-φ z)) = 0 :=
      funext fun z => ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hφ z))
    rw [this, withDensity_zero]
  unfold pairRaw dens
  rw [h0, hZ, sub_zero]

theorem evalReg_zero (z : FieldSample) : evalReg z 0 = 0 := by
  unfold QuantumZipper.evalReg
  simp only [integral_zero_measure]
  exact tendsto_const_nhds.limUnder_eq

theorem conf_fwdMapInv {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    Conf (fwdMapInv W t) hWin hWin :=
  ⟨QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht,
    QuantumZipper.RS.injOn_fwdMapInv hW hW0 ht,
    fun _ hz => QuantumZipper.RS.fwdMapInv_mem_H hW hW0 ht hz⟩

/-! ## The two pairs -/

variable {γ s : ℝ} {Y : HField → FieldSample} {b : HField → ℝ} {V : Curve → ℝ≥0 → ℝ} {Φ : (ℝ≥0 → ℝ) → Curve}

/-- The field sample of the pair after the cut, in its own normalization. -/
def zW' (γ s : ℝ) (Y : HField → FieldSample) (b : HField → ℝ) (V : Curve → ℝ≥0 → ℝ) (x : HField × Curve) :
    FieldSample :=
  rescale (zU γ s Y b V x) (Qc γ) (scaleParam γ (zU γ s Y b V x))

/-- The field of weight `4` after the cut, in the chart which goes with `zW'`. -/
def zH (γ s : ℝ) (Y : HField → FieldSample) (b : HField → ℝ) (V : Curve → ℝ≥0 → ℝ) (x : HField × Curve) :
    HField :=
  chg γ hWin (mulChart ((b x.1 * scaleParam γ (zU γ s Y b V x) : ℝ) : ℂ))
    (cutField γ x.1 (capOf x.2) (zTime γ s Y b V x))

/-- What the library sees of the pair: the data of the field and the driving function. -/
def zData (Y : HField → FieldSample) (b : HField → ℝ) (V : Curve → ℝ≥0 → ℝ) (x : HField × Curve) :
    ((ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ)) × (ℝ≥0 → ℝ) :=
  (lawData (fun x : HField × Curve => Y x.1) x, fun t : ℝ≥0 => zW b V x t)

/-- The same of the pair unzipped to the time `ztau` and brought to its normalization. -/
def zData' (γ s : ℝ) (Y : HField → FieldSample) (b : HField → ℝ) (V : Curve → ℝ≥0 → ℝ) (x : HField × Curve) :
    ((ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ)) × (ℝ≥0 → ℝ) :=
  (lawData (zW' γ s Y b V) x, fun t : ℝ≥0 =>
    (zW b V x (ztau γ s Y b V x + scaleParam γ (zU γ s Y b V x) ^ 2 * max (t : ℝ) 0) -
      zW b V x (ztau γ s Y b V x)) / scaleParam γ (zU γ s Y b V x))

theorem measurable_zW (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) (r : ℝ) :
    Measurable fun x => zW b V x r := by
  have hVu : Measurable (Function.uncurry fun (u : ℝ≥0) (c : Curve) => V c u) :=
    measurable_uncurry_of_continuous_of_measurable hC.contV
      fun u => (measurable_pi_apply u).comp hC.measV
  unfold zW
  exact (hVu.comp (((((hD.measb.comp measurable_fst).pow_const 2).real_toNNReal).mul_const _).prodMk
    measurable_snd)).div (hD.measb.comp measurable_fst)

theorem measurable_zData (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) : Measurable (zData Y b V) :=
  (measurable_fieldData.comp (hD.measY.comp measurable_fst)).prodMk
    (measurable_pi_iff.2 fun t => measurable_zW hD hC t)

/-- The sample `Y x.1` is a wedge of the library on the space of pairs, and so is every field with the
same law of its full data. -/
theorem zip_wedge_of_law (hγ : γ ∈ Ioo 0 2) (hD : Dictionary γ Y b) (Z : HField × Curve → FieldSample)
    (hZ : QuantumZipper.fieldLawFull QuantumZipper.H Z (cutLaw γ 2 2) =
      QuantumZipper.fieldLawFull QuantumZipper.H (fun x : HField × Curve => Y x.1) (cutLaw γ 2 2)) :
    IsQuantumWedge γ (γ - 2 / γ) Z (cutLaw γ 2 2) := by
  have hprobY := hD.prob
  have hprobC := prob_chord hγ
  have hfst : MeasurePreserving Prod.fst (cutLaw γ 2 2) (thickField γ 4) := by
    rw [cutLaw_eq]
    exact measurePreserving_fst
  have hlaw : QuantumZipper.fieldLawFull QuantumZipper.H (fun x : HField × Curve => Y x.1) (cutLaw γ 2 2) =
      QuantumZipper.fieldLawFull QuantumZipper.H Y (thickField γ 4) := by
    unfold QuantumZipper.fieldLawFull
    rw [← hfst.map_eq]
    exact (Measure.map_map (measurable_fieldData.comp hD.measY) measurable_fst).symm
  obtain ⟨h1, Ω', m, P', X, A, h2, h3, h4, h5, h6⟩ := hD.wedge
  exact ⟨h1, Ω', m, P', X, A, h2, h3, h4, h5, hZ.trans (hlaw.trans h6)⟩

/-- Invariance of the law under unzipping by quantum length, for the two pairs. -/
theorem zip_data_law (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) :
    AEMeasurable (zData' γ s Y b V) (cutLaw γ 2 2) ∧
      (cutLaw γ 2 2).map (zData' γ s Y b V) = (cutLaw γ 2 2).map (zData Y b V) := by
  have hγ0 : 0 < γ := hγ.1
  have := prob_cut hγ hD
  obtain ⟨B, hY', hdr⟩ := zip_sample hγ hD hC
  have hE := QuantumZipper.R18.e6StmtArc_of_X1 QuantumZipper.R18.RTMeas.X1_holds (γ ^ 2) (cutLaw γ 2 2)
    (fun x => Y x.1) B hY' (s / MoT.S10.cL γ) (div_pos hs (Real.exp_pos _))
  simp only [Real.sqrt_sq hγ0.le, hdr] at hE
  have hEq : (cutLaw γ 2 2).map (zData' γ s Y b V) = (cutLaw γ 2 2).map (zData Y b V) := hE
  refine ⟨?_, hEq⟩
  -- the image under a map which is not measurable is a Dirac mass; the driving function at time `1` is
  -- not constant in law
  by_contra hna
  have hd := Measure.map_of_not_aemeasurable_of_ne_zero hna (IsProbabilityMeasure.ne_zero (cutLaw γ 2 2))
  rw [hEq] at hd
  have hev : Measurable fun p : ((ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ)) × (ℝ≥0 → ℝ) => p.2 1 :=
    (measurable_pi_apply (1 : ℝ≥0)).comp measurable_snd
  have h1 := congrArg
    (Measure.map fun p : ((ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ)) × (ℝ≥0 → ℝ) => p.2 1) hd
  rw [Measure.map_map hev (measurable_zData hD hC), Measure.map_dirac' hev] at h1
  have hlaw := gaussianReal_const_mul (hY'.2.2.2.1.toIsPreBrownianReal.hasLaw_eval 1) γ
  have h2 : (cutLaw γ 2 2).map
        ((fun p : ((ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ)) × (ℝ≥0 → ℝ) => p.2 1) ∘ zData Y b V) =
      (cutLaw γ 2 2).map fun x => γ * B 1 x := by
    refine Measure.map_congr (Eventually.of_forall fun x => ?_)
    show zW b V x ((1 : ℝ≥0) : ℝ) = γ * B 1 x
    rw [← hdr x]
    simp [QuantumZipper.drive, Real.sqrt_sq hγ0.le]
  rw [h2, hlaw.map_eq] at h1
  have hne : ∀ v : ℝ≥0, v ≠ 0 → ∀ m c : ℝ, gaussianReal m v ≠ Measure.dirac c := by
    intro v hv m c h
    have := nullSingletonClass_gaussianReal (μ := m) hv
    have h0 : gaussianReal m v {c} = 0 := measure_singleton c
    rw [h] at h0
    simp at h0
  refine hne _ ?_ _ _ h1
  exact mul_ne_zero (fun h => (pow_pos hγ0 2).ne' (congrArg NNReal.toReal h)) one_ne_zero

/-- The unzipped and normalized field is again a wedge of the library. -/
theorem zip_wedge_after (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) :
    IsQuantumWedge γ (γ - 2 / γ) (zW' γ s Y b V) (cutLaw γ 2 2) := by
  obtain ⟨hdm', hEq⟩ := zip_data_law hγ hs hD hC
  refine zip_wedge_of_law hγ hD _ ?_
  have h1 : QuantumZipper.fieldLawFull QuantumZipper.H (zW' γ s Y b V) (cutLaw γ 2 2) =
      ((cutLaw γ 2 2).map (zData' γ s Y b V)).map Prod.fst := by
    exact (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hdm').symm
  have h2 : QuantumZipper.fieldLawFull QuantumZipper.H (fun x : HField × Curve => Y x.1) (cutLaw γ 2 2) =
      ((cutLaw γ 2 2).map (zData Y b V)).map Prod.fst := by
    exact (Measure.map_map measurable_fst (measurable_zData hD hC)).symm
  rw [h1, h2, hEq]

/-! ## The fields of weight `4` read from the two pairs -/

/-- One map `R` reads the field of `x` from `zData` and the field of the cut pair from `zData'`, each in
its chart. For the second this uses Lemma A. -/
theorem zip_fields (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ)
    (R : (ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ) → HField)
    (hR : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → FieldSample),
      IsQuantumWedge γ (γ - 2 / γ) Z P → ∀ φ : Test hWin, (∀ z, 0 ≤ φ z) →
        ∀ᵐ ω ∂P, R (lawData Z ω) φ = pairRaw (Z ω) φ) :
    (∀ᵐ x ∂cutLaw γ 2 2, R (zData Y b V x).1 = chg γ hWin (mulChart (b x.1)) x.1) ∧
      ∀ᵐ x ∂cutLaw γ 2 2, R (zData' γ s Y b V x).1 = zH γ s Y b V x := by
  obtain ⟨φn, hφ0, hsep⟩ := zip_separating
  have hγ0 : 0 < γ := hγ.1
  have hprobY := hD.prob
  have hprobC := prob_chord hγ
  have := prob_cut hγ hD
  have hfst : MeasurePreserving Prod.fst (cutLaw γ 2 2) (thickField γ 4) := by
    rw [cutLaw_eq]
    exact measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (cutLaw γ 2 2) (adjLaw (γ ^ 2) 0 0) := by
    rw [cutLaw_eq]
    exact measurePreserving_snd
  have hint : ∀ᵐ x ∂cutLaw γ 2 2, ∀ φ : Test hWin, (∀ z, 0 ≤ φ z) →
      evalReg (Y x.1) (dens φ) = chg γ hWin (mulChart (b x.1)) x.1 φ ∧
        Y x.1 (dens φ) = chg γ hWin (mulChart (b x.1)) x.1 φ :=
    hfst.quasiMeasurePreserving.ae hD.interior
  have hdrv : ∀ᵐ x ∂cutLaw γ 2 2, Drives (capOf x.2) x.2 ∧ (capOf x.2).W = V x.2 :=
    hsnd.quasiMeasurePreserving.ae hC.drives
  have hwx : IsQuantumWedge γ (γ - 2 / γ) (fun x : HField × Curve => Y x.1) (cutLaw γ 2 2) :=
    zip_wedge_of_law hγ hD _ rfl
  have hww := zip_wedge_after hγ hs hD hC
  have hR1 : ∀ᵐ x ∂cutLaw γ 2 2, ∀ n, R (lawData (fun x : HField × Curve => Y x.1) x) (φn n) =
      pairRaw (Y x.1) (φn n) := ae_all_iff.2 fun n => hR _ (cutLaw γ 2 2) _ hwx (φn n) (hφ0 n)
  have hR2 : ∀ᵐ x ∂cutLaw γ 2 2, ∀ n, R (lawData (zW' γ s Y b V) x) (φn n) =
      pairRaw (zW' γ s Y b V x) (φn n) :=
    ae_all_iff.2 fun n => hR _ (cutLaw γ 2 2) _ hww (φn n) (hφ0 n)
  refine ⟨?_, ?_⟩
  · filter_upwards [hint, hR1] with x h1 h2
    refine hsep _ _ fun n => ?_
    show R (lawData (fun x : HField × Curve => Y x.1) x) (φn n) = _
    rw [h2 n, pairRaw_dens _ (hD.zero _) _ (hφ0 n), (h1 _ (hφ0 n)).2]
  have hpos := zip_scale_pos hγ hs hD hC
  obtain ⟨B, hY', hdr⟩ := zip_sample hγ hD hC
  have hA := zip_lemmaA (γ ^ 2) (cutLaw γ 2 2) (fun x => Y x.1) B hY'
  simp only [Real.sqrt_sq hγ0.le, hdr] at hA
  filter_upwards [hint, hR2, hdrv, hpos, hA] with x h1 h2 h3 ha h5
  have hb := hD.pos x.1
  have hτ : 0 ≤ ztau γ s Y b V x := Real.sInf_nonneg fun _ h => h.1
  have hT : (zTime γ s Y b V x : ℝ) = b x.1 ^ 2 * ztau γ s Y b V x :=
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hτ)
  have h0 : V x.2 0 = 0 := by rw [← h3.2]; exact h3.1.zero
  have hW0c : Continuous fun r : ℝ => V x.2 r.toNNReal :=
    (hC.contV x.2).comp continuous_real_toNNReal
  have hW00 : (fun r : ℝ => V x.2 r.toNNReal) 0 = 0 := by simpa using h0
  have hzWeq : zW b V x = fun r => (fun r : ℝ => V x.2 r.toNNReal) (b x.1 ^ 2 * r) / b x.1 := by
    funext r
    simp only [zW]
    rw [Real.toNNReal_mul (sq_nonneg _)]
  have hzWc : Continuous (zW b V x) := by
    rw [hzWeq]
    exact (hW0c.comp (continuous_const.mul continuous_id)).div_const _
  have hzW0 : zW b V x 0 = 0 := by simp [zW, h0]
  have hfW := conf_fwdMapInv hzWc hzW0 hτ
  have hfu := conf_fwdMapInv hW0c hW00 (mul_nonneg (sq_nonneg (b x.1)) hτ)
  have hunz : (capOf x.2).unzip (zTime γ s Y b V x) =
      fwdMapInv (fun r : ℝ => V x.2 r.toNNReal) (b x.1 ^ 2 * ztau γ s Y b V x) := by
    unfold IGBlueprint.Stage.unzip
    rw [hT]
    congr 1
    funext r
    show (capOf x.2).W r.toNNReal = V x.2 r.toNNReal
    rw [h3.2]
  unfold zH
  refine hsep _ _ fun n => ?_
  have hca := conf_mul_half ha
  obtain ⟨ψ1, hψ1, h10, h1m⟩ := push_dens hca (φn n) (hφ0 n)
  obtain ⟨ψ2, hψ2, h20, h2m⟩ := push_dens hfW ψ1 h10
  have hW0' : zW' γ s Y b V x 0 = 0 := by
    simp [zW', QuantumZipper.rescale, QuantumZipper.coordChange, evalReg_zero]
  have hL : R (zData' γ s Y b V x).1 (φn n) = zW' γ s Y b V x (dens (φn n)) := by
    show R (lawData (zW' γ s Y b V) x) (φn n) = _
    rw [h2 n, pairRaw_dens _ hW0' _ (hφ0 n)]
  have hWv : zW' γ s Y b V x (dens (φn n)) = evalReg (zU γ s Y b V x) (dens ψ1) +
      Qc γ * ∫ z, Real.log ‖deriv (mulChart (scaleParam γ (zU γ s Y b V x))) z‖ ∂dens (φn n) := by
    rw [← h1m]
    rfl
  have hA' : evalReg (zU γ s Y b V x) (dens ψ1) = zU γ s Y b V x (dens ψ1) :=
    h5 _ hτ ⟨ψ1, ψ1.contDiff, ψ1.hasCompactSupport, ψ1.tsupport_subset⟩ h10
  have hUv : zU γ s Y b V x (dens ψ1) = evalReg (Y x.1) (dens ψ2) +
      Qc γ * ∫ z, Real.log ‖deriv (fwdMapInv (zW b V x) (ztau γ s Y b V x)) z‖ ∂dens ψ1 := by
    rw [← h2m]
    rfl
  have hscale : EqOn
      (fwdMapInv (fun r : ℝ => V x.2 r.toNNReal) (b x.1 ^ 2 * ztau γ s Y b V x) ∘
        mulChart ((b x.1 * scaleParam γ (zU γ s Y b V x) : ℝ) : ℂ))
      (mulChart (b x.1) ∘ (fwdMapInv (zW b V x) (ztau γ s Y b V x) ∘
        mulChart (scaleParam γ (zU γ s Y b V x)))) (points hWin) := by
    intro w hw
    have haw := hca.maps hw
    have e := QuantumZipper.RS.fwdMapInv_scale hW0c hW00 hb hτ haw
    rw [← hzWeq] at e
    have hbc : (b x.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    simp only [Function.comp, mulChart] at e ⊢
    rw [e, mul_div_cancel₀ _ hbc, Complex.ofReal_mul, mul_assoc]
  have hchain : chg γ hWin (mulChart ((b x.1 * scaleParam γ (zU γ s Y b V x) : ℝ) : ℂ))
        (cutField γ x.1 (capOf x.2) (zTime γ s Y b V x)) =
      chg γ hWin (mulChart (scaleParam γ (zU γ s Y b V x)))
        (chg γ hWin (fwdMapInv (zW b V x) (ztau γ s Y b V x))
          (chg γ hWin (mulChart (b x.1)) x.1)) := by
    unfold cutField
    rw [hunz, chg_comp γ hfu (conf_mul_half (mul_pos hb ha)), chg_comp γ hfW hca,
      chg_comp γ (conf_mul_half hb) (hfW.comp hca)]
    exact MoT.S03S2.chg_congr' γ hscale _
  rw [hL, hWv, hA', hUv, hchain, chg_push γ hca hψ1 (hφ0 n), chg_push γ hfW hψ2 h10,
    (h1 ψ2 h20).1]

/-- **Equality in law**, for the field in the chart of the dictionary together with the circle averages of
its sample, before and after the cut. -/
theorem zip_transfer (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) :
    ∃ F G : HField × Curve → HField × (ℕ → ℝ), Measurable F ∧ AEMeasurable G (cutLaw γ 2 2) ∧
      (cutLaw γ 2 2).map G = (cutLaw γ 2 2).map F ∧
      (∀ᵐ x ∂cutLaw γ 2 2, F x = (chg γ hWin (mulChart (b x.1)) x.1, QuantumZipper.CoordsFull.coordsFull (Y x.1))) ∧
      ∀ᵐ x ∂cutLaw γ 2 2, G x = (zH γ s Y b V x, QuantumZipper.CoordsFull.coordsFull (zW' γ s Y b V x)) := by
  obtain ⟨R, hRm, hR⟩ := zip_recon γ hγ
  obtain ⟨h1, h2⟩ := zip_fields hγ hs hD hC R hR
  obtain ⟨hdm', hEq⟩ := zip_data_law hγ hs hD hC
  have hdm := measurable_zData hD hC
  obtain ⟨g, hg⟩ : ∃ g : ((ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ)) × (ℝ≥0 → ℝ) → HField × (ℕ → ℝ),
      g = fun p => (R p.1, p.1.1) := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    exact (hRm.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)
  refine ⟨g ∘ zData Y b V, g ∘ zData' γ s Y b V, hgm.comp hdm, hgm.comp_aemeasurable hdm', ?_, ?_, ?_⟩
  · rw [← AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hdm', hEq,
      Measure.map_map hgm hdm]
  · filter_upwards [h1] with x hx
    rw [hg]
    exact Prod.ext hx rfl
  · filter_upwards [h2] with x hx
    rw [hg]
    exact Prod.ext hx rfl


end MoT.N23.Zip
