import MoT.Num.N23_ZipBase

/-! # `n23_zip`: the sample of the library on the space of pairs, its scale and its lengths

On the space of pairs, `Y x.1` is a wedge of the library and the driving function of the chord, seen at
the scale `b x.1`, is `γ` times a Brownian motion independent of it. The library then gives that the
unzipped field has a positive scale and that at the capacity time `ztau` both of its lengths along the
curve are the prescribed one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open QuantumZipper (FieldSample scaleParam TestFun pairRaw IsQuantumWedge drive pathOf)
open QuantumZipper.LocLen
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

variable {γ s : ℝ} {Y : HField → FieldSample} {b : HField → ℝ} {V : Curve → ℝ≥0 → ℝ} {Φ : (ℝ≥0 → ℝ) → Curve}

theorem prob_chord (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := by
  have h := MoT.S11C3.prob_adj hγ (w := 2) (by nlinarith [hγ.1, hγ.2])
  rwa [sub_self] at h

theorem cutLaw_eq (γ : ℝ) : cutLaw γ 2 2 = (thickField γ 4).prod (adjLaw (γ ^ 2) 0 0) := by
  unfold cutLaw
  rw [sub_self, show (2 : ℝ) + 2 = 4 by norm_num]

theorem prob_cut (hγ : γ ∈ Ioo 0 2) (hD : Dictionary γ Y b) : IsProbabilityMeasure (cutLaw γ 2 2) := by
  have := hD.prob
  have := prob_chord hγ
  rw [cutLaw_eq]
  infer_instance

theorem measurable_fieldData :
    Measurable fun z : FieldSample =>
      (QuantumZipper.CoordsFull.coordsFull z, fun ρ : TestFun QuantumZipper.H => pairRaw z ρ.1) := by
  refine QuantumZipper.CoordsFull.measurable_coordsFull.prodMk (measurable_pi_iff.2 fun ρ => ?_)
  unfold pairRaw
  exact (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- The pair `(Y x.1, zW b V x)` is a sample of the library. -/
theorem zip_sample (hγ : γ ∈ Ioo 0 2) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) :
    ∃ B : ℝ≥0 → HField × Curve → ℝ,
      QuantumZipper.Thm13Asm.IsPStarSample (γ ^ 2) (cutLaw γ 2 2) (fun x => Y x.1) B ∧
      ∀ x, drive (γ ^ 2) B x = zW b V x := by
  have hγ0 : 0 < γ := hγ.1
  have hprobY := hD.prob
  have hprobC := prob_chord hγ
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = (thickField γ 4).prod (adjLaw (γ ^ 2) 0 0) := ⟨_, rfl⟩
  rw [cutLaw_eq, ← hμdef]
  have hμprob : IsProbabilityMeasure μ := by rw [hμdef]; infer_instance
  have hfst : MeasurePreserving Prod.fst μ (thickField γ 4) := hμdef ▸ measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd μ (adjLaw (γ ^ 2) 0 0) := hμdef ▸ measurePreserving_snd
  -- the Brownian motion, seen at the random scale
  obtain ⟨B0, hB0def⟩ : ∃ B0 : ℝ≥0 → HField × Curve → ℝ, B0 = fun t x => V x.2 t / γ := ⟨_, rfl⟩
  have hB0 : IsBrownianReal B0 μ := by
    subst hB0def
    refine ⟨⟨fun I => ?_⟩, ?_⟩
    · exact (hC.brown.hasLaw I).comp ⟨measurable_snd.aemeasurable, hsnd.map_eq⟩
    · exact hsnd.quasiMeasurePreserving.ae hC.brown.cont
  have hind0 : IndepFun (Prod.fst : HField × Curve → HField) (pathOf B0) μ := by
    subst hμdef
    subst hB0def
    exact indepFun_prod (X := id) (Y := fun c => fun t : ℝ≥0 => V c t / γ) measurable_id
      (measurable_pi_iff.2 fun t => ((measurable_pi_apply t).comp hC.measV).div_const γ)
  have hcm : Measurable fun h : HField => (b h ^ 2).toNNReal := (hD.measb.pow_const 2).real_toNNReal
  have hc0 : ∀ h : HField, (b h ^ 2).toNNReal ≠ 0 :=
    fun h => (Real.toNNReal_pos.2 (pow_pos (hD.pos h) 2)).ne'
  obtain ⟨hB, hI⟩ := QuantumZipper.F2.randScale_of_aemeasurable hB0 (ξ := Prod.fst)
    measurable_fst.aemeasurable hcm hc0 hind0
  obtain ⟨B, hBdef⟩ : ∃ B, B = QuantumZipper.F2.rscale ((fun h : HField => (b h ^ 2).toNNReal) ∘
    (Prod.fst : HField × Curve → HField)) B0 := ⟨_, rfl⟩
  rw [← hBdef] at hB hI
  have hdr : ∀ x, drive (γ ^ 2) B x = zW b V x := by
    intro x
    funext r
    have hb := hD.pos x.1
    have hsq : √(((b x.1 ^ 2).toNNReal : ℝ≥0) : ℝ) = b x.1 := by
      rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hb.le]
    simp only [QuantumZipper.drive, hBdef, hB0def, QuantumZipper.F2.rscale, Function.comp, zW]
    rw [Real.sqrt_sq hγ0.le, hsq]
    field_simp
  have hlaw : QuantumZipper.fieldLawFull QuantumZipper.H (fun x : HField × Curve => Y x.1) μ =
      QuantumZipper.fieldLawFull QuantumZipper.H Y (thickField γ 4) := by
    unfold QuantumZipper.fieldLawFull
    rw [← hfst.map_eq]
    exact (Measure.map_map (measurable_fieldData.comp hD.measY) measurable_fst).symm
  have hwx : IsQuantumWedge γ (γ - 2 / γ) (fun x : HField × Curve => Y x.1) μ := by
    obtain ⟨h1, Ω', m, P', X, A, h2, h3, h4, h5, h6⟩ := hD.wedge
    exact ⟨h1, Ω', m, P', X, A, h2, h3, h4, h5, hlaw.trans h6⟩
  refine ⟨B, ⟨pow_pos hγ0 2, by nlinarith [hγ.1, hγ.2], ?_, hB, hI.comp hD.measY measurable_id⟩, hdr⟩
  rw [Real.sqrt_sq hγ0.le]
  exact hwx

/-- At the time at which the library length is `s / cL γ`, the facts of the library. -/
theorem zip_hit (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) :
    ∀ᵐ x ∂cutLaw γ 2 2, R5c.HitScaleZipArc γ (s / MoT.S10.cL γ) (Y x.1, zW b V x) := by
  have hγ0 : 0 < γ := hγ.1
  have := prob_cut hγ hD
  obtain ⟨B, hP, hdr⟩ := zip_sample hγ hD hC
  have hℓ : 0 < s / MoT.S10.cL γ := div_pos hs (Real.exp_pos _)
  have hYO := QuantumZipper.SWCore.yMergeOffTipStmt_holds
  have hCo : LenPairCocycleArcStmt := lenPairCocycleArc_of_yMergeOffTip hYO
  have hF : LenFiniteArcStmt := lenFiniteArc_of_baseFinite QuantumZipper.R18.RTMeas.X1_holds
    (wedgePairCocycleArc_of_yMergeOffTip hYO)
  have hsm : LenStrictMonoArcStmt := lenStrictMonoArc_of_yMergeOffTip hYO hCo hF
  have hSZ := R5c.hitScaleZipArcStmt_of_nodes hsm hF (pStarAreaAll_of_yMergeOffTip hYO)
  filter_upwards [hSZ (γ ^ 2) (cutLaw γ 2 2) (fun x => Y x.1) B hP _ hℓ] with x hz
  simpa only [Real.sqrt_sq hγ0.le, hdr] using hz

/-- At the time `ztau` the two library lengths along the curve are both `s / cL γ`. -/
theorem zip_time (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) :
    ∀ᵐ x ∂cutLaw γ 2 2, 0 < ztau γ s Y b V x ∧
      unzipLengthsArc γ (Y x.1, zW b V x) (ztau γ s Y b V x) =
        (ENNReal.ofReal (s / MoT.S10.cL γ), ENNReal.ofReal (s / MoT.S10.cL γ)) := by
  have hγ0 : 0 < γ := hγ.1
  have := prob_cut hγ hD
  obtain ⟨B, hP, hdr⟩ := zip_sample hγ hD hC
  have hℓ : 0 < s / MoT.S10.cL γ := div_pos hs (Real.exp_pos _)
  have hX1 := QuantumZipper.R18.RTMeas.X1_holds
  have hYO := QuantumZipper.SWCore.yMergeOffTipStmt_holds
  have hCo : LenPairCocycleArcStmt := lenPairCocycleArc_of_yMergeOffTip hYO
  have hF : LenFiniteArcStmt :=
    lenFiniteArc_of_baseFinite hX1 (wedgePairCocycleArc_of_yMergeOffTip hYO)
  have hsm : LenStrictMonoArcStmt := lenStrictMonoArc_of_yMergeOffTip hYO hCo hF
  have hI : R5c.PStarLenInfArcStmt :=
    R5c.pStarLenInfArc_of
      (QuantumZipper.F1.pStarCanonLawStmt_of QuantumZipper.F1.wedgeAddConstLawStmt_holds)
      (pStarZipLenInputsLoc_of_yMergeOffTip hYO) R5c.lenReadTimeArc_holds hsm
      (pStarGoodOffAll_of_yMergeOffTip hYO) (unzipBdryPosArc_of_yMergeOffTip hYO) hF
  have hsurj : LenLeftSurjArcStmt :=
    lenLeftSurjArc_of_reg (lenLeftRegArc_of_yMergeOffTip hYO hCo hF)
      (lenLeftUnbddArc_of_pStarLenInf hI) hCo hF
  filter_upwards [hsm (γ ^ 2) (cutLaw γ 2 2) (fun x => Y x.1) B hP,
    hsurj (γ ^ 2) (cutLaw γ 2 2) (fun x => Y x.1) B hP, zip_hit hγ hs hD hC,
    QuantumZipper.R18.f1StmtArc_of_X1 hX1 (γ ^ 2) (cutLaw γ 2 2) (fun x => Y x.1) B hP]
    with x hm hsu hz hF1
  simp only [Real.sqrt_sq hγ0.le, QuantumZipper.F1.pcfg, hdr] at hm hsu hF1
  have ht : 0 < ztau γ s Y b V x := hz.pos
  obtain ⟨t, ht0, htl⟩ := hsu _ hℓ
  have hL : (unzipLengthsArc γ (Y x.1, zW b V x) (ztau γ s Y b V x)).1 =
      ENNReal.ofReal (s / MoT.S10.cL γ) := by
    have e : ztau γ s Y b V x = t := leftTimeArc_of_eq (c := (Y x.1, zW b V x)) hm ht0 htl
    rw [e]; exact htl
  refine ⟨ht, Prod.ext hL ?_⟩
  rw [← hF1 _ ht.le]
  exact hL

/-- The unzipped field has a positive scale, so that the last step of the zipper is a true dilation. -/
theorem zip_scale_pos (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) :
    ∀ᵐ x ∂cutLaw γ 2 2, 0 < scaleParam γ (zU γ s Y b V x) :=
  (zip_hit hγ hs hD hC).mono fun _ h => h.scale


end MoT.N23.Zip
