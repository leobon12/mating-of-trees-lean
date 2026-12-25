import MoT.Num.N14_RA
import MoT.Num.N14_RC
import MoT.Num.N14_RF
import MoT.Num.N14_RH
import MoT.S06P1BO4s
import MoT.SrfGroup
import MoT.Anc3Def
import MoT.Anc3Test

/-! # The count measure on `(0,r)` and its mean do not depend on the radius of the pinning semicircle -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

variable {γ w r X : ℝ} {E : Set ℝ} {h h' : HField}

/-- The constant `X` as a distribution on the half-plane. -/
def cst (X : ℝ) : HField := regular hWin fun _ => X

theorem regular_const (U : Window) (X : ℝ) (φ : Test U) : regular U (fun _ => X) φ = ∫ z, X * φ z := by
  have hg : LocallyIntegrable (fun _ : ℂ => X) volume := locallyIntegrable_const X
  have H : ∃ h : Fld U, ∀ φ : Test U, h φ = ∫ z, X * φ z := by
    refine ⟨Distribution.ofFun U (fun _ => X) volume ⊤, fun ψ => ?_⟩
    rw [Distribution.ofFun_apply (hg.locallyIntegrableOn _)]
    exact integral_congr_ae (ae_of_all _ fun z => by simp [mul_comm])
  exact Classical.epsilon_spec H φ

theorem add_cst_zero (h : HField) : h + cst 0 = h := by
  have : cst 0 = 0 := by
    refine DFunLike.ext _ _ fun φ => ?_
    rw [cst, regular_const]
    simp
  rw [this, add_zero]

theorem halfD_le (r : ℝ) : halfBallW 0 r ≤ hWin := inf_le_right

/-- The unit constant on the half disc. -/
def unitD (r : ℝ) : Fld (halfBallW 0 r) := restrictField (halfBallW 0 r) (cst 1)

theorem unitD_apply (r : ℝ) (φ : Test (halfBallW 0 r)) : unitD r φ = ∫ z, φ z := by
  rw [unitD, IGBlueprint.Lib.N2_3R.restrictField_apply (halfD_le r), cst, regular_const,
    IGBlueprint.Lib.N2_3R.asTest_eq (halfD_le r)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply, halfD_le r]

theorem restr_add_cst (r X : ℝ) (h : HField) :
    restrictField (halfBallW 0 r) (h + cst X) = restrictField (halfBallW 0 r) h + X • unitD r := by
  refine DFunLike.ext _ _ fun φ => ?_
  have e : (restrictField (halfBallW 0 r) h + X • unitD r) φ =
      restrictField (halfBallW 0 r) h φ + X * unitD r φ := rfl
  rw [e, unitD_apply, IGBlueprint.Lib.N2_3R.restrictField_apply (halfD_le r),
    IGBlueprint.Lib.N2_3R.restrictField_apply (halfD_le r)]
  have e2 : (h + cst X) (asTest hWin φ) = h (asTest hWin φ) + cst X (asTest hWin φ) := rfl
  rw [e2, cst, regular_const, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [IGBlueprint.Lib.N2_3R.asTest_eq (halfD_le r)]
  simp [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply, halfD_le r]

/-- The length on `(0,r)` is a function of the field on the half disc. -/
def Loc (γ r : ℝ) (h : HField) : Prop :=
  (qLen γ h).restrict (Ioo 0 r) = (edgeLen γ (Ioo 0 r) (restrictField (halfBallW 0 r) h)).restrict (Ioo 0 r)

def Good (γ r : ℝ) (h : HField) : Prop :=
  ∀ X : ℝ, qLen γ (h + cst X) = ENNReal.ofReal (Real.exp (γ / 2 * X)) • qLen γ h ∧ Loc γ r (h + cst X)

theorem Good.loc (H : Good γ r h) : Loc γ r h := by
  have := (H 0).2
  rwa [add_cst_zero] at this

theorem qLen_zero (γ : ℝ) (h : HField) : qLen γ h ({0}ᶜ)ᶜ = 0 := by
  unfold qLen qLenOn
  split_ifs with H
  · exact H.choose_spec.1
  · rfl

theorem good_of_rule (H : EdgeRule γ hWin {0}ᶜ h) : Good γ r h := by
  intro X
  have hu : ContinuousOn (fun _ : ℂ => X) (points hWin ∪ onLine {0}ᶜ) := continuousOn_const
  have hshift : qLen γ (h + cst X) = ENNReal.ofReal (Real.exp (γ / 2 * X)) • qLen γ h := by
    obtain ⟨-, -, h3⟩ := H _ hu hWin id {0}ᶜ id (edgeChart_id (flatEdge_half isOpen_compl_singleton))
    rw [chg_id] at h3
    refine Measure.ext fun B hB => ?_
    have h4 := h3 (B ∩ {0}ᶜ) inter_subset_right (hB.inter (measurableSet_singleton 0).compl)
    rw [image_id, setLIntegral_const, edgeLen_half, edgeLen_half] at h4
    change qLen γ (h + cst X) (B ∩ {0}ᶜ) = _ * qLen γ h (B ∩ {0}ᶜ) at h4
    rw [measure_inter_conull (qLen_zero _ _), measure_inter_conull (qLen_zero _ _)] at h4
    rw [Measure.smul_apply, smul_eq_mul]
    exact h4
  refine ⟨hshift, ?_⟩
  have hflat : FlatEdge (halfBallW 0 r) (Ioo 0 r) := by
    refine ⟨isOpen_Ioo, fun x hx => ⟨r - x, by linarith [hx.2], ?_⟩⟩
    ext z
    constructor
    · intro hz
      exact ⟨hz.2, hz.1.2⟩
    · intro hz
      refine ⟨⟨?_, hz.2⟩, hz.1⟩
      have h1 : dist z (x : ℂ) < r - x := hz.1
      have h2 : dist (x : ℂ) ((0 : ℝ) : ℂ) = x := by
        rw [Complex.ofReal_zero, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      have h3 := dist_triangle z (x : ℂ) ((0 : ℝ) : ℂ)
      show dist z ((0 : ℝ) : ℂ) < r
      linarith
  have hchart : EdgeChart id (halfBallW 0 r) hWin (Ioo 0 r) {0}ᶜ id :=
    ⟨⟨differentiableOn_id, injOn_id _, fun z hz => halfD_le r hz⟩, hflat,
      fun x hx => ⟨ne_of_gt hx.1, tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id⟩⟩
  obtain ⟨-, -, h3⟩ := H _ hu _ id (Ioo 0 r) id hchart
  rw [MoT.S06P1B.chg_id_restrict γ (halfD_le r)] at h3
  refine Measure.ext fun B hB => ?_
  have h4 := h3 (B ∩ Ioo 0 r) inter_subset_right (hB.inter measurableSet_Ioo)
  rw [image_id, setLIntegral_const, edgeLen_half γ {0}ᶜ] at h4
  change _ = _ * qLen γ h (B ∩ Ioo 0 r) at h4
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  change qLen γ (h + cst X) (B ∩ Ioo 0 r) = edgeLen γ (Ioo 0 r) (restrictField (halfBallW 0 r) (h + cst X)) (B ∩ Ioo 0 r)
  rw [hshift, Measure.smul_apply, smul_eq_mul]
  exact h4.symm

/-- The count measure as a function of the field on the half disc. -/
def Gm (γ w r : ℝ) (E : Set ℝ) (t : Fld (halfBallW 0 r)) : Measure ℝ :=
  open Classical in
  if H : ∃ h : HField, Loc γ r h ∧ restrictField (halfBallW 0 r) h = t then mLim γ w (Ioo 0 r) E H.choose else 0

theorem Gm_restr {w : ℝ} (ha : 0 < aExp γ w) (hh : Loc γ r h) :
    Gm γ w r E (restrictField (halfBallW 0 r) h) = mLim γ w (Ioo 0 r) E h := by
  have H : ∃ g : HField, Loc γ r g ∧ restrictField (halfBallW 0 r) g = restrictField (halfBallW 0 r) h :=
    ⟨h, hh, rfl⟩
  unfold Gm
  rw [dif_pos H]
  refine mLim_local ha ?_
  have h1 := H.choose_spec.1
  have h2 := H.choose_spec.2
  exact Eq.trans h1 ((congrArg (fun t => (edgeLen γ (Ioo 0 r) t).restrict (Ioo 0 r)) h2).trans (Eq.symm hh))

/-- The almost sure properties of one field. -/
def Pr (γ w r : ℝ) (E : Set ℝ) (h : HField) : Prop :=
  IsCountLimit γ w (Ioo 0 r) E h (mLim γ w (Ioo 0 r) E h) ∧ (∀ s, mLim γ w (Ioo 0 r) E h {s} = 0) ∧
    mLim γ w (Ioo 0 r) E h Eᶜ = 0

theorem zero_nmem_Ioo (r : ℝ) : ((Ioo 0 r : Set ℝ)ᶜ).Nonempty := ⟨0, fun h0 => lt_irrefl _ h0.1⟩

theorem Pr.shift {w : ℝ} (hγ : 0 < γ)
    (hq : qLen γ h' = ENNReal.ofReal (Real.exp (γ / 2 * X)) • qLen γ h) (H : Pr γ w r E h) : Pr γ w r E h' := by
  have hm := mLim_shift (w := w) (E := E) hγ isOpen_Ioo (zero_nmem_Ioo r) hq
  refine ⟨?_, fun s => ?_, ?_⟩
  · rw [hm]; exact H.1.shift hγ hq
  · rw [hm, Measure.smul_apply, H.2.1 s, smul_zero]
  · rw [hm, Measure.smul_apply, H.2.2, smul_zero]

theorem Pr.local' {w : ℝ} (ha : 0 < aExp γ w) (hh : Loc γ r h) (hh' : Loc γ r h')
    (e : restrictField (halfBallW 0 r) h' = restrictField (halfBallW 0 r) h) (H : Pr γ w r E h) : Pr γ w r E h' := by
  have hq : (qLen γ h').restrict (Ioo 0 r) = (qLen γ h).restrict (Ioo 0 r) := by
    unfold Loc at hh hh'
    rw [hh', e, hh]
  have hm := mLim_local (w := w) (E := E) ha hq
  unfold Pr
  rw [hm]
  exact ⟨H.1.local ha hq, H.2.1, H.2.2⟩

theorem aem_smul {A : Type*} [MeasurableSpace A] {ν : Measure A} {c : A → ℝ≥0∞} {m : A → Measure ℝ}
    (hc : Measurable c) (hm : AEMeasurable m ν) : AEMeasurable (fun a => c a • m a) ν := by
  refine ⟨fun a => c a • hm.mk m a, Measure.measurable_of_measurable_coe _ fun s hs => ?_, ?_⟩
  · simp only [Measure.smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp hm.measurable_mk)
  · filter_upwards [hm.ae_eq_mk] with a ha
    rw [ha]

/-- The statement for two radii, the smaller first. -/
theorem lam_change {w : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < aExp γ w) (hr : 0 < r) {R1 R2 : ℝ} (h1 : r ≤ R1) (h12 : R1 ≤ R2)
    (hgood : ∀ R : ℝ, 0 < R → ∀ᵐ h ∂fieldR R, Good γ r h) :
    (CountGood γ w (Ioo 0 r) E R1 ↔ CountGood γ w (Ioo 0 r) E R2) ∧
      (CountGood γ w (Ioo 0 r) E R1 →
        ∀ φ : ℝ → ℝ≥0∞, Measurable φ → lam γ w (Ioo 0 r) E R1 φ = lam γ w (Ioo 0 r) E R2 φ) := by
  have hγ0 : 0 < γ := hγ.1
  have hR1 : 0 < R1 := hr.trans_le h1
  have hR2 : 0 < R2 := hR1.trans_le h12
  have sb1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have sb2 : StandardBorelSpace (Fld (halfBallW 0 r)) := LQGMetric.standardBorelSpace_distOn _
  have ne1 : Nonempty HField := ⟨0⟩
  have p1 : IsProbabilityMeasure (fieldR R1) := (S03F1.isGaussField_pin S03F1.Flat.half (isPin_foldedCircle hR1)).1
  have p2 : IsProbabilityMeasure (fieldR R2) := (S03F1.isGaussField_pin S03F1.Flat.half (isPin_foldedCircle hR2)).1
  set g := gaussianReal 0 (2 * Real.log (R2 / R1)).toNNReal with hg_def
  set V := halfBallW 0 r with hV_def
  have hres : Measurable (restrictField V : HField → Fld V) :=
    IGBlueprint.Lib.N2_3R.measurable_restrictField (halfD_le r)
  set T : HField × ℝ → Fld V := fun p => restrictField V p.1 + p.2 • unitD r with hT_def
  have hTr : ∀ p : HField × ℝ, T p = restrictField V (p.1 + cst p.2) := fun p => (restr_add_cst r p.2 p.1).symm
  have hadd : Measurable fun q : Fld V × ℝ => q.1 + q.2 • unitD r := by
    refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    have he : Measurable fun t : Fld V => t φ := (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id) φ
    exact (he.comp measurable_fst).add (measurable_snd.mul_const (unitD r φ))
  have hT : Measurable T := hadd.comp ((hres.comp measurable_fst).prodMk measurable_snd)
  have hVR : points V ⊆ Metric.ball 0 R1 := fun z hz =>
    Metric.ball_subset_ball h1 (show z ∈ Metric.ball (0 : ℂ) r from hz.1)
  have hlaw : (fieldR R2).map (restrictField V) = ((fieldR R1).prod g).map T := by
    rw [fieldR_restrict_change hR1 h12 (halfD_le r) hVR (unitD r) (unitD_apply r)]
    have e : ((fieldR R1).map (restrictField V)).prod g =
        ((fieldR R1).prod g).map (Prod.map (restrictField V) id) := by
      rw [← Measure.map_prod_map _ _ hres measurable_id, Measure.map_id]
    rw [e, Measure.map_map hadd (hres.prodMap measurable_id)]
    rfl
  have good1 := hgood R1 hR1
  have good2 := hgood R2 hR2
  have good12 : ∀ᵐ p ∂(fieldR R1).prod g, Good γ r p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := fieldR R1) (ν := g)).ae good1
  set c : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (cExp γ w * x)) with hc_def
  have hc : Measurable c := by rw [hc_def]; fun_prop
  -- the function on the half disc at `R1 + constant`
  have hGT : ∀ᵐ p ∂(fieldR R1).prod g, Gm γ w r E (T p) = c p.2 • mLim γ w (Ioo 0 r) E p.1 := by
    filter_upwards [good12] with p hp
    rw [hTr, Gm_restr ha (hp p.2).2, mLim_shift hγ0 isOpen_Ioo (zero_nmem_Ioo r) (hp p.2).1]
  have hG2 : ∀ᵐ h ∂fieldR R2, Gm γ w r E (restrictField V h) = mLim γ w (Ioo 0 r) E h := by
    filter_upwards [good2] with h hh
    exact Gm_restr ha hh.loc
  set I := ∫⁻ x, c x ∂g with hI
  have hnorm : ENNReal.ofReal (R2 ^ (-(cExp γ w ^ 2))) * I = ENNReal.ofReal (R1 ^ (-(cExp γ w ^ 2))) :=
    norm_cancel hR1 h12
  have hI0 : I ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnorm
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hR1 _)).ne hnorm
  have hIt : I ≠ ⊤ := by
    intro h0
    rw [h0, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hR2 _)).ne'] at hnorm
    exact ENNReal.ofReal_ne_top hnorm.symm
  -- the mean at `R2` from the mean at `R1`
  have key : AEMeasurable (Gm γ w r E) ((fieldR R2).map (restrictField V)) →
      AEMeasurable (mLim γ w (Ioo 0 r) E) (fieldR R1) → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ h, ∫⁻ x, φ x ∂mLim γ w (Ioo 0 r) E h ∂fieldR R2 =
        (∫⁻ h, ∫⁻ x, φ x ∂mLim γ w (Ioo 0 r) E h ∂fieldR R1) * I := by
    intro hG hm φ hφ
    have hF : AEMeasurable (fun t => ∫⁻ x, φ x ∂Gm γ w r E t) ((fieldR R2).map (restrictField V)) :=
      (Measure.measurable_lintegral hφ).comp_aemeasurable hG
    calc ∫⁻ h, ∫⁻ x, φ x ∂mLim γ w (Ioo 0 r) E h ∂fieldR R2
        = ∫⁻ h, ∫⁻ x, φ x ∂Gm γ w r E (restrictField V h) ∂fieldR R2 := by
          refine lintegral_congr_ae ?_
          filter_upwards [hG2] with h hh
          rw [hh]
      _ = ∫⁻ t, ∫⁻ x, φ x ∂Gm γ w r E t ∂(fieldR R2).map (restrictField V) :=
          (lintegral_map' hF hres.aemeasurable).symm
      _ = ∫⁻ p, ∫⁻ x, φ x ∂Gm γ w r E (T p) ∂(fieldR R1).prod g := by
          rw [hlaw] at hF ⊢
          exact lintegral_map' hF hT.aemeasurable
      _ = ∫⁻ p, (∫⁻ x, φ x ∂mLim γ w (Ioo 0 r) E p.1) * c p.2 ∂(fieldR R1).prod g := by
          refine lintegral_congr_ae ?_
          filter_upwards [hGT] with p hp
          rw [hp, lintegral_smul_measure, smul_eq_mul, mul_comm]
      _ = _ := lintegral_prod_mul ((Measure.measurable_lintegral hφ).comp_aemeasurable hm) hc.aemeasurable
  have keylam : AEMeasurable (Gm γ w r E) ((fieldR R2).map (restrictField V)) →
      AEMeasurable (mLim γ w (Ioo 0 r) E) (fieldR R1) → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      lam γ w (Ioo 0 r) E R1 φ = lam γ w (Ioo 0 r) E R2 φ := by
    intro hG hm φ hφ
    unfold lam
    rw [key hG hm φ hφ, mul_comm _ I, ← mul_assoc, hnorm]
  have keyK : AEMeasurable (Gm γ w r E) ((fieldR R2).map (restrictField V)) →
      AEMeasurable (mLim γ w (Ioo 0 r) E) (fieldR R1) → ∀ K : Set ℝ, IsCompact K →
      ∫⁻ h, mLim γ w (Ioo 0 r) E h K ∂fieldR R2 = (∫⁻ h, mLim γ w (Ioo 0 r) E h K ∂fieldR R1) * I := by
    intro hG hm K hK
    have h := key hG hm (K.indicator 1) (measurable_one.indicator hK.measurableSet)
    simpa only [lintegral_indicator_one hK.measurableSet] using h
  have up : CountGood γ w (Ioo 0 r) E R1 → AEMeasurable (Gm γ w r E) ((fieldR R2).map (restrictField V)) := by
    intro H
    rw [hlaw]
    refine aemeasurable_map_of_comp _ hT ?_
    exact (aem_smul (hc.comp measurable_snd) H.meas.comp_fst).congr (hGT.mono fun p hp => hp.symm)
  have down : CountGood γ w (Ioo 0 r) E R2 → AEMeasurable (Gm γ w r E) ((fieldR R2).map (restrictField V)) ∧
      AEMeasurable (mLim γ w (Ioo 0 r) E) (fieldR R1) := by
    intro H
    have hG : AEMeasurable (Gm γ w r E) ((fieldR R2).map (restrictField V)) :=
      aemeasurable_map_of_comp _ hres (H.meas.congr (hG2.mono fun h hh => hh.symm))
    refine ⟨hG, ?_⟩
    have h3 : AEMeasurable (fun p : HField × ℝ => c p.2 • mLim γ w (Ioo 0 r) E p.1) ((fieldR R1).prod g) := by
      rw [hlaw] at hG
      exact (hG.comp_measurable hT).congr hGT
    have h4 : ∀ᵐ q ∂g.prod (fieldR R1),
        c q.1 • mLim γ w (Ioo 0 r) E q.2 = h3.mk _ (q.2, q.1) :=
      (Measure.measurePreserving_swap (μ := g) (ν := fieldR R1)).quasiMeasurePreserving.ae h3.ae_eq_mk
    obtain ⟨x0, hx0⟩ := (Measure.ae_ae_of_ae_prod h4).exists
    have hc0 : c x0 ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hct : c x0 ≠ ⊤ := ENNReal.ofReal_ne_top
    have h5 : AEMeasurable (fun h => (c x0)⁻¹ • h3.mk _ (h, x0)) (fieldR R1) :=
      aem_smul measurable_const (h3.measurable_mk.comp measurable_prodMk_right).aemeasurable
    refine h5.congr ?_
    filter_upwards [hx0] with h hh
    rw [← hh, smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
  have upG : CountGood γ w (Ioo 0 r) E R1 → CountGood γ w (Ioo 0 r) E R2 := by
    intro H
    have hG := up H
    refine ⟨(hG.comp_measurable hres).congr hG2, ?_, fun K hK hKJ => ?_⟩
    · have hQ : ∀ᵐ t ∂((fieldR R1).prod g).map T, ∀ h : HField, Loc γ r h → restrictField V h = t → Pr γ w r E h := by
        refine ae_map_of_ae_comp _ hT ?_
        have hP : ∀ᵐ p ∂(fieldR R1).prod g, Pr γ w r E p.1 :=
          (Measure.quasiMeasurePreserving_fst (μ := fieldR R1) (ν := g)).ae H.ae
        filter_upwards [good12, hP] with p hp hPp h hh e
        rw [hTr] at e
        exact (hPp.shift hγ0 (hp p.2).1).local' ha (hp p.2).2 hh e
      rw [← hlaw] at hQ
      filter_upwards [ae_of_ae_map hres.aemeasurable hQ, good2] with h hh hg
      exact hh h hg.loc rfl
    · rw [keyK hG H.meas K hK]
      exact ENNReal.mul_lt_top (H.mean K hK hKJ) hIt.lt_top
  have downG : CountGood γ w (Ioo 0 r) E R2 → CountGood γ w (Ioo 0 r) E R1 := by
    intro H
    obtain ⟨hG, hm⟩ := down H
    refine ⟨hm, ?_, fun K hK hKJ => ?_⟩
    · have hQ : ∀ᵐ t ∂(fieldR R2).map (restrictField V),
          ∀ h : HField, Loc γ r h → restrictField V h = t → Pr γ w r E h := by
        refine ae_map_of_ae_comp _ hres ?_
        have hP : ∀ᵐ h ∂fieldR R2, Pr γ w r E h := H.ae
        filter_upwards [good2, hP] with h hh hPh h' hh' e
        exact hPh.local' ha hh.loc hh' e
      rw [hlaw] at hQ
      have hP : ∀ᵐ p ∂(fieldR R1).prod g, Pr γ w r E p.1 := by
        filter_upwards [ae_of_ae_map hT.aemeasurable hQ, good12] with p hp hg
        have h6 := hp (p.1 + cst p.2) (hg p.2).2 (hTr p).symm
        refine h6.shift (X := -p.2) hγ0 ?_
        rw [(hg p.2).1, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        rw [show γ / 2 * -p.2 + γ / 2 * p.2 = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_smul]
      exact (Measure.ae_ae_of_ae_prod hP).mono fun h hh => eventually_const.1 hh
    · have h7 := H.mean K hK hKJ
      rw [keyK hG hm K hK] at h7
      rcases ENNReal.mul_lt_top_iff.1 h7 with h8 | h8 | h8
      · exact h8.1
      · rw [h8]; exact ENNReal.zero_lt_top
      · exact absurd h8 hI0
  refine ⟨⟨upG, downG⟩, fun H φ hφ => keylam (up H) H.meas φ hφ⟩

end MoT.N14
