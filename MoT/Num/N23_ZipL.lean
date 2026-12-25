import MoT.Num.N23_ZipS
import MoT.Num.N23_ZipG
import MoT.Num.N23_ZipT
import MoT.S11C3O

/-! # `n23_zip`, the lengths: the point of the chord at quantum length `s` from both sides -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open QuantumZipper (FieldSample fwdMapInv sideImages scaleParam Qc rescale trace)
open QuantumZipper.LocLen
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

variable {γ s : ℝ} {Y : HField → FieldSample} {b : HField → ℝ} {V : Curve → ℝ≥0 → ℝ} {Φ : (ℝ≥0 → ℝ) → Curve}

theorem zip_lengths (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) :
    ∀ᵐ x ∂cutLaw γ 2 2, AtLength γ s x (zTime γ s Y b V x) := by
  have hγ0 : 0 < γ := hγ.1
  have := prob_cut hγ hD
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd (cutLaw γ 2 2) (adjLaw (γ ^ 2) 0 0) := by
    have := hD.prob
    have := prob_chord hγ
    rw [cutLaw_eq]
    exact Measure.quasiMeasurePreserving_snd
  obtain ⟨𝒢, h𝒢⟩ := MoT.S11C3.exists_good hγ (w := 2) (by nlinarith [hγ.1, hγ.2])
  have h𝒢full : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, c ∈ 𝒢 := by
    have := h𝒢.full
    rwa [sub_self] at this
  have hrules := (MoT.S11C3.first_cut_aux hγ (w := 2) (by nlinarith [hγ.1, hγ.2])).rules
  obtain ⟨B, hP, hdr⟩ := zip_sample hγ hD hC
  have hgood := pStarGoodOffAll_of_yMergeOffTip QuantumZipper.SWCore.yMergeOffTipStmt_holds
    (γ ^ 2) (cutLaw γ 2 2) (fun x => Y x.1) B hP
  filter_upwards [zip_time hγ hs hD hC, zip_scale_pos hγ hs hD hC, zip_bdry hγ hs hD hC, hrules,
    hsnd.ae (ae_chord hγ hC), hsnd.ae h𝒢full, hgood] with x htime hsp hbd hM hch hx𝒢 hg
  obtain ⟨hτ, hlen⟩ := htime
  obtain ⟨-, hW, hGd, hpar, heta⟩ := hch
  set W : ℝ → ℝ := fun r => V x.2 r.toNNReal with hWdef
  choose q hq using fun e => h𝒢.piece x.2 hx𝒢 e
  have hPq : PiecesOf x.2 q := hq
  have hMq := hM q hPq
  have hb := hD.pos x.1
  set τ := ztau γ s Y b V x with hτdef
  set T := b x.1 ^ 2 * τ with hTdef
  have hT : 0 < T := mul_pos (pow_pos hb 2) hτ
  have hTn : ((zTime γ s Y b V x : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT.le
  have hzW : zW b V x = fun r => W (b x.1 ^ 2 * r) / b x.1 := by
    funext r
    simp only [zW, hWdef]
    rw [Real.toNNReal_mul (sq_nonneg _)]
  have hunz : (capOf x.2).unzip (zTime γ s Y b V x) = fwdMapInv W T := by
    unfold IGBlueprint.Stage.unzip
    rw [hTn]
    congr 1
    funext r
    show (capOf x.2).W r.toNNReal = V x.2 r.toNNReal
    rw [hW]
  set sp := scaleParam γ (zU γ s Y b V x) with hspdef
  set k := b x.1 * sp with hkdef
  have hk : 0 < k := mul_pos hb hsp
  have hHeq : zH γ s Y b V x = chg γ hWin (mulChart (k : ℂ)) (chg γ hWin (fwdMapInv W T) x.1) := by
    unfold zH cutField
    rw [hunz]
  -- the side images at the two scales
  have halive : ∀ y : ℝ, y ≠ 0 → ∃ v, QuantumZipper.IsForwardSol W (y : ℂ) (b x.1 ^ 2 * τ) v :=
    fun y hy => QuantumZipper.Thm18Asm.G1ZA1a.real_alive_of_good hGd hT.le hy
  obtain ⟨l1, l2, hl1, hl2⟩ := QuantumZipper.F1.exists_tendsto_sideImages_of_alive hT.le halive
  have hO1 : (sideImages W T).1 = l1 := hl1.limUnder_eq
  have hO2 : (sideImages W T).2 = l2 := hl2.limUnder_eq
  have hZ1 : (sideImages (zW b V x) τ).1 = (sideImages W T).1 / b x.1 := by
    rw [hzW, hO1]; exact QuantumZipper.B3d.sideImages_fst_scale W hb hτ.le hl1
  have hZ2 : (sideImages (zW b V x) τ).2 = (sideImages W T).2 / b x.1 := by
    rw [hzW, hO2]; exact QuantumZipper.B3d.sideImages_snd_scale W hb hτ.le hl2
  -- the lengths of the rescaled field are those of the unzipped field
  have hgτ := hg τ hτ.le
  simp only [Real.sqrt_sq hγ0.le, hdr] at hgτ
  obtain ⟨hreg, ⟨ν, hν⟩, -⟩ := hgτ
  set O1 := (sideImages (zW b V x) τ).1 with hO1def
  set O2 := (sideImages (zW b V x) τ).2 with hO2def
  unfold unzipLengthsArc at hlen
  obtain ⟨hlen1, hlen2⟩ := Prod.ext_iff.1 hlen
  dsimp only at hlen1 hlen2
  rw [← hO1def] at hlen1
  rw [← hO2def] at hlen2
  have hU : QuantumZipper.unzippedField γ (Y x.1, zW b V x) τ = zU γ s Y b V x := rfl
  rw [hU] at hreg hν hlen1 hlen2
  have hsign : O1 ≤ 0 ∧ 0 ≤ O2 := by
    have hzc : Continuous (zW b V x) := by
      have := hGd.1
      rw [hzW]; fun_prop
    have hz0 : zW b V x 0 = 0 := by
      rw [hzW]; simp [hGd.2.1]
    exact ⟨sideImages_fst_nonpos_of_cont hzc hz0 hτ.le, sideImages_snd_nonneg_of_cont hzc hz0 hτ.le⟩
  have hsc : ∀ p r : ℝ, (Ioo (sp * p) (sp * r) ⊆ (QuantumZipper.LocLen.offSet (zW b V x) τ)ᶜ) →
      arcLen γ (zW' γ s Y b V x) p r = arcLen γ (zU γ s Y b V x) (sp * p) (sp * r) := by
    intro p r hpr
    unfold zW'
    rw [arcLen_rescale_of_hasBdryLimitOn hreg hγ0 hsp hν hpr]
    exact (arcLen_eq_of_hasBdryLimitOn hreg hν hpr).symm
  have hcL : 0 < MoT.S10.cL γ := Real.exp_pos _
  have hval : ENNReal.ofReal (MoT.S10.cL γ) * ENNReal.ofReal (s / MoT.S10.cL γ) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_mul hcL.le, mul_div_cancel₀ _ hcL.ne']
  refine ⟨q, hPq, hMq, fun e => ?_⟩
  obtain ⟨r, hr, hrun, hlenr⟩ := piece_cut hγ hGd hpar hPq hMq e hT
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hlenr _ k hk hbd.1 hHeq]
    have e1 : (sideImages W T).1 / k = O1 / sp := by rw [hZ1, hkdef, div_div]
    have e2 : (sideImages W T).2 / k = O2 / sp := by rw [hZ2, hkdef, div_div]
    have hsp0 : sp ≠ 0 := hsp.ne'
    cases e with
    | left =>
      show qLen γ (zH γ s Y b V x) (Ioo ((sideImages W T).1 / k) 0) = _
      rw [e1, hbd.2 _ _ (Or.inl le_rfl), hsc, mul_div_cancel₀ _ hsp0, mul_zero, hlen1, hval]
      rw [mul_div_cancel₀ _ hsp0, mul_zero]
      exact (QuantumZipper.LocLen.Ioo_left_disjoint_offSet _ _ hsign.2).subset_compl_right
    | right =>
      show qLen γ (zH γ s Y b V x) (Ioo 0 ((sideImages W T).2 / k)) = _
      rw [e2, hbd.2 _ _ (Or.inr le_rfl), hsc, mul_div_cancel₀ _ hsp0, mul_zero, hlen2, hval]
      rw [mul_div_cancel₀ _ hsp0, mul_zero]
      exact (QuantumZipper.LocLen.Ioo_right_disjoint_offSet _ _ hsign.1).subset_compl_right
  · have h9 : (capOf x.2).η (zTime γ s Y b V x) = trace W T := by rw [heta, hTn]
    rw [h9]
    exact hrun

end MoT.N23.Zip
