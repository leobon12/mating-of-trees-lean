import MoT.S24N6CH
import MoT.S24N6CK
import MoT.S24N6CM
import MoT.S24BRA

/-!
# 24.N6b1: the law of the tagged bead

Text 34-potential 296-325. Main theorem: `tagged_bead`.
`law_data`: before the normalization the law of ((bead with filling, mark), (chain before, chain after)) is the product `alp ⊗ (kap ⊗ kap)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24 MoT.POIA MoT.Pf.S24_N6a MoT.Pf.S27_G1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Set ℝ≥0}
  {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {r : Ω → Lst}

/-- The weight `e^{-X} Y` on (sample, time, uniform variable). -/
def wtq (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : (Ω × ℝ≥0) × ℝ) : ℝ≥0∞ := Lev.tilt 0 (Z q.1.2 q.1.1)

section Law

variable {r' : Ω → Lst} {N : Set Ω} (H : Std γ P F Z ℓ r r' N)
include H

omit [IsProbabilityMeasure P] in
theorem rate_fin (n : Measure (Dec hWin 1)) [SigmaFinite n] (hN : IsPoisson (fun x => pts (r x)) (leb.prod n) P) : tiltRate n (leftLen γ) ≠ ⊤ := by
  refine rate_ne_top γ n hN ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 H.null] with ω hω
  have L := H.lists ω hω
  have m1 : Measurable fun p : ℝ≥0 × Dec hWin 1 => (leftLen γ p.2 : ℝ≥0∞) := ((measurable_leftLen γ).comp measurable_snd).coe_nnreal_ennreal
  rw [lintegral_pts (fun n hn => (L.label n hn).1) 1 m1]
  refine lt_of_le_of_lt ?_ (tot_ne_top L 1 .left).lt_top
  refine (ENNReal.tsum_le_tsum fun n => ?_).trans (below_le_upto _)
  by_cases h : inPre (r ω) ((1 : ℝ≥0) : ℝ) n
  · rw [ite_eq_left h, ite_eq_left (show occ (r ω) n ∧ lab (r ω) n < ((1 : ℝ≥0) : ℝ) from h)]; exact ENNReal.coe_toNNReal_le_self
  · rw [ite_eq_right h]; exact zero_le

/-- **The law of the data, not normalized.** -/
theorem law_data (n : Measure (Dec hWin 1)) [SigmaFinite n] (hN : IsPoisson (fun x => pts (r x)) (leb.prod n) P)
    {κ : Kernel HField ℝ} [IsSFiniteKernel κ] (hκ : ∀ h, κ h = bankLen γ h .right) :
    (((recPot P ℓ).prod uni).withDensity (wtq Z)).map (data γ ℓ Z r) =
      (alp γ n κ).prod ((kap γ n (tiltRate n (leftLen γ))).prod (kap γ n (tiltRate n (leftLen γ)))) := by
  have hac := withDensity_absolutelyContinuous ((recPot P ℓ).prod uni) (wtq Z)
  ext A hA
  have hG : Measurable (A.indicator (1 : Val → ℝ≥0∞)) := measurable_one.indicator hA
  have hP := chain_prefix_tilt n (leftLen γ) (measurable_leftLen γ) (rate_fin H n hN) hN (poisson_Pt γ n) (poisson_Pt γ n) (Fun κ (A.indicator 1)) (measurable_Fun κ hG)
  have mG : AEMeasurable (fun q => A.indicator (1 : Val → ℝ≥0∞) (data γ ℓ Z r q)) ((recPot P ℓ).prod uni) := hG.comp_aemeasurable H.aem_data
  have mW : AEMeasurable (wtq Z) ((recPot P ℓ).prod uni) := H.aem_tilt
  rw [← lintegral_indicator_one hA, lintegral_map' hG.aemeasurable (H.aem_data.mono_ac hac), lintegral_withDensity_eq_lintegral_mul₀ mW mG]
  exact ((H.tag_integral hκ hG).trans hP).trans ((prefix_integral γ n κ _ hG).trans (lintegral_indicator_one hA))

theorem aem_tilt₀ : AEMeasurable (fun q : Ω × ℝ≥0 => Lev.tilt 0 (Z q.2 q.1)) (recPot P ℓ) := by
  have hs : SFinite (recPot P ℓ) := by unfold recPot; infer_instance
  obtain ⟨g, hg, h⟩ := H.aem_tilt
  have h1 := (Measure.measurePreserving_swap (μ := uni) (ν := recPot P ℓ)).quasiMeasurePreserving.ae h
  obtain ⟨u, hu⟩ := (Measure.ae_ae_of_ae_prod h1).exists
  exact ⟨fun q => g (q, u), hg.comp (measurable_id.prodMk measurable_const), hu⟩

/-- `ℙ°` with the uniform variable is a multiple of the weighted measure. -/
theorem tagExp_eq : tagExp P ℓ Z = ((recPot P ℓ).withDensity (fun q => Lev.tilt 0 (Z q.2 q.1)) univ)⁻¹ • ((recPot P ℓ).prod uni).withDensity (wtq Z) := by
  have hs : SFinite (recPot P ℓ) := by unfold recPot; infer_instance
  rw [tagExp, tagLaw, Measure.prod_smul_left]
  congr 1
  exact prod_withDensity_left₀ (aem_tilt₀ H)

theorem tagExp_ac : tagExp P ℓ Z ≪ (recPot P ℓ).prod uni := by
  rw [tagExp_eq H]
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

/-- **Lemma 24.3, first half**, from the null set and the total mass one. -/
theorem tagLaw_of (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) (hprob : IsProbabilityMeasure (tagLaw P ℓ Z)) {C : ℝ} (hC : 0 < C)
    (hN : IsPoisson (fun x => pointMeasure (r x)) ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal C • beadFill γ)) P) : TagLaw γ P ℓ Z r := by
  have hsf := sigmaFinite_inten hγ hthin C
  obtain ⟨κ, hκs, hκ⟩ := exists_bankKer γ
  set n := ENNReal.ofReal C • beadFill γ with hn
  have hN' := isPoisson_pts (n := n) hN
  set Φ := tiltRate n (leftLen γ) with hΦ
  have hp : IsProbabilityMeasure (tagExp P ℓ Z) := by
    show IsProbabilityMeasure ((tagLaw P ℓ Z).prod uni); infer_instance
  have hac := tagExp_ac H
  have hm : AEMeasurable (data γ ℓ Z r) (tagExp P ℓ Z) := H.aem_data.mono_ac hac
  have hlaw : (tagExp P ℓ Z).map (data γ ℓ Z r) = ((recPot P ℓ).withDensity (fun q => Lev.tilt 0 (Z q.2 q.1)) univ)⁻¹ •
      (alp γ n κ).prod ((kap γ n Φ).prod (kap γ n Φ)) := by
    have hd : AEMeasurable (data γ ℓ Z r) (((recPot P ℓ).prod uni).withDensity (wtq Z)) := H.aem_data.mono_ac (withDensity_absolutelyContinuous _ _)
    rw [tagExp_eq H, Measure.map_smul (hf := hd), law_data H n hN' hκ]
  have hsα : SFinite (alp γ n κ) := by unfold alp; infer_instance
  have S := split (X := fun q => (tagEntry ℓ Z r q, tagPos γ ℓ Z r q)) (Y := chainPre ℓ Z r) (Y' := chainPost ℓ Z r) hm hlaw
  have mX : AEMeasurable (fun q => (tagEntry ℓ Z r q, tagPos γ ℓ Z r q)) (tagExp P ℓ Z) := measurable_fst.comp_aemeasurable hm
  have mPre : AEMeasurable (chainPre ℓ Z r) (tagExp P ℓ Z) := measurable_snd.fst.comp_aemeasurable hm
  have mPost : AEMeasurable (chainPost ℓ Z r) (tagExp P ℓ Z) := measurable_snd.snd.comp_aemeasurable hm
  have htag := hac.ae_le H.ae_tag
  refine ⟨hprob, ?_, ⟨measurable_fillLast.comp_aemeasurable mX, ?_⟩, mPre, mPost, S.apart, S.indep, S.lawY.trans S.lawY'.symm, ?_⟩
  · filter_upwards [htag] with q hq
    obtain ⟨hω, hT, m, hh⟩ := hq
    have hh' : ((r q.1.1, clk ℓ N q.1), q.2) ∈ hit γ m := by rw [H.eq _ hω]; exact hh
    exact inside_of_hit (H.clock _ hω) (H.lists _ hω) hT hh'
  · have h1 : (tagExp P ℓ Z).map (fun q => fillLast (tagEntry ℓ Z r q, tagPos γ ℓ Z r q)) =
        ((tagExp P ℓ Z).map fun q => (tagEntry ℓ Z r q, tagPos γ ℓ Z r q)).map fillLast :=
      (AEMeasurable.map_map_of_aemeasurable measurable_fillLast.aemeasurable mX).symm
    exact h1.trans (by rw [S.lawX]; exact normalize_alp hC hκ)
  · have hle : ∀ᵐ q ∂tagExp P ℓ Z, ENNReal.ofReal (bankY Z q.1 - tagY ℓ Z q) ≤ rightLen γ (chainPre ℓ Z r q) + rightLen γ (chainPost ℓ Z r q) := by
      filter_upwards [htag] with q hq
      obtain ⟨hω, hT, m, hh⟩ := hq
      have L := H.lists _ hω
      have hh' : ((r q.1.1, clk ℓ N q.1), q.2) ∈ hit γ m := by rw [H.eq _ hω]; exact hh
      obtain ⟨h1, T⟩ := tagLab_eq L hT hh'
      have e := data_eq (H.clock _ hω) L hT hh'
      have e1 : chainPre ℓ Z r q = part (r q.1.1) 0 (lab (r q.1.1) m) := congrArg (fun v : Val => v.2.1) e
      have e2 : chainPost ℓ Z r q = part (r q.1.1) (lab (r q.1.1) m) (clk ℓ N q.1) := congrArg (fun v : Val => v.2.2) e
      have e3 : bankY Z q.1 = (tot γ .right (r q.1.1) (clk ℓ N q.1)).toReal := by
        rw [tot_toReal L _ .right, ← hT]; rfl
      have h1' : tagLab ℓ Z q = (lab (r q.1.1) m).toNNReal := h1
      have e4 : tagY ℓ Z q = (len γ .right (r q.1.1) m).toReal := by
        have t1 := T.start
        have t2 := T.stop
        simp only [tagY, tagOpen, tagClose, h1']
        simp only [path] at t1 t2 ⊢
        linarith
      rw [e1, e2, e3, e4]
      exact rest_len (lab_inj L) (fun n hn => (L.label n hn).1) hh'.2.2.1 hh'.1 (len_ne_top L hh'.1 .right)
    have hM : ∫⁻ b, bankTotal γ b.1 .right ∂tn γ n ≠ ⊤ := by
      have h1 : alp γ n κ univ = ∫⁻ b, bankTotal γ b.1 .right ∂tn γ n := by
        rw [alp, Measure.compProd_apply .univ]
        refine lintegral_congr fun b => ?_
        rw [preimage_univ, Kernel.comap_apply, hκ]; rfl
      exact h1 ▸ S.a.2
    have hK := mean_kap γ n (rate_fin H n hN') S.k.2 hM
    have hI : ∀ {Y : (Ω × ℝ≥0) × ℝ → Measure (ℝ × Dec hWin 1)}, AEMeasurable Y (tagExp P ℓ Z) → (tagExp P ℓ Z).map Y = IGBlueprint.normalize (kap γ n Φ) →
        ∫⁻ q, rightLen γ (Y q) ∂tagExp P ℓ Z < ⊤ := fun {Y} hY h => by
      rw [← lintegral_map' (measurable_rightLen γ).aemeasurable hY, h, IGBlueprint.normalize, lintegral_smul_measure, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 S.k.1)) hK
    refine (lintegral_mono_ae hle).trans_lt ?_
    have mR : AEMeasurable (fun q => rightLen γ (chainPre ℓ Z r q)) (tagExp P ℓ Z) := (measurable_rightLen γ).comp_aemeasurable mPre
    rw [lintegral_add_left' mR]
    exact ENNReal.add_lt_top.2 ⟨hI mPre S.lawY, hI mPost S.lawY'⟩

end Law

/-- 24.N6b1 with what it needs of 24.N4b as hypotheses: `Y > 0` almost everywhere, and `ℙ°` is a probability measure. -/
theorem tagged_bead_of (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ} (hℓ : IsLocalTime 𝓕 F Z β ℓ P) (hr : AEMeasurable r P)
    (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x)) (hY : ∀ᵐ q ∂recPot P ℓ, 0 < bankY Z q) (hprob : IsProbabilityMeasure (tagLaw P ℓ Z)) {C : ℝ} (hC : 0 < C)
    (hN : IsPoisson (fun x => pointMeasure (r x)) ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal C • beadFill γ)) P) : TagLaw γ P ℓ Z r := by
  obtain ⟨r', N, H⟩ := exists_std hℓ hr hL hY
  exact tagLaw_of H hγ hthin hprob hC hN

/-- **24.N6b1, the law of the tagged bead** (Lemma 24.3, first half). -/
theorem tagged_bead : ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1)
    {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P)
    {r : Ω → RawChain (Dec hWin 1)} (hr : AEMeasurable r P) (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x)) {C : ℝ} (hC : 0 < C)
    (hN : IsPoisson (fun x => pointMeasure (r x)) ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal C • beadFill γ)) P),
    TagLaw γ P ℓ Z r := by
  intro Ω _ γ hγ hthin P _ σ ρ hσ hρ Z hZ 𝓕 h𝓕 β hβ ℓ hℓ r hr hL C hC hN
  obtain ⟨h1, -, h2, -, -⟩ := MoT.S24BRA.n24_N4b hσ hρ hZ h𝓕 hβ hℓ
  exact tagged_bead_of hγ hthin hℓ hr hL (h1.mono fun _ h => h.2) h2 hC hN

end MoT.S24N6C
