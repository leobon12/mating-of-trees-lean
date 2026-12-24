import MoT.S27UCDef
import MoT.S27UCC

/-!
# 27.U3a, part P: the mean over the fillings when wedge and chords are fixed

`model_mean`: under the conditional law of the auxiliary fields the fillings are independent rooted fillings, so the mean of `e^{-B(F)}` is
`e^{-∑ F̂}` over the list of disks, and `F̂` (`hat`) uses only label, side and disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev MoT.Sfc MoT.Sk25 MoT.Sk26 MoT.POIA

variable {γ : ℝ}

/-- A curve in another chart, measurably. -/
theorem measurable_mapc (e : Sph ≃ₜ Sph) : Measurable fun c : Curve => c.map e := N61_1.measurable_cmap e.continuous

/-- The mean of a function of a rooted filling is the same in the chart of the medians. -/
theorem fill_med (hK : narrow (bigK γ)) (s : Side) (g : HField) {f : Curve → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f ((rootFill (bigK γ) s u).map (med γ g).symm) ∂s.rootLaw (bigK γ) = ∫⁻ u, f (rootFill (bigK γ) s u) ∂s.rootLaw (bigK γ) := by
  unfold med
  split_ifs with h
  · exact fill_aff hK s _ h hf
  · refine lintegral_congr fun u => congrArg f ?_
    exact N15_8Fin.map_ident _ fun _ => rfl

theorem measurable_hat (hK : narrow (bigK γ)) {T : HField × Curve → TDisk} (hT : Measurable T) {F : ℝ≥0 × TDisk → ℝ≥0∞} (hF : Measurable F) (s : Side) :
    Measurable (hat (γ := γ) T F s) := by
  have := prob_root hK s
  have h1 : Measurable fun p : (ℝ≥0 × RDisk γ) × HField => nexp (F (p.1.1, T (nfm γ p.1.2, rootFill (bigK γ) s p.2))) :=
    measurable_nexp.comp (hF.comp (measurable_fst.fst.prodMk (hT.comp (((measurable_nfm γ).comp measurable_fst.snd).prodMk
      ((measurable_fill hK s).comp measurable_snd)))))
  exact measurable_nlog.comp h1.lintegral_prod_right'

/-- **The mean over the fillings.** -/
theorem model_mean (hK : narrow (bigK γ)) {z : SeedList} {R : ℕ → Curve → Side × SphereMap} {w : RawChain HField × (ℕ → Curve)}
    {L : Measure (RawChain HField × (ℕ → HField))} (hL : KernelBySide γ z w.2 L)
    (hs : ∀ᵐ q ∂L, ∀ n i, (modelComp γ q n (z i)).side = (R i (w.2 n)).1) (A : (s : Side) → Forest γ s)
    {T : HField × Curve → TDisk} (hT : Measurable T) {F : ℝ≥0 × TDisk → ℝ≥0∞} (hF : Measurable F)
    (hh : ∀ s, Measurable (hat (γ := γ) T F s)) :
    AEMeasurable (fun q => nexp (∫⁻ e, F e ∂listB z T A R w fun i => (modelComp γ q i.1 (z i.2)).unsigned)) L ∧
    ∫⁻ q, nexp (∫⁻ e, F e ∂listB z T A R w fun i => (modelComp γ q i.1 (z i.2)).unsigned) ∂L =
      nexp (∫⁻ d, hat T F .left d ∂listM z A R w .left + ∫⁻ d, hat T F .right d ∂listM z A R w .right) := by
  obtain ⟨s, h1, h2, h3⟩ := hL
  have hP : IsProbabilityMeasure L := by
    have := prob_root hK (s 0 0)
    exact (Measure.isProbabilityMeasure_map_iff (h2 0 0).1).1 ((h2 0 0).2 ▸ this)
  have hside : ∀ i : ℕ × ℕ, sideAt R w i = s i.1 i.2 := fun i => by
    obtain ⟨q, a, b⟩ := (h1.and hs).exists
    exact (b i.1 i.2).symm.trans (a i.1 i.2).1
  -- the fields of the components
  let V : Idx z w → RawChain HField × (ℕ → HField) → HField := fun i q => (modelComp γ q i.1.1 (z i.1.2)).unsigned
  have hV : ∀ i, HasLawOn L (V i) ((sideAt R w i.1).rootLaw (bigK γ)) := fun i => by rw [hside]; exact h2 i.1.1 i.1.2
  have hinj : Function.Injective fun i : Idx z w => (i.1.1, (w.2 i.1.1).offCell (z i.1.2)) := by
    rintro ⟨⟨n, k⟩, hn, hk⟩ ⟨⟨n', k'⟩, hn', hk'⟩ he
    obtain ⟨rfl, he⟩ := Prod.ext_iff.1 he
    rcases lt_trichotomy k k' with h | rfl | h
    · exact absurd he (hk' k h)
    · rfl
    · exact absurd he.symm (hk k' h)
  have hind : iIndepFun V L := by
    refine iIndepFun_iff_finset.2 fun S => ?_
    have h4 := h3 S.card (fun j => (S.equivFin.symm j).1.1) (hinj.comp (Subtype.val_injective.comp S.equivFin.symm.injective))
    have h5 := h4.precomp S.equivFin.injective
    refine h5.congr fun i => ae_of_all _ fun q => ?_
    simp only [Equiv.symm_apply_apply]; rfl
  -- one component
  let φ : Idx z w → HField → ℝ≥0∞ := fun i u => F (atomB T A R w i.1 u)
  have hcm : ∀ i : ℕ × ℕ, Measurable fun c : Curve => nexp (F (lbl A (sideAt R w i) (RDisk.mk γ (diskF γ R w i)), T (nfm γ (RDisk.mk γ (diskF γ R w i)), c))) :=
    fun i => measurable_nexp.comp (hF.comp (measurable_const.prodMk (hT.comp (measurable_const.prodMk measurable_id))))
  have hφ : ∀ i, Measurable (φ i) := fun i =>
    hF.comp (measurable_const.prodMk (hT.comp (measurable_const.prodMk ((measurable_mapc _).comp (measurable_fill hK _)))))
  have h6 := prod_nexp (fun i => (hV i).1) hind hφ
  have h7 : ∀ i : Idx z w, nlog (∫⁻ q, nexp (φ i (V i q)) ∂L) =
      hat T F (sideAt R w i.1) (lbl A (sideAt R w i.1) (RDisk.mk γ (diskF γ R w i.1)), RDisk.mk γ (diskF γ R w i.1)) := fun i => by
    unfold hat
    rw [← lintegral_map' (f := fun u => nexp (φ i u)) (measurable_nexp.comp (hφ i)).aemeasurable (hV i).1, (hV i).2]
    exact congrArg nlog (fill_med hK _ _ (hcm i.1))
  have e1 : ∀ q, ∫⁻ e, F e ∂listB z T A R w (fun i => (modelComp γ q i.1 (z i.2)).unsigned) = ∑' i, φ i (V i q) := fun q => by
    unfold listB
    rw [lintegral_sum_measure]
    exact tsum_congr fun i => lintegral_dirac' _ hF
  have e2 : ∀ t, ∫⁻ d, hat T F t d ∂listM z A R w t = ∑' i : ℕ × ℕ, {i | i ∈ Idx z w ∧ sideAt R w i = t}.indicator
      (fun i => hat T F (sideAt R w i) (lbl A (sideAt R w i) (RDisk.mk γ (diskF γ R w i)), RDisk.mk γ (diskF γ R w i))) i := fun t => by
    unfold listM
    rw [lintegral_sum_measure, ← tsum_subtype]
    refine tsum_congr fun i => ?_
    rw [lintegral_dirac' _ (hh t)]
    obtain ⟨i, hi, rfl⟩ := i
    rfl
  simp_rw [e1]
  refine ⟨measurable_nexp.comp_aemeasurable (AEMeasurable.tsum fun i => (hφ i).comp_aemeasurable (hV i).1), ?_⟩
  rw [h6]
  congr 1
  simp_rw [h7]
  rw [e2, e2, ← ENNReal.tsum_add,
    tsum_subtype (Idx z w) fun i => hat T F (sideAt R w i) (lbl A (sideAt R w i) (RDisk.mk γ (diskF γ R w i)), RDisk.mk γ (diskF γ R w i))]
  refine tsum_congr fun i => ?_
  by_cases hi : i ∈ Idx z w
  · rw [indicator_of_mem hi]
    rcases hsd : sideAt R w i with _ | _
    · rw [indicator_of_mem (show i ∈ {i | i ∈ Idx z w ∧ sideAt R w i = .left} from ⟨hi, hsd⟩),
        indicator_of_notMem (show i ∉ {i | i ∈ Idx z w ∧ sideAt R w i = .right} from fun h => by have := h.2; rw [hsd] at this; cases this), add_zero, hsd]
    · rw [indicator_of_mem (show i ∈ {i | i ∈ Idx z w ∧ sideAt R w i = .right} from ⟨hi, hsd⟩),
        indicator_of_notMem (show i ∉ {i | i ∈ Idx z w ∧ sideAt R w i = .left} from fun h => by have := h.2; rw [hsd] at this; cases this), zero_add, hsd]
  · rw [indicator_of_notMem hi, indicator_of_notMem fun h => hi h.1, indicator_of_notMem fun h => hi h.1, add_zero]

end MoT.S27UC
