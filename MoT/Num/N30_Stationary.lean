import MoT.Num.N30_Reverse

/-!
# The shifted pair at a fixed time has the law of the pair

`smp γ (w, G) = (G + b log|·|, chord of √K w)` has the law `pairLaw`. There the shifted pair is the pinned field after the cut with the chord of the increments,
and the two parts are independent. So `θ_t` preserves `pairLaw` for every `t > 0` (`theta_law`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S03F1 MoT.S29N0

variable {γ : ℝ} {ρ : ℂ → ℝ}

/-- The space of the samples `(w, G)`. -/
abbrev base (ρ : ℂ → ℝ) : Measure (HalfPath × HField) := Lev.wiener.prod (pinnedField ρ)

instance : IsProbabilityMeasure (pinnedField ρ) := by unfold pinnedField; infer_instance

/-- The sample. -/
def smp (γ : ℝ) (p : HalfPath × HField) : HField × Curve := (p.2 + lg γ, crv (scl (Zip.ctr γ) p.1))

theorem measurable_addlg (γ : ℝ) : Measurable fun g : HField => g + lg γ := Lib.N2_3R.measurable_fld_iff.2 fun φ =>
  (Lib.N25_2.measurable_eval φ).add_const _

theorem measurable_smp (γ : ℝ) : Measurable (smp γ) :=
  ((measurable_addlg γ).comp measurable_snd).prodMk ((measurable_crv.comp (measurable_scl _)).comp measurable_fst)

theorem smp_law (hγ : Zip.Range γ) (ρ : ℂ → ℝ) : (base ρ).map (smp γ) = pairLaw γ ρ := by
  have h1 := (chord_law (Zip.ctr_range hγ).1).2
  have hc : Measurable fun w : HalfPath => crv (scl (Zip.ctr γ) w) := measurable_crv.comp (measurable_scl _)
  unfold pairLaw
  rw [h1, show lawH γ ρ = (pinnedField ρ).map (fun g => g + lg γ) from rfl, Measure.map_prod_map _ _ (measurable_addlg γ) hc]
  have h3 : base ρ = ((pinnedField ρ).prod Lev.wiener).map Prod.swap := Measure.prod_swap.symm
  rw [h3, Measure.map_map (measurable_smp γ) measurable_swap]
  rfl

/-- Subtracting the average against `ρ`. -/
def pn (ρ : ℂ → ℝ) (h : HField) : HField := shift h (-(h (rhoT ρ)))

theorem measurable_pn (ρ : ℂ → ℝ) : Measurable (pn ρ) := Lib.N2_3R.measurable_fld_iff.2 fun φ => by
  unfold pn; simp only [Lib.N21_2Fin.shift_apply]
  exact (Lib.N25_2.measurable_eval φ).add ((Lib.N25_2.measurable_eval _).neg.mul_const _)

/-- `θ_t` of the sample. -/
def tsmp (γ : ℝ) (ρ : ℂ → ℝ) (t : ℝ≥0) (p : HalfPath × HField) : HField × Curve :=
  (pn ρ (Jf γ t p) + lg γ, crv (scl (Zip.ctr γ) (S04L1.incr t p.1)))

theorem lg_loc (γ : ℝ) : LocallyIntegrableOn (fun z : ℂ => bN γ * Real.log ‖z‖) (points hWin) :=
  (S04L4.loc_log.smul (bN γ)).locallyIntegrableOn _

theorem shift_add (h k : HField) (c : ℝ) : shift (h + k) c = shift h c + k := by unfold shift; abel

theorem theta_smp (hγ : Zip.Range γ) (hρ : IsSigma ρ) (t : ℝ≥0) {p : HalfPath × HField} (h0 : p.1 0 = 0) (hD : scl (Zip.ctr γ) p.1 ∈ Dr) :
    theta γ ρ t (smp γ p) = tsmp γ ρ t p := by
  obtain ⟨w, G⟩ := p
  have h := drives_crv hD
  have hc := Zip.capOf_spec ⟨_, h⟩
  have hW : ∀ u, (Zip.capOf (crv (scl (Zip.ctr γ) w))).W u = Real.sqrt (Zip.ctr γ) * w u := fun u => by
    rw [(hc.unique h 0).2.1]; rfl
  have h1 := Jf_eq hγ hc hW h0 t G
  refine Prod.ext ?_ ?_
  · show shift (Zip.cutField γ (G + lg γ) (Zip.capOf (crv (scl (Zip.ctr γ) w))) t) (-capC γ ρ (G + lg γ, crv (scl (Zip.ctr γ) w)) t) = _
    have h2 : capC γ ρ (G + lg γ, crv (scl (Zip.ctr γ) w)) t = Jf γ t (w, G) (rhoT ρ) := by
      show Zip.cutField γ (G + lg γ) (Zip.capOf (crv (scl (Zip.ctr γ) w))) t (rhoT ρ) - _ = _
      rw [h1]
      show Jf γ t (w, G) (rhoT ρ) + lg γ (rhoT ρ) - _ = _
      have h3 : lg γ (rhoT ρ) = bN γ * ∫ z, Real.log ‖z‖ * ρ z := by
        unfold lg
        rw [Lib.N25_2.regular_apply (lg_loc γ), ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only; rw [rhoT_apply hρ]; ring
      rw [h3]; ring
    rw [h1, h2, shift_add]; rfl
  · have e : S04L1.incr t (scl (Zip.ctr γ) w) = scl (Zip.ctr γ) (S04L1.incr t w) := by
      ext u
      show Real.sqrt _ * w (t + u) - Real.sqrt _ * w t = Real.sqrt _ * (w (t + u) - w t)
      ring
    show (Zip.capOf (crv (scl (Zip.ctr γ) w))).liftedFuture t = crv (scl (Zip.ctr γ) (S04L1.incr t w))
    rw [← e]; exact (crv_cut hD t).2

/-- The past with the field, and the increments, are independent. -/
theorem indep_base (t : ℝ≥0) : IndepFun (fun p : HalfPath × HField => (S04L1.stopPath t p.1, p.2)) (fun p => S04L1.incr t p.1) (base ρ) := by
  have h1 := S04L1.indepFun_incr t
  have hm1 := S04L1.measurable_stopPath t
  have hm2 := S04L1.measurable_incr t
  have hu : Measurable fun p : HalfPath × HField => (S04L1.stopPath t p.1, p.2) := (hm1.comp measurable_fst).prodMk measurable_snd
  have hv : Measurable fun p : HalfPath × HField => S04L1.incr t p.1 := hm2.comp measurable_fst
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have h2 : base ρ ((fun p : HalfPath × HField => S04L1.incr t p.1) ⁻¹' B) = Lev.wiener (S04L1.incr t ⁻¹' B) :=
    (measurePreserving_fst (μ := Lev.wiener) (ν := pinnedField ρ)).measure_preimage (hm2 hB).nullMeasurableSet
  rw [h2, Measure.prod_apply_symm ((hu hA).inter (hv hB)), Measure.prod_apply_symm (hu hA), ← lintegral_mul_const _ (measurable_measure_prodMk_right (hu hA))]
  refine lintegral_congr fun G => ?_
  exact h1.measure_inter_preimage_eq_mul ((fun w => (w, G)) ⁻¹' A) B (measurable_prodMk_right hA) hB

theorem ae_smp (hγ : Zip.Range γ) (ρ : ℂ → ℝ) : ∀ᵐ p ∂base ρ, p.1 0 = 0 ∧ scl (Zip.ctr γ) p.1 ∈ Dr := by
  have h1 := Measure.quasiMeasurePreserving_fst (μ := Lev.wiener) (ν := pinnedField ρ)
  filter_upwards [h1.ae S04L1.ae_wiener_zero, h1.ae (chord_law (Zip.ctr_range hγ).1).1] with p h2 h3 using ⟨h2, h3⟩

/-- **`θ_t` of the sample has the law `pairLaw`.** -/
theorem tsmp_law (hγ : Zip.Range γ) (hρ : IsSigma ρ) {t : ℝ≥0} (ht : 0 < t) : (base ρ).map (tsmp γ ρ t) = pairLaw γ ρ := by
  have h1 := Jf_free hγ hρ ht
  obtain ⟨-, h2⟩ := pinned_law hρ h1
  have hc : Measurable fun w : HalfPath => crv (scl (Zip.ctr γ) w) := measurable_crv.comp (measurable_scl _)
  have hA : Measurable fun p : HalfPath × HField => pn ρ (Jf γ t p) + lg γ := (measurable_addlg γ).comp ((measurable_pn ρ).comp (measurable_Jf hγ t))
  have hi : IndepFun (fun p : HalfPath × HField => pn ρ (Jf γ t p) + lg γ) (fun p => crv (scl (Zip.ctr γ) (S04L1.incr t p.1))) (base ρ) := by
    have h3 := (indep_base (ρ := ρ) t).comp hA hc
    refine h3.congr (ae_of_all _ fun p => ?_) (ae_of_all _ fun p => rfl)
    show pn ρ (Jf γ t (S04L1.stopPath t p.1, p.2)) + lg γ = _
    rw [Jf_stop]
  have h4 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable
    (hc.comp ((S04L1.measurable_incr t).comp measurable_fst)).aemeasurable).1 hi
  refine h4.trans ?_
  unfold pairLaw
  congr 1
  · have h5 : (base ρ).map (fun p => pn ρ (Jf γ t p) + lg γ) = ((base ρ).map fun p => pn ρ (Jf γ t p)).map fun g => g + lg γ :=
      (Measure.map_map (measurable_addlg γ) ((measurable_pn ρ).comp (measurable_Jf hγ t))).symm
    rw [h5, show (base ρ).map (fun p => pn ρ (Jf γ t p)) = pinnedField ρ from h2]; rfl
  · have h5 : (base ρ).map (fun p : HalfPath × HField => S04L1.incr t p.1) = Lev.wiener := by
      have : (fun p : HalfPath × HField => S04L1.incr t p.1) = S04L1.incr t ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map (S04L1.measurable_incr t) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, S04L1.map_incr]
    rw [(chord_law (Zip.ctr_range hγ).1).2]
    refine (Measure.map_map hc ((S04L1.measurable_incr t).comp measurable_fst)).symm.trans ?_
    exact congrArg _ h5

/-- **Stationarity.** -/
theorem theta_law (hγ : Zip.Range γ) (hρ : IsSigma ρ) {t : ℝ≥0} (ht : 0 < t) :
    AEMeasurable (theta γ ρ t) (pairLaw γ ρ) ∧ (pairLaw γ ρ).map (theta γ ρ t) = pairLaw γ ρ := by
  have h1 : ∀ᵐ p ∂base ρ, theta γ ρ t (smp γ p) = tsmp γ ρ t p := (ae_smp hγ ρ).mono fun p hp => theta_smp hγ hρ t hp.1 hp.2
  have hd : ∀ᵐ x ∂pairLaw γ ρ, x.2 ∈ Chords := by
    rw [← smp_law hγ ρ]
    refine (ae_map_iff (measurable_smp γ).aemeasurable (measurable_snd measurableSet_chords)).2 ((ae_smp hγ ρ).mono fun p hp => ?_)
    exact ⟨_, drives_crv hp.2⟩
  have hm : AEMeasurable (theta γ ρ t) (pairLaw γ ρ) := by
    have h2 : AEMeasurable (fun x => Zip.cutAt γ x t) (pairLaw γ ρ) := aemeas_cut γ aemeasurable_id aemeasurable_const hd
    have h3 : Measurable fun y : HField × Curve => (shift y.1 (-(y.1 (rhoT ρ) - bN γ * ∫ z, Real.log ‖z‖ * ρ z)), y.2) := by
      refine Measurable.prodMk (Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_) measurable_snd
      simp only [Lib.N21_2Fin.shift_apply]
      exact ((Lib.N25_2.measurable_eval φ).comp measurable_fst).add
        ((((Lib.N25_2.measurable_eval (rhoT ρ)).comp measurable_fst).sub_const _).neg.mul_const _)
    exact h3.comp_aemeasurable h2
  refine ⟨hm, ?_⟩
  have hs := smp_law hγ ρ
  rw [← hs] at hm
  conv_lhs => rw [← hs]
  rw [AEMeasurable.map_map_of_aemeasurable hm (measurable_smp γ).aemeasurable, ← tsmp_law hγ hρ ht]
  exact Measure.map_congr h1

end MoT.N30
