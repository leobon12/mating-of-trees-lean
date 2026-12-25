import MoT.Num.N30_Dilation
import MoT.Num.N30_DilatedPin
import IGBlueprint.Lib.N36_3Origin

/-!
# The dilated pair

`nrm_law`: dilate the pair and put the average of the field against the density of the pin back to zero; the law does not change. `dl_eq`: the dilated pair is this one
plus a constant, which is a function of it. `clk_meas`: the clock of `(0, δ]` is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S35J3
open MoT.S03A5 (ex ex_add ex_zero ex_ne_top ex_mono measurable_ex)

variable {γ CA : ℝ} {ρ : ℂ → ℝ} {s : ℝ≥0}

theorem chord_dil (hγ : Zip.Range γ) (hs : 0 < s) : Measurable (fun c : Curve => c.map (dilation s)) ∧ (chord γ).map (fun c => c.map (dilation s)) = chord γ := by
  have hK : 0 < Zip.ctr γ := by linarith [(Zip.ctr_range hγ).1]
  have h := Lib.N36_3.chordal_bare_dilate hK (NNReal.coe_pos.2 hs)
  refine ⟨(Lib.N14_2.dilate (NNReal.coe_pos.2 hs)).measurable, ?_⟩
  show (adjLaw (Zip.ctr γ) 0 0).map _ = adjLaw (Zip.ctr γ) 0 0
  rw [Lib.N14_2.zero_pair hK]; exact h

/-- The constant which appears in the field. -/
def dc (γ : ℝ) (s : ℝ≥0) : ℝ := -((bN γ + Q γ) * Real.log s)

/-- `G ↦ G(·/s)`. -/
def dA (s : ℝ≥0) (g : HField) : HField := S03F1.comp hWin (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)) g

theorem dl_fst (hs : 0 < s) (g : HField) (c : Curve) : (dl γ s (g + lg γ, c)).1 = shift (dA s g) (dc γ s) + lg γ := by
  have hs0 : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hi : 0 < (s : ℝ)⁻¹ := inv_pos.2 hs0
  have hc := conf_mul_half hi
  have hl : ContinuousOn (fun z : ℂ => bN γ * Real.log ‖z‖) (points hWin) :=
    continuousOn_const.mul (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (S03S2.half_nz hz))
  show chg γ hWin (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)) (g + lg γ) = _
  unfold lg
  have hl' : ContinuousOn (fun z : ℂ => bN γ * Real.log ‖mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ) z‖) (points hWin) := hl.comp hc.diff.continuousOn hc.maps
  rw [S03S2.chg_add γ hc g hl, S03S2.chg_eq γ hc]
  unfold shift
  rw [add_assoc, add_assoc, ← S03S2.reg_add (S03S2.loc_cont (hc.corr_cont γ)) (S03S2.loc_cont hl'),
    ← S03S2.reg_add (S03S2.loc_cont continuousOn_const) (S03S2.loc_cont hl)]
  congr 1
  refine S03S2.reg_congr fun z hz => ?_
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (S03S2.half_nz hz)
  have hd : deriv (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)) z = (((s : ℝ)⁻¹ : ℝ) : ℂ) := by
    show deriv (fun z : ℂ => (((s : ℝ)⁻¹ : ℝ) : ℂ) * z) z = _
    rw [deriv_const_mul _ differentiableAt_id]; simp
  unfold corr dc
  rw [hd]
  show Q γ * Real.log ‖(((s : ℝ)⁻¹ : ℝ) : ℂ)‖ + bN γ * Real.log ‖(((s : ℝ)⁻¹ : ℝ) : ℂ) * z‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hi.le, Real.log_mul hi.ne' hz0, Real.log_inv]
  ring

theorem dA_free (hρ : IsSigma ρ) (hs : 0 < s) : S03F1.IsFree hWin S03F1.kerH (pinnedField ρ) (dA s) := by
  have hi : 0 < (s : ℝ)⁻¹ := inv_pos.2 (NNReal.coe_pos.2 hs)
  have h := S03F1.free_half_half (a := (s : ℝ)⁻¹) (b := 0) (c := 0) (d := 1) (by simpa using hi) (pinned_free hρ).1
  have e : (fun z : ℂ => ((((s : ℝ)⁻¹ : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) / (((0 : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ))) = mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ) := by
    funext z; show _ = (((s : ℝ)⁻¹ : ℝ) : ℂ) * z
    simp
  rw [e] at h; exact h

theorem measurable_dA (hs : 0 < s) : Measurable (dA s) := S03F1.measurable_comp (conf_mul_half (inv_pos.2 (NNReal.coe_pos.2 hs)))

theorem dA_back (hs : 0 < s) (g : HField) : S03F1.comp hWin (mulChart ((s : ℝ) : ℂ)) (dA s g) = g := by
  have hs0 : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have h1 := conf_mul_half (inv_pos.2 hs0)
  have h2 := conf_mul_half hs0
  unfold dA S03F1.comp
  rw [Lib.N4_6FieldCompose.pullAdd_comp h1.diff h1.inj h1.maps continuousOn_const h2.diff h2.inj h2.maps continuousOn_const]
  rw [Lib.N21_2Fin.pullAdd_congr_window (g := id) (b := fun _ => 0) g (fun z _ => ?_) (fun z _ => by simp), Lib.N21_2.pullAdd_id_restrict le_rfl]
  · refine Lib.N25_2.fld_ext fun φ => ?_
    rw [Lib.N2_3R.restrictField_apply le_rfl]
    congr 1
    ext z
    rw [Lib.N2_3R.asTest_eq le_rfl]
    simp [Lib.N2_3R.incl, TestFunction.monoCLM_apply]
  · show (((s : ℝ)⁻¹ : ℝ) : ℂ) * (((s : ℝ) : ℂ) * z) = z
    rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hs0.ne')]

/-- The dilated pair, with the average put back to zero. -/
def nrm (γ : ℝ) (ρ : ℂ → ℝ) (s : ℝ≥0) (x : HField × Curve) : HField × Curve :=
  (pn ρ (dA s (x.1 - lg γ)) + lg γ, x.2.map (dilation s))

theorem sub_lg_meas (γ : ℝ) : Measurable fun g : HField => g - lg γ := Lib.N2_3R.measurable_fld_iff.2 fun φ => (Lib.N25_2.measurable_eval φ).sub_const _

theorem nrm_meas (hγ : Zip.Range γ) (ρ : ℂ → ℝ) (hs : 0 < s) : Measurable (nrm γ ρ s) :=
  (((measurable_addlg γ).comp ((measurable_pn ρ).comp ((measurable_dA hs).comp (sub_lg_meas γ)))).comp measurable_fst).prodMk ((chord_dil hγ hs).1.comp measurable_snd)

theorem nrm_law (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hs : 0 < s) : (pairLaw γ ρ).map (nrm γ ρ s) = pairLaw γ ρ := by
  have p1 := chord_prob hγ
  have p2 := lawH_prob γ ρ
  obtain ⟨h1, h2⟩ := chord_dil hγ hs
  have hf : Measurable fun g : HField => pn ρ (dA s (g - lg γ)) + lg γ := (measurable_addlg γ).comp ((measurable_pn ρ).comp ((measurable_dA hs).comp (sub_lg_meas γ)))
  have h3 : (lawH γ ρ).map (fun g => pn ρ (dA s (g - lg γ)) + lg γ) = lawH γ ρ := by
    have he : lawH γ ρ = (pinnedField ρ).map fun g => g + lg γ := rfl
    obtain ⟨-, h4⟩ := pinned_law hρ (dA_free hρ hs)
    conv_lhs => rw [he]
    rw [Measure.map_map hf (measurable_addlg γ), he]
    have h5 : (pinnedField ρ).map (fun g => pn ρ (dA s g)) = pinnedField ρ := h4
    conv_rhs => rw [← h5]
    have h6 : Measurable fun g : HField => pn ρ (dA s g) := (measurable_pn ρ).comp (measurable_dA hs)
    rw [Measure.map_map (measurable_addlg γ) h6]
    congr 1; funext g
    show pn ρ (dA s (g + lg γ - lg γ)) + lg γ = _
    rw [add_sub_cancel_right]; rfl
  show ((lawH γ ρ).prod (chord γ)).map (Prod.map (fun g : HField => pn ρ (dA s (g - lg γ)) + lg γ) fun c : Curve => c.map (dilation s)) = (lawH γ ρ).prod (chord γ)
  rw [← Measure.map_prod_map _ _ hf h1, h3, h2]

/-- The dilated pair is the normalized one plus a constant, a function of the normalized pair. -/
theorem dl_eq (hs : 0 < s) {r : HTest} (hr : ∀ h : HField, S03F1.comp hWin (mulChart ((s : ℝ) : ℂ)) h (rhoT ρ) = h r)
    (hm : mass r = 1) {x : HField × Curve} (h0 : (x.1 - lg γ) (rhoT ρ) = 0) :
    dl γ s x = addF (nrm γ ρ s x) fun _ => -((nrm γ ρ s x).1 r) + lg γ r + dc γ s := by
  set g := x.1 - lg γ with hg
  have hx : x = (g + lg γ, x.2) := Prod.ext (by rw [hg, sub_add_cancel]) rfl
  have h1 : dA s g r = 0 := by rw [← hr, dA_back hs, h0]
  have h2 : (nrm γ ρ s x).1 r = -(dA s g (rhoT ρ)) + lg γ r := by
    show pn ρ (dA s g) r + lg γ r = _
    unfold pn
    rw [Lib.N21_2Fin.shift_apply, hm, h1]; ring
  rw [h2]
  refine Prod.ext ?_ rfl
  conv_lhs => rw [hx]
  rw [dl_fst hs]
  show _ = shift (dA s g) (-(dA s g (rhoT ρ))) + lg γ + regular hWin fun _ => -(-(dA s g (rhoT ρ)) + lg γ r) + lg γ r + dc γ s
  have h3 : (fun _ : ℂ => dc γ s) = fun _ => -(dA s g (rhoT ρ)) + (-(-(dA s g (rhoT ρ)) + lg γ r) + lg γ r + dc γ s) := by funext z; ring
  unfold shift
  rw [h3, S03S2.reg_add (S03S2.loc_cont continuousOn_const) (S03S2.loc_cont continuousOn_const)]
  abel

/-- Measurability of the clock. -/
theorem clk_meas (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (δ : ℝ≥0) : AEMeasurable (fun x => areaClock γ CA x (Ioc 0 δ)) (pairLaw γ ρ) := by
  have h1 : Fun fun x t => ENNReal.ofReal (Real.exp (cN γ * capC γ ρ x t)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((meas_capC γ ρ).const_mul (cN γ)))
  refine (tint_meas hγ hρ hCA h1 δ).congr (ae_of_all _ fun x => ?_)
  unfold tint wgt
  have h2 : ∀ t, ENNReal.ofReal (Real.exp (cN γ * capC γ ρ x t)) * ENNReal.ofReal (Real.exp (-(cN γ * capC γ ρ x t))) = 1 := fun t => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  simp only [h2, lintegral_const, one_mul, Measure.restrict_apply_univ]

end MoT.N30
