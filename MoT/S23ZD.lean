import MoT.S10Cd
import MoT.S03S2A
import MoT.S04L4E
import QuantumZipper.Proofs.Zipper.D3PlusN2OscEquiv
import QuantumZipper.Proofs.LQG.WedgeCanonical3

/-!
# From the free field to the wedge field, on all tests at once

`Fits x F T`: the sample `x` is regular with witness `F`, and the smoothed pairings converge to the distribution `T` on every test. Then the
regularized pairing of `x` with every nonnegative test is the value of `T` (`Fits.eval`). The relation is kept by a dilation with the
`Q log s` rule (`Fits.dilate`) and by adding a radial function which may be singular at `0` (`Fits.add_radial`); the wedge field of the zipper library is of this form (`wedge_avg`, `Fits.wedge`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding H
open QuantumZipper (IsAdmissibleH Hbar H FieldSample evalReg avgReg radius IsRegularWith radius_pos H_subset_Hbar foldedCircle
  wedgeField lateralPart radAvgReg dyadicRoundC)
open QuantumZipper.WedgeCan (wedgeProfile)
open QuantumZipper.RegClosure (tendsto_radius_nhdsGT)
open MoT.S10 (dens)
open scoped NNReal ENNReal Real

namespace MoT.S23Z

/-- The regular sample `x` with witness `F` has the distribution `T` as its limit on every test. -/
def Fits (x : FieldSample) (F : ℂ × ℝ → ℝ) (T : HField) : Prop :=
  IsRegularWith x F ∧ ∀ φ : HTest, Tendsto (fun s => ∫ u, F (u, s) * φ u) (𝓝[>] 0) (𝓝 (T φ))

variable {x w : FieldSample} {F Fw : ℂ × ℝ → ℝ} {T : HField}

theorem Fits.eval (h : Fits x F T) (φ : HTest) (h0 : ∀ z, 0 ≤ φ z) : evalReg x (dens φ) = T φ := by
  have h1 : ∀ k, ∫ w, avgReg x k w ∂(dens φ) = ∫ u, F (u, radius k) * φ u := fun k => by
    refine (QuantumZipper.D3Plus.integral_withDensity_ofReal_eq (g := avgReg x k) φ.continuous).trans
      (integral_congr_ae (ae_of_all _ fun u => ?_))
    by_cases hu : u ∈ H
    · have h3 : avgReg x k u = F (u, radius k) := (h.1.2.1 k u (H_subset_Hbar hu)).limUnder_eq
      simp only [h3, max_eq_left (h0 u)]
    · have h4 : φ u = 0 := S03F1.test_off φ hu
      simp only [h4, max_self, mul_zero]
  have h4 : Tendsto (fun k => ∫ w, avgReg x k w ∂(dens φ)) atTop (𝓝 (T φ)) := by
    simp only [h1]
    exact (h.2 φ).comp tendsto_radius_nhdsGT
  exact h4.limUnder_eq

/-! ## Dilation -/

theorem corr_mul (γ : ℝ) {s : ℝ} (hs : 0 < s) (z : ℂ) : corr γ (mulChart (s : ℂ)) z = Q γ * Real.log s := by
  have h : deriv (mulChart (s : ℂ)) z = s := by
    show deriv (fun z : ℂ => (s : ℂ) * z) z = _
    simp
  unfold corr
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

theorem int_F (hF : ContinuousOn F (Hbar ×ˢ Ioi 0)) {r : ℝ} (hr : 0 < r) (φ : HTest) : Integrable fun u => F (u, r) * φ u :=
  S03S2.int_test (S03S2.loc_cont (W := hWin)
    (hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hz => ⟨H_subset_Hbar hz, hr⟩)) φ

theorem Fits.dilate (h : Fits x F T) (γ : ℝ) {s : ℝ} (hs : 0 < s) :
    Fits (QuantumZipper.rescale x (Q γ) s) (fun q => F ((s : ℂ) * q.1, s * q.2) + Q γ * Real.log s) (chg γ hWin (mulChart (s : ℂ)) T) := by
  have hR := h.1.rescale' (Q γ) hs
  refine ⟨hR, fun φ => ?_⟩
  have hc : Conf (mulChart (s : ℂ)) hWin hWin := S03F3.conf_smul hs
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  have hT : chg γ hWin (mulChart (s : ℂ)) T φ = T ψ + Q γ * Real.log s * ∫ z, φ z := by
    unfold chg
    rw [hψ.apply hc.diff hc.inj hc.maps (hc.corr_cont γ)]
    simp only [corr_mul γ hs]
    rw [integral_const_mul]
  have h1 : Tendsto (fun r : ℝ => s * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => s * r) (𝓝 0) (𝓝 (s * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hs hr
  rw [hT]
  refine (((h.2 ψ).comp h1).add_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hsr : 0 < s * r := mul_pos hs hr
  have e1 : ∫ y, F (y, s * r) * ψ y = ∫ z, F ((s : ℂ) * z, s * r) * φ z :=
    hψ.integral hc.diff hc.inj hc.maps fun y => F (y, s * r)
  have hF1 : ContinuousOn (fun z : ℂ => F ((s : ℂ) * z, s * r)) (points hWin) :=
    h.1.1.comp (by fun_prop) fun z hz => ⟨H_subset_Hbar (hc.maps hz), hsr⟩
  have i1 : Integrable fun z => F ((s : ℂ) * z, s * r) * φ z := S03S2.int_test (S03S2.loc_cont (W := hWin) hF1) φ
  have i2 : Integrable fun z => Q γ * Real.log s * φ z := (S04L4.int_mass φ).const_mul _
  show (∫ y, F (y, s * r) * ψ y) + Q γ * Real.log s * ∫ z, φ z = ∫ z, (F ((s : ℂ) * z, s * r) + Q γ * Real.log s) * φ z
  rw [e1, ← integral_const_mul, ← integral_add i1 i2]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)

/-! ## A radial function -/

/-- The radial function `q (log |z|)`, stopped at the radius `δ`. -/
def stop (q : C(ℝ, ℝ)) (δ : ℝ) (z : ℂ) : ℝ := q (Real.log (max ‖z‖ δ))

theorem stop_cont (q : C(ℝ, ℝ)) {δ : ℝ} (hδ : 0 < δ) : Continuous (stop q δ) :=
  q.continuous.comp ((continuous_norm.max continuous_const).log fun _ => (lt_max_of_lt_right hδ).ne')

theorem stop_eq (q : C(ℝ, ℝ)) {δ : ℝ} {z : ℂ} (h : δ ≤ ‖z‖) : stop q δ z = q (Real.log ‖z‖) := by
  unfold stop
  rw [max_eq_left h]

/-- On a circle which stays outside the ball of radius `δ` nothing is stopped. -/
theorem stop_circ (q : C(ℝ, ℝ)) {δ r : ℝ} {z : ℂ} (hr : 0 < r) (h : δ + r ≤ ‖z‖) :
    ∫ v, stop q δ v ∂foldedCircle z r = ∫ v, q (Real.log ‖v‖) ∂foldedCircle z r := by
  refine integral_congr_ae ?_
  filter_upwards [QuantumZipper.WedgeCan.ae_fc_abs_le_norm (w := z) hr] with v hv
  exact stop_eq q (by linarith [le_abs_self (‖z‖ - r)])

/-- The witness of the sum, on circles away from `0`. -/
theorem wit_eq (h : IsRegularWith x F) (hw : IsRegularWith w Fw) (q : C(ℝ, ℝ))
    (hav : ∀ k, ∀ z ∈ Hbar, radius k < ‖z‖ →
      avgReg w k z = F (z, radius k) + ∫ v, q (Real.log ‖v‖) ∂foldedCircle z (radius k))
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) {z : ℂ} (hz : z ∈ Hbar) (hzr : δ + r < ‖z‖) :
    Fw (z, r) = F (z, r) + ∫ v, stop q δ v ∂foldedCircle z r := by
  have hp := QuantumZipper.GoodSample.gs_add_ofFun h (stop_cont q hδ).continuousOn
  have hm : ((z, r) : ℂ × ℝ) ∈ Hbar ×ˢ Ioi (0 : ℝ) := ⟨hz, hr⟩
  have t1 := (hw.2.2.tendsto_at hm).comp tendsto_radius_nhdsGT
  have t2 := (hp.2.2.tendsto_at hm).comp tendsto_radius_nhdsGT
  refine tendsto_nhds_unique (t1.congr' ?_) t2
  have hη : 0 < min δ (‖z‖ - r - δ) := lt_min hδ (by linarith)
  filter_upwards [(tendsto_nhdsWithin_iff.1 tendsto_radius_nhdsGT).1.eventually (gt_mem_nhds hη)] with k hk
  have hk1 : radius k < δ := hk.trans_le (min_le_left _ _)
  have hk2 : radius k < ‖z‖ - r - δ := hk.trans_le (min_le_right _ _)
  refine integral_congr_ae ?_
  filter_upwards [QuantumZipper.RegClosure.fc_ae_mem_Hbar z r, QuantumZipper.WedgeCan.ae_fc_abs_le_norm (w := z) hr] with u hu hu2
  have hu3 : ‖z‖ - r ≤ ‖u‖ := (le_abs_self _).trans hu2
  have e1 : avgReg w k u = Fw (u, radius k) := (hw.2.1 k u hu).limUnder_eq
  show Fw (u, radius k) = F (u, radius k) + ∫ v, stop q δ v ∂foldedCircle u (radius k)
  rw [← e1, hav k u hu (by linarith), stop_circ q (radius_pos k) (by linarith)]

/-- The circle averages of a continuous function against a test converge. -/
theorem lim_smooth {p : ℂ → ℝ} (hp : Continuous p) (φ : HTest) :
    Tendsto (fun s => ∫ u, (∫ v, p v ∂foldedCircle u s) * φ u) (𝓝[>] 0) (𝓝 (∫ u, p u * φ u)) := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hKH : tsupport φ ⊆ Hbar := φ.tsupport_subset.trans H_subset_Hbar
  have hI : Integrable fun u => |φ u| := (S04L4.int_mass φ).abs
  have h0 : 0 ≤ ∫ u, |φ u| := integral_nonneg fun _ => abs_nonneg _
  have i1 : ∀ s, Integrable fun u => (∫ v, p v ∂foldedCircle u s) * φ u := fun s =>
    ((QuantumZipper.GoodSample.continuous_smoothFun hp.continuousOn s).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have i2 : Integrable fun u => p u * φ u :=
    (hp.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hη : 0 < ε / ((∫ u, |φ u|) + 1) := div_pos hε (by linarith)
  filter_upwards [QuantumZipper.GoodSample.smooth_unif hp.continuousOn hK hKH _ hη] with s hs
  have h1 : ∀ u, |((∫ v, p v ∂foldedCircle u s) - p u) * φ u| ≤ ε / ((∫ u, |φ u|) + 1) * |φ u| := fun u => by
    rw [abs_mul]
    by_cases hu : u ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_right (hs u hu).le (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hu, abs_zero, mul_zero, mul_zero]
  have h2 : (∫ u, (∫ v, p v ∂foldedCircle u s) * φ u) - ∫ u, p u * φ u = ∫ u, ((∫ v, p v ∂foldedCircle u s) - p u) * φ u := by
    rw [← integral_sub (i1 s) i2]
    exact integral_congr_ae (ae_of_all _ fun u => (sub_mul _ _ _).symm)
  have h3 : |∫ u, ((∫ v, p v ∂foldedCircle u s) - p u) * φ u| ≤ ε / ((∫ u, |φ u|) + 1) * ∫ u, |φ u| := by
    rw [← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hI.const_mul _) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs]
    exact h1 u
  rw [Real.dist_eq, h2]
  refine h3.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

theorem Fits.add_radial (h : Fits x F T) (hw : IsRegularWith w Fw) (q : C(ℝ, ℝ))
    (hav : ∀ k, ∀ z ∈ Hbar, radius k < ‖z‖ →
      avgReg w k z = F (z, radius k) + ∫ v, q (Real.log ‖v‖) ∂foldedCircle z (radius k)) :
    Fits w Fw (T + regular hWin fun z => q (Real.log ‖z‖)) := by
  refine ⟨hw, fun φ => ?_⟩
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨δ, hδ, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ tsupport φ, 3 * δ ≤ ‖z‖ := by
    rcases (tsupport φ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; exact fun z hz => absurd hz (notMem_empty z)⟩
    · obtain ⟨u, hu, hm⟩ := hK.exists_isMinOn h continuous_norm.continuousOn
      have hu0 : 0 < u.im := φ.tsupport_subset hu
      have hu1 : 0 < ‖u‖ := norm_pos_iff.2 fun h => by rw [h, Complex.zero_im] at hu0; exact lt_irrefl _ hu0
      exact ⟨‖u‖ / 3, by positivity, fun z hz => by
        have h2 : ‖u‖ ≤ ‖z‖ := hm hz
        linarith⟩
  have e1 : (T + regular hWin fun z => q (Real.log ‖z‖)) φ = T φ + ∫ z, stop q δ z * φ z := by
    rw [S03S2.add_app, S03S2.reg_apply (S03F3.radFld_loc.1 q)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · simp only [stop_eq q (show δ ≤ ‖z‖ by linarith [hd z hz])]
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  rw [e1]
  refine ((h.2 φ).add (lim_smooth (stop_cont q hδ) φ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have i2 : Integrable fun u => (∫ v, stop q δ v ∂foldedCircle u r) * φ u :=
    ((QuantumZipper.GoodSample.continuous_smoothFun (stop_cont q hδ).continuousOn r).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  rw [← integral_add (int_F h.1.1 hr.1 φ) i2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only [wit_eq h.1 hw q hav hδ hr.1 (H_subset_Hbar (φ.tsupport_subset hz)) (by linarith [hd z hz, hr.2]), add_mul]
  · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, add_zero]

/-! ## The wedge field -/

/-- The circle averages of the wedge field, on circles which do not surround `0`. -/
theorem wedge_avg (hG : QuantumZipper.WedgeTK.GoodRad x F) {A : ℝ → ℝ} (hA : Continuous A) (Q₀ : ℝ) (q : C(ℝ, ℝ))
    (hq : ∀ t, q t = -F (0, Real.exp t) - Q₀ * t + A (-t)) (k : ℕ) (z : ℂ) (hz : z ∈ Hbar) (hk : radius k < ‖z‖) :
    avgReg (wedgeField (lateralPart x) A Q₀) k z = F (z, radius k) + ∫ v, q (Real.log ‖v‖) ∂foldedCircle z (radius k) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (‖z‖ - radius k) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hlim := QuantumZipper.RegClosure.tendsto_dyadicRoundC z
  have hev : ∀ᶠ n in atTop, δ + radius k < ‖dyadicRoundC n z‖ :=
    hlim.norm.eventually (lt_mem_nhds (by rw [hδ]; linarith))
  have hraw : ∀ᶠ n in atTop, F (dyadicRoundC n z, radius k) + ∫ v, stop q δ v ∂foldedCircle (dyadicRoundC n z) (radius k) =
      wedgeField (lateralPart x) A Q₀ (foldedCircle (dyadicRoundC n z) (radius k)) := by
    filter_upwards [hev] with n hn
    have hd : dyadicRoundC n z ∈ Hbar := QuantumZipper.CircleCont.dyadicRoundC_mem_Hbar hz n
    have hne : ‖dyadicRoundC n z‖ ≠ radius k := by intro h; rw [h] at hn; linarith
    rw [QuantumZipper.WedgeCan.wedgeField_eq_evalReg_add_ofFun
      (QuantumZipper.WedgeCan.integrable_radAvgReg_foldedCircle hG hd (radius_pos k) hne)
      (QuantumZipper.WedgeCan.integrable_logProfile_foldedCircle Q₀ _ _)
      (QuantumZipper.WedgeCan.integrable_Alog_foldedCircle hA hd (radius_pos k) hne),
      hG.1.evalReg_fc_of_mem hd (radius_pos k)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [QuantumZipper.WedgeCan.ae_fc_abs_le_norm (w := dyadicRoundC n z) (radius_pos k)] with v hv
    have hv1 : δ ≤ ‖v‖ := by linarith [le_abs_self (‖dyadicRoundC n z‖ - radius k)]
    have hv0 : 0 < ‖v‖ := hδ0.trans_le hv1
    rw [stop_eq q hv1, hq, Real.exp_log hv0]
    unfold wedgeProfile
    rw [hG.radAvgReg_eq hv0]
    ring
  have hzδ : δ + radius k ≤ ‖z‖ := by rw [hδ]; linarith
  have t1 : Tendsto (fun n => F (dyadicRoundC n z, radius k)) atTop (𝓝 (F (z, radius k))) := by
    have hc : ContinuousOn (fun u : ℂ => F (u, radius k)) Hbar := QuantumZipper.RegClosure.continuousOn_slice hG.1.1 (radius_pos k)
    exact (hc z hz).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun n => QuantumZipper.CircleCont.dyadicRoundC_mem_Hbar hz n⟩)
  have t2 : Tendsto (fun n => ∫ v, stop q δ v ∂foldedCircle (dyadicRoundC n z) (radius k)) atTop
      (𝓝 (∫ v, stop q δ v ∂foldedCircle z (radius k))) :=
    ((QuantumZipper.GoodSample.continuous_smoothFun (stop_cont q hδ0).continuousOn (radius k)).tendsto z).comp hlim
  rw [stop_circ q (radius_pos k) hzδ] at t2
  exact ((t1.add t2).congr' hraw).limUnder_eq

/-- **The wedge field and its distribution.** -/
theorem Fits.wedge (h : Fits x F T) (hG : QuantumZipper.WedgeTK.GoodRad x F) {A : ℝ → ℝ} (hA : Continuous A) (Q₀ : ℝ)
    (hw : IsRegularWith (wedgeField (lateralPart x) A Q₀) Fw) (q : C(ℝ, ℝ))
    (hq : ∀ t, q t = -F (0, Real.exp t) - Q₀ * t + A (-t)) :
    Fits (wedgeField (lateralPart x) A Q₀) Fw (T + regular hWin fun z => q (Real.log ‖z‖)) :=
  h.add_radial hw q (wedge_avg hG hA Q₀ q hq)

end MoT.S23Z
