import MoT.Num.N30_Cells

/-!
# The integrand under the shift of the field

`Ud`: the logarithm of the factor by which the integrand at the time `t` changes when `K_σ ψ` is added to the field. `ud_eq`: it depends on the chord only.
`ud_lim`: for the shifted pairs `θ_s x` and the times `t - s`, `s ↑ t`, it tends to `c K_σ ψ(0)` plus a multiple of the variance of `ψ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S03F1
open MoT.S03A5 (ex ex_add ex_zero ex_ne_top ex_mono measurable_ex)

variable {γ CA : ℝ} {ρ : ℂ → ℝ} {x : HField × Curve}

theorem phi_rho (hρ : IsSigma ρ) (ψ : HTest) : ∫ z, pt1 ρ ψ z * rhoT ρ z = 0 := by
  have hm : MeasurableSet {h : HField | h (rhoT ρ) = 0} := (Lib.N25_2.measurable_eval (rhoT ρ)) (measurableSet_singleton 0)
  have hF : Measurable fun h : HField => {h : HField | h (rhoT ρ) = 0}ᶜ.indicator (1 : HField → ℝ≥0∞) h := measurable_one.indicator hm.compl
  have h0 := (pinned_free hρ).2
  have h1 := tilt_pinned hρ ψ hF
  have h2 : ∫⁻ h : HField, ex (h ψ) * {h : HField | h (rhoT ρ) = 0}ᶜ.indicator (1 : HField → ℝ≥0∞) h ∂pinnedField ρ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with h hh
    rw [indicator_of_notMem (show h ∉ {h : HField | h (rhoT ρ) = 0}ᶜ from fun h' => h' hh), mul_zero]
  have hF' : Measurable fun h : HField => {h : HField | h (rhoT ρ) = 0}ᶜ.indicator (1 : HField → ℝ≥0∞) (h + regular hWin (pt1 ρ ψ)) := hF.comp (Lib.N25_2.measurable_add_fld _)
  rw [h2, eq_comm, mul_eq_zero, or_iff_right (S03A5.ex_ne_zero _), lintegral_eq_zero_iff hF'] at h1
  obtain ⟨h, h3, h4⟩ := (h1.and h0).exists
  have h5 : (h + regular hWin (pt1 ρ ψ)) (rhoT ρ) = 0 := by
    by_contra hn
    have h6 : {h : HField | h (rhoT ρ) = 0}ᶜ.indicator (1 : HField → ℝ≥0∞) (h + regular hWin (pt1 ρ ψ)) = 0 := h3
    rw [indicator_of_mem (show (h + regular hWin (pt1 ρ ψ)) ∈ {h : HField | h (rhoT ρ) = 0}ᶜ from hn)] at h6
    exact one_ne_zero h6
  rw [S03S2.add_app, h4, zero_add, S03S2.reg_apply (S03S2.loc_cont (pt1_cont hρ ψ).continuousOn)] at h5
  exact h5

/-- Maps near the identity. -/
theorem uni {φ : ℂ → ℝ} (hφ : Continuous φ) (θ : HTest) {δ : ℝ} (hδ : 0 < δ) : ∃ e > 0, ∀ f : ℂ → ℂ, ContinuousOn f IGBlueprint.H →
    (∀ z ∈ IGBlueprint.H, ‖f z - z‖ ≤ e) → |(∫ z, φ (f z) * θ z) - ∫ z, φ z * θ z| ≤ δ := by
  set I := ∫ z, |θ z| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hK : IsCompact (tsupport θ) := θ.hasCompactSupport
  have hu := (hK.cthickening (r := 1)).uniformContinuousOn_of_continuous hφ.continuousOn
  obtain ⟨e, he, h1⟩ := Metric.uniformContinuousOn_iff.1 hu (δ / (I + 1)) (by positivity)
  refine ⟨min 1 (e / 2), by positivity, fun f hf hz => ?_⟩
  have hsub : tsupport θ ⊆ IGBlueprint.H := θ.tsupport_subset
  have hi : ∀ g : ℂ → ℝ, ContinuousOn g IGBlueprint.H → Integrable fun z => g z * θ z := fun g hg => S03S2.int_test (S03S2.loc_cont (W := hWin) hg) θ
  have i1 : Integrable fun z => φ (f z) * θ z := hi _ (hφ.comp_continuousOn hf)
  have i2 := hi _ hφ.continuousOn
  have hi3 : Integrable fun z => |θ z| := (θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).abs
  have h2 : ∀ z, ‖φ (f z) * θ z - φ z * θ z‖ ≤ δ / (I + 1) * |θ z| := fun z => by
    by_cases hzs : z ∈ tsupport θ
    · have h3 := hz z (hsub hzs)
      have h4 : f z ∈ Metric.cthickening 1 (tsupport θ) := Metric.mem_cthickening_of_dist_le _ z _ _ hzs (by rw [dist_eq_norm]; exact h3.trans (min_le_left _ _))
      have h5 := h1 (f z) h4 z (Metric.self_subset_cthickening _ hzs) (by
        rw [dist_eq_norm]; exact (h3.trans (min_le_right _ _)).trans_lt (by linarith))
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by rw [← Real.dist_eq]; exact h5.le) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hzs]; simp
  rw [← integral_sub i1 i2]
  refine (norm_integral_le_of_norm_le (hi3.const_mul _) (ae_of_all _ h2)).trans ?_
  rw [integral_const_mul, ← hI, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The change. -/
def Ud (γ : ℝ) (ρ : ℂ → ℝ) (ψ : HTest) (a : ℝ) (x : HField × Curve) (t : ℝ≥0) : ℝ :=
  cN γ * pt1 ρ ψ (tip x.2 t) - cN γ * (capC γ ρ (addF x (pt1 ρ ψ)) t - capC γ ρ x t) + a * (capJ γ ρ (addF x (pt1 ρ ψ)) t ψ - capJ γ ρ x t ψ)

theorem addF_fun (φ : ℂ → ℝ) : Measurable fun p : (HField × Chords) × ℝ≥0 => ((p.1.1 + regular hWin φ, p.1.2), p.2) :=
  (((Lib.N25_2.measurable_add_fld _).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd

theorem meas_capJ (γ : ℝ) (ρ : ℂ → ℝ) (φ : HTest) : Measurable fun p : (HField × Chords) × ℝ≥0 => capJ γ ρ (p.1.1, (p.1.2 : Curve)) p.2 φ :=
  (Lib.N25_2.measurable_eval φ).comp (meas_theta γ ρ).fst

theorem ud_meas (hρ : IsSigma ρ) (ψ : HTest) (a : ℝ) : Measurable fun p : (HField × Chords) × ℝ≥0 => Ud γ ρ ψ a (p.1.1, (p.1.2 : Curve)) p.2 := by
  have h1 : Measurable fun p : (HField × Chords) × ℝ≥0 => tip (p.1.2 : Curve) p.2 := meas_eta.comp (measurable_fst.snd.prodMk measurable_snd)
  have h2 : Measurable fun p : (HField × Chords) × ℝ≥0 => pt1 ρ ψ (tip (p.1.2 : Curve) p.2) := (pt1_cont hρ ψ).measurable.comp h1
  have h3 := (meas_capC γ ρ).comp (addF_fun (pt1 ρ ψ))
  have h4 := (meas_capJ γ ρ ψ).comp (addF_fun (pt1 ρ ψ))
  exact ((h2.const_mul _).sub ((h3.sub (meas_capC γ ρ)).const_mul _)).add ((h4.sub (meas_capJ γ ρ ψ)).const_mul _)

/-- The chart of the chord. -/
abbrev uz (c : Curve) (t : ℝ≥0) : ℂ → ℂ := (Zip.capOf c).unzip t

theorem ud_eq (hρ : IsSigma ρ) (G : Good γ x) (ψ : HTest) (a : ℝ) (t : ℝ≥0) : Ud γ ρ ψ a x t =
    cN γ * pt1 ρ ψ (tip x.2 t) - cN γ * (∫ z, pt1 ρ ψ (uz x.2 t z) * rhoT ρ z) +
      a * ((∫ z, pt1 ρ ψ (uz x.2 t z) * ψ z) - (∫ z, pt1 ρ ψ (uz x.2 t z) * rhoT ρ z) * mass ψ) := by
  have hφ : ContinuousOn (pt1 ρ ψ) IGBlueprint.H := (pt1_cont hρ ψ).continuousOn
  have hc := unzip_conf G.drv t
  have hl : LocallyIntegrableOn (fun z => pt1 ρ ψ (uz x.2 t z)) (points hWin) := S03S2.loc_cont (hφ.comp hc.diff.continuousOn fun z hz => hc.maps hz)
  have h1 : capC γ ρ (addF x (pt1 ρ ψ)) t = capC γ ρ x t + ∫ z, pt1 ρ ψ (uz x.2 t z) * rhoT ρ z := by
    rw [capC_add hρ G hφ, rhoT_coe hρ]
  have h2 : capJ γ ρ (addF x (pt1 ρ ψ)) t ψ = capJ γ ρ x t ψ + ((∫ z, pt1 ρ ψ (uz x.2 t z) * ψ z) - (∫ z, pt1 ρ ψ (uz x.2 t z) * rhoT ρ z) * mass ψ) := by
    unfold capJ
    rw [Lib.N21_2Fin.shift_apply, Lib.N21_2Fin.shift_apply, h1, cut_add G hφ]
    show (Zip.cutAt γ x t).1 ψ + regular hWin (fun z => pt1 ρ ψ (uz x.2 t z)) ψ + _ = _
    rw [S03S2.reg_apply hl]; ring
  unfold Ud
  rw [h1, h2]; ring

theorem uz_cut (h : x.2 ∈ Chords) (s u : ℝ≥0) : uz (Zip.cutAt γ x s).2 u = (tail (Zip.capOf x.2) s).unzip u := by
  have h1 := (cut_cut γ h s 0).2.1.2
  have h2 : (Zip.capOf (Zip.cutAt γ x s).2).toDrive.realDriver = (tail (Zip.capOf x.2) s).toDrive.realDriver := by
    funext r
    show (Zip.capOf (Zip.cutAt γ x s).2).W r.toNNReal = (tail (Zip.capOf x.2) s).W r.toNNReal
    rw [h1]
  funext z
  show QuantumZipper.fwdMapInv _ _ _ = QuantumZipper.fwdMapInv _ _ _
  rw [h2]

theorem tip_near {a : Stage} {c : Curve} (h : Zip.Drives a c) {t : ℝ≥0} {e : ℝ} (hz : ∀ z ∈ IGBlueprint.H, ‖a.unzip t z - z‖ ≤ e) : ‖a.η t‖ ≤ e := by
  have h1 := (gBar_tendsto h t (z := 0) (by simp)).norm
  have h2 : Tendsto (fun z : ℂ => e + ‖z‖) (𝓝[IGBlueprint.H] 0) (𝓝 (e + ‖(0 : ℂ)‖)) :=
    ((continuous_const.add continuous_norm).tendsto _).mono_left nhdsWithin_le_nhds
  have : (𝓝[IGBlueprint.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH (by simp))
  rw [gBar_zero h] at h1
  have h3 := le_of_tendsto_of_tendsto h1 h2 (eventually_mem_nhdsWithin.mono fun z hz' => by
    have h4 := norm_add_le (a.unzip t z - z) z
    rw [sub_add_cancel] at h4
    exact h4.trans (add_le_add_left (hz z hz') _))
  simpa using h3

/-- **The limit of the change.** -/
theorem ud_lim (hγ : Zip.Range γ) (hρ : IsSigma ρ) (G : Good γ x) (ψ : HTest) (a : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n => Ud γ ρ ψ a (theta γ ρ (left n t) x) (t - left n t)) atTop (𝓝 (cN γ * pt1 ρ ψ 0 + a * pair (Ks ρ) ψ ψ)) := by
  have hφ := pt1_cont hρ ψ
  obtain ⟨e, he, hz⟩ := left_charts G.drv (fun n => left_le' n t) (left_lim ht)
  have hcf : ∀ n, ContinuousOn (uz (Zip.cutAt γ x (left n t)).2 (t - left n t)) IGBlueprint.H := fun n =>
    (unzip_conf (Zip.capOf_spec (cut_chd G.chd _)) _).diff.continuousOn
  have hI : ∀ θ : HTest, Tendsto (fun n => ∫ z, pt1 ρ ψ (uz (Zip.cutAt γ x (left n t)).2 (t - left n t) z) * θ z) atTop (𝓝 (∫ z, pt1 ρ ψ z * θ z)) := fun θ => by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨e', he', h1⟩ := uni hφ θ (half_pos hδ)
    filter_upwards [Metric.tendsto_nhds.1 he e' he'] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    rw [Real.dist_eq]
    refine (h1 _ (hcf n) fun z hz' => ?_).trans_lt (half_lt_self hδ)
    rw [uz_cut G.chd]
    exact (hz n z hz').trans ((le_abs_self _).trans hn.le)
  have hT : Tendsto (fun n => tip (Zip.cutAt γ x (left n t)).2 (t - left n t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) he
    show ‖(Zip.capOf (Zip.cutAt γ x (left n t)).2).η _‖ ≤ _
    rw [cut_eta G.chd]
    exact tip_near (drives_tail G.drv _) (hz n)
  have hV : pair (Ks ρ) ψ ψ = ∫ z, pt1 ρ ψ z * ψ z := by
    unfold pair pt1 S03A12.potL
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [Ks_eq hρ, Ks_eq hρ]
    unfold Anc.edgeKer gs
    rw [(Model.half).ker.symm z w]; ring
  have h1 := hI (rhoT ρ)
  rw [phi_rho hρ] at h1
  have h2 := hI ψ
  rw [← hV] at h2
  have h3 := (((hφ.tendsto 0).comp hT).const_mul (cN γ)).sub (h1.const_mul (cN γ))
  have h4 := h3.add ((h2.sub (h1.mul_const (mass ψ))).const_mul a)
  rw [mul_zero, sub_zero, zero_mul, sub_zero] at h4
  refine h4.congr fun n => ?_
  rw [ud_eq hρ (good_theta hγ G ρ _)]
  rfl

end MoT.N30
