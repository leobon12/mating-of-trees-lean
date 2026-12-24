import MoT.S26TR16A
import MoT.S26TR15D

/-!
# 26.Tr16: the area of the disk at perimeter `l`

Way: by 26.Tr7 the timed disk of a gap is `Ψ` of its mark, and
its area is the lifetime `ζ` (`disk_area`); by 26.Tr6 this holds for almost every size `l > 1` under the excursion law (`area_life`). By 26.Tr15 at one such
size `l₀` the area of `diskAt γ 2 l₀` has the law of `ζ`. Both sides scale with `l²`, so the same holds for every `l` (`area_eq_life`); the density is 24.J2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR16

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t
open MoT.S02C9 (Mk)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

theorem range_facts (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo (0 : ℝ) 2 ∧ 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  exact ⟨⟨h0, hγ.2⟩, Real.lt_sq_of_sqrt_lt hγ.1, by nlinarith [hγ.2]⟩

theorem corr_mem (hγ : γ ∈ Ioo (√2) 2) : 0 < Sk26t.corr γ ∧ Sk26t.corr γ < 1 := by
  obtain ⟨-, h2, h4⟩ := range_facts hγ
  have hpi := Real.pi_pos
  constructor
  · exact neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith))
  · have h5 := Real.strictAntiOn_cos (a := π * γ ^ 2 / 4) (b := π) ⟨by positivity, by nlinarith⟩ ⟨hpi.le, le_rfl⟩ (by nlinarith)
    rw [Real.cos_pi] at h5
    show -Real.cos (π * γ ^ 2 / 4) < 1
    linarith

theorem expo_corr (hγ : γ ∈ Ioo (√2) 2) : expo (Sk26t.corr γ) = 4 / γ ^ 2 := by
  obtain ⟨-, h2, h4⟩ := range_facts hγ
  exact expo_eq ⟨by linarith, h4.le⟩

/-- **The area is the lifetime**, for almost every size `l > 1` under the excursion law. -/
theorem area_life (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {Ψ : Mk → TDisk} (hΨ : Decodes γ P h ξ Ψ) :
    ∀ᵐ l ∂volume.restrict (Ioi (1 : ℝ)), ∀ᵐ q ∂coneExc σ (Sk26t.corr γ) (0, l), qArea γ (Ψ q).1 univ = (q.2 : ℝ≥0∞) := by
  have := hS.coupled.prob
  have hρ := corr_mem hγ
  have hF : Measurable fun q : Mk => qArea γ (Ψ q).1 univ := (measurable_area γ).comp (measurable_fst.comp hΨ.meas)
  set B : Set (ℝ × Mk) := {p | ¬ qArea γ (Ψ p.2).1 univ = (p.2.2 : ℝ≥0∞)} with hB
  have hBm : MeasurableSet B := (measurableSet_eq_fun (hF.comp measurable_snd) (measurable_life.comp measurable_snd)).compl
  have hcount : ∀ᵐ x ∂P, GapClock (expo (Sk26t.corr γ) / 2) (ancFree (path (futZ γ h ξ) x)) (path ℓ x) := by
    rw [show expo (Sk26t.corr γ) / 2 = 2 / γ ^ 2 by rw [expo_corr hγ]; ring]; exact hS.count
  obtain ⟨-, h1, -, ⟨N, hN⟩, h2⟩ := S26TR6.n26_Tr6 hS.pos hρ hS.bm hS.meas hS.clock hcount .right one_pos (m := 1) one_pos
  have h3 := (h2 N hN).2 (B.indicator 1) (measurable_one.indicator hBm)
  have h4 : ∫⁻ q, B.indicator (1 : ℝ × Mk → ℝ≥0∞) (jumpSize (path ℓ q.1) (path (futZ γ h ξ) q.1) .right q.2,
      gapMark (path ℓ q.1) (path (futZ γ h ξ) q.1) q.2) ∂N = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [S26TR6.ae_sample hN h1.ne' (hS.clock.and hΨ.reads), hN.mem] with q ⟨k1, k2⟩ k3
    refine indicator_of_notMem ?_ _
    rw [hB, mem_ofPred_eq, not_not]
    have h0 : (0 : ℝ≥0) ∈ ancFree (path (futZ γ h ξ) q.1) := fun s hs k => absurd (hs.trans k.1) (lt_irrefl _)
    have k5 : IsGap (ancFree (path (futZ γ h ξ) q.1)) (invL (path ℓ q.1) q.2) (invR (path ℓ q.1) q.2) := by
      refine (S32L5.gap_iff k1 h0 _ _).2 ?_
      rw [Pf.S27_G1.clock_invR k1]
      exact ⟨k3.1, rfl, rfl⟩
    exact disk_area (k2 _ _ k5)
  rw [h4] at h3
  have hker : AEMeasurable (fun l : ℝ => (coneExc σ (Sk26t.corr γ) (0, l)).map fun e => (l, e)) (volume.restrict (Ioi 1)) :=
    (S24J.n24_J1 hS.pos hρ).2.1.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)
  have e : ∀ l : ℝ, ∫⁻ q, B.indicator (1 : ℝ × Mk → ℝ≥0∞) (l, q) ∂coneExc σ (Sk26t.corr γ) (jumpVec .right l) =
      (coneExc σ (Sk26t.corr γ) (0, l)).map (fun e => (l, e)) B := fun l => by
    rw [← lintegral_indicator_one hBm, lintegral_map (measurable_one.indicator hBm) measurable_prodMk_left]; rfl
  unfold limInt at h3
  simp only [e] at h3
  have hd : Measurable fun l : ℝ => ENNReal.ofReal ((expo (Sk26t.corr γ) - 1) * 1 ^ (expo (Sk26t.corr γ) - 1) * l ^ (-expo (Sk26t.corr γ))) := by fun_prop
  have h5 := (lintegral_eq_zero_iff' (hd.aemeasurable.mul ((Measure.measurable_coe hBm).comp_aemeasurable hker))).1 h3.symm
  have hp : 1 < expo (Sk26t.corr γ) := S02C9.expo_gt ⟨by linarith [hρ.1], hρ.2⟩
  filter_upwards [h5, ae_restrict_mem measurableSet_Ioi] with l h6 hl
  have hl0 : 0 < l := one_pos.trans hl
  have h7 := (mul_eq_zero.1 h6).resolve_left (ENNReal.ofReal_pos.2 (by
    rw [Real.one_rpow, mul_one]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos hl0 _))).ne'
  rw [ae_iff]
  rwa [Function.comp_apply, Measure.map_apply measurable_prodMk_left hBm] at h7

theorem mul_cancel_law {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) (μ : Measure ℝ≥0∞) : (μ.map fun x => c * x).map (fun x => c⁻¹ * x) = μ := by
  rw [Measure.map_map (measurable_const_mul _) (measurable_const_mul _),
    show ((fun x => c⁻¹ * x) ∘ fun x => c * x) = id from funext fun x => ENNReal.inv_mul_cancel_left h0 h1, Measure.map_id]

/-- **The area at perimeter `l` has the law of the lifetime at size `l`**, for every `l > 0`. -/
theorem area_eq_life (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {l : ℝ} (hl : 0 < l) :
    (diskAt γ 2 l).map (fun g => qArea γ g univ) = (coneExc σ (Sk26t.corr γ) (0, l)).map fun q => (q.2 : ℝ≥0∞) := by
  have hγ' := (range_facts hγ).1
  have hρ := corr_mem hγ
  obtain ⟨Ψ, hm, H⟩ := MoT.S26TR7.n26_Tr7 γ hγ
  have hΨ : Decodes γ P h ξ Ψ := ⟨hm, (H P h ξ hS.coupled).mono fun x hx a b hg => (hx a b hg).1⟩
  have h1 := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi zero_le_one) (MoT.S26TR15.n26_Tr15a hγ hS .right hΨ)
  have : NeZero (volume.restrict (Ioi (1 : ℝ))) := ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]; exact ENNReal.top_ne_zero⟩
  obtain ⟨l₀, h2, h3, h4⟩ := (h1.and ((area_life hγ hS hΨ).and (ae_restrict_mem measurableSet_Ioi))).exists
  have h0 : 0 < l₀ := one_pos.trans h4
  have h5 := (area_of_rooted hγ' (F := fun q => (Ψ q).1) (measurable_fst.comp hm) h2).symm.trans (Measure.map_congr h3)
  rw [area_seed hγ' h0, show jumpVec .right l₀ = (0, l₀) from rfl, life_scale hS.pos hρ h0] at h5
  have hc : ENNReal.ofReal (l₀ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h6 := congrArg (Measure.map fun x => (ENNReal.ofReal (l₀ ^ 2))⁻¹ * x) h5
  rw [mul_cancel_law hc ENNReal.ofReal_ne_top, mul_cancel_law hc ENNReal.ofReal_ne_top] at h6
  rw [area_seed hγ' hl, h6, ← life_scale hS.pos hρ hl]

/-- **26.Tr16, the area at perimeter `l`** (; text 558-574). -/
theorem n26_Tr16 (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {l : ℝ} (hl : 0 < l) :
    (diskAt γ 2 l).map (fun g => qArea γ g univ) =
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t =>
        ENNReal.ofReal (Sk24.lifeDens (4 / γ ^ 2) ‖whiten σ (Sk26t.corr γ) (0, l)‖ t)).map ENNReal.ofReal := by
  rw [area_eq_life hγ hS hl, life_map hS.pos (corr_mem hγ) hl, expo_corr hγ]; rfl

/-- A sample exists (as `Sk26tJoin.exists_sample`, without the join files). -/
theorem exists_sample (hγ : γ ∈ Ioo (√2) 2) : ∃ (P : Measure (PlaneField × Contour)) (σ : ℝ) (ℓ : ℝ≥0 → PlaneField × Contour → ℝ≥0),
    Sample γ σ P Prod.fst Prod.snd ℓ := by
  obtain ⟨hγ', h2, h4⟩ := range_facts hγ
  obtain ⟨P, hC⟩ := exists_coupled hγ'
  have := hC.prob
  obtain ⟨v, hv, H⟩ := MoT.Sk22.join1_10 γ hγ'
  have hr := (correlation_mem hγ').2
  have h3 := (H P _ _ hC).1.rescale (v := v⁻¹) (by positivity)
  simp only [mul_inv_cancel_left₀ hv.ne'] at h3
  have hσ : 0 < 1 * √v⁻¹ := by positivity
  have hZ := S31B1.planar_of_pair h3 (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  have hK : 4 < kappa' γ ∧ kappa' γ < 8 := by
    unfold kappa'
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨ℓ, k1, k2, k3, -⟩ := MoT.Sk02x.join1_13 hK hσ hZ
  rw [(correlation_mem hγ').1] at hZ
  rw [show kappa' γ / 8 = 2 / γ ^ 2 by unfold kappa'; ring] at k3
  exact ⟨P, _, ℓ, hC, hσ, hZ, k1, k2, k3⟩

/-- **26.Tr16, scaling and moments** (; text 569-574). -/
theorem n26_Tr16b (hγ : γ ∈ Ioo (√2) 2) :
    (∀ l : ℝ, 0 < l → (diskAt γ 2 l).map (fun g => qArea γ g univ) =
      (diskAt γ 2 1).map fun g => ENNReal.ofReal (l ^ 2) * qArea γ g univ) ∧
    (∀ q : ℝ, 0 < q → q < 4 / γ ^ 2 → ∫⁻ g, qArea γ g univ ^ q ∂diskAt γ 2 1 < ⊤) ∧
    ∀ c : ℝ≥0∞, diskAt γ 2 1 {g | qArea γ g univ = c} = 0 := by
  have hγ' := (range_facts hγ).1
  have hA := measurable_area γ
  obtain ⟨P, σ, ℓ, hS⟩ := exists_sample hγ
  have h1 : (diskAt γ 2 1).map (fun g => qArea γ g univ) = (densLaw (4 / γ ^ 2) ‖whiten σ (Sk26t.corr γ) (0, 1)‖).map ENNReal.ofReal :=
    n26_Tr16 hγ hS one_pos
  refine ⟨fun l hl => ?_, fun q hq hq' => ?_, fun c => ?_⟩
  · have h2 := area_seed hγ' one_pos
    simp only [one_pow, ENNReal.ofReal_one, one_mul, Measure.map_id'] at h2
    rw [area_seed hγ' hl, ← h2, Measure.map_map (measurable_const_mul _) hA]; rfl
  · have h2 := dens_moment (r := ‖whiten σ (Sk26t.corr γ) (0, 1)‖) hq' hq (whiten_pos hS.pos one_pos)
    rwa [← h1, lintegral_map (f := fun x : ℝ≥0∞ => x ^ q) (measurable_id.pow_const q) hA] at h2
  · have h2 := dens_atom (4 / γ ^ 2) ‖whiten σ (Sk26t.corr γ) (0, 1)‖ c
    rwa [← h1, Measure.map_apply hA (measurableSet_singleton c)] at h2

end MoT.S26TR16
