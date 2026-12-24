import MoT.S22G8G
import MoT.S22G8I

/-!
# 22.G8, part N: the pairing for the charts `D e^z` is negative as long as the test lies to the left of zero
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S22G8
open Sec22 S03F3 S04L4

/-- The inverse of the chart `D e^z`. -/
def trans (D : ℝ) (ω : ℂ) : ℂ := ω - Real.log D

theorem trans_re (D : ℝ) (ω : ℂ) : (trans D ω).re = ω.re - Real.log D := by simp [trans]
theorem trans_im (D : ℝ) (ω : ℂ) : (trans D ω).im = ω.im := by simp [trans]
theorem deriv_trans (D : ℝ) : deriv (trans D) = fun _ => 1 := by
  funext ω; exact ((hasDerivAt_id ω).sub_const _).deriv

theorem back_trans {D : ℝ} (hD : 0 < D) : Back (fun z => (D : ℂ) * Complex.exp z) (trans D) (1 + Real.log D) 1 |Real.log D| where
  conf := by
    have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
    have hc := conf_strip (V := farStrip) fun z hz => hz.2
    refine ⟨hc.diff.const_mul _, fun z hz w hw h => hc.inj hz hw (mul_left_cancel₀ hD' h), fun z hz => ?_⟩
    have h1 : 0 < (Complex.exp z).im := hc.maps hz
    show 0 < ((D : ℂ) * Complex.exp z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hD h1
  one := le_rfl
  dF := (differentiable_id.sub_const _).differentiableOn
  near ω _ := by rw [deriv_trans]; norm_num
  snd ω _ := by rw [deriv_trans, deriv_const, norm_zero]; norm_num
  re ω _ := by rw [trans_re, sub_sub_cancel_left, abs_neg]
  im0 ω _ h := by rw [trans_im, h]
  impi ω _ h := by rw [trans_im, h]
  maps ω _ h := by rwa [trans_im]
  inv ω _ _ := by
    show (D : ℂ) * Complex.exp (trans D ω) = _
    rw [trans, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hD, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hD.ne')]
  back z hz hz' := ⟨z + Real.log D, by simpa using hz, by simpa using hz', by simp [trans]⟩

/-- The nonconstant cosines have mean zero over the section. -/
theorem cos_mean (m : ℕ) : ∫ v in Ioo 0 π, Real.cos (((m : ℝ) + 1) * v) = 0 := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm, integral_cos]
  have := Real.sin_nat_mul_pi (m + 1); push_cast at this
  rw [this]; simp

theorem lat_trans (a : ℕ → C(ℝ, ℝ)) (ρ C : ℝ) (ϕ : ℝ → ℝ) (T D : ℝ) : latPart a ρ C ϕ T (trans D) = 0 := by
  unfold latPart
  refine (tsum_congr fun m => ?_).trans tsum_zero
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have e0 : modeInt (a m) m ρ C ϕ T (fun _ => 1) (trans D) = ∫ p in rng ρ C T ×ˢ Ioo 0 π,
      (a m p.1 * (ϕ (p.1 - Real.log D - T) * π⁻¹)) * Real.cos (((m : ℝ) + 1) * p.2) := by
    refine (hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding _ (box ρ C T)).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show a m p.1 * Real.cos (((m : ℝ) + 1) * p.2) * moved ϕ T (fun _ => 1) (trans D) (pnt p.1 p.2) = _
    unfold moved
    rw [trans_re, deriv_trans]
    show _ * (ϕ (p.1 - Real.log D - T) * 1 / π * Complex.normSq 1) = _
    rw [map_one]; ring
  rw [e0, Measure.volume_eq_prod, setIntegral_prod_mul (fun u => a m u * (ϕ (u - Real.log D - T) * π⁻¹)) (fun v => Real.cos (((m : ℝ) + 1) * v)),
    cos_mean, mul_zero]

theorem rad_trans {γ : ℝ} {X : C(ℝ, ℝ)} (hX : ∀ x < 0, X x < 0) {ϕ : ℝ → ℝ} (hϕ : IsBump ϕ) {T D : ℝ} (hT : 1 ≤ T) (hD : 0 < D)
    (hTD : T + 1 + Real.log D ≤ 0) : radPart γ X (1 + Real.log D) |Real.log D| ϕ T (trans D) < 0 := by
  have h := back_trans hD
  set μ := (volume : Measure ℂ).restrict (box (1 + Real.log D) |Real.log D| T)
  set g : ℂ → ℝ := fun ω => -(radW γ X (trans D) ω * moved ϕ T (fun _ => 1) (trans D) ω) with hg
  have hW : ∀ ω, radW γ X (trans D) ω = X ω.re := fun ω => by simp [radW, deriv_trans]
  have hneg : ∀ ω, moved ϕ T (fun _ => 1) (trans D) ω ≠ 0 → X ω.re < 0 := fun ω hne => by
    have h0 : ϕ ((trans D ω).re - T) ≠ 0 := fun h0 => hne (by unfold moved; rw [h0, zero_mul, zero_div, zero_mul])
    have h1 := bump_zero hϕ h0
    rw [trans_re] at h1
    exact hX _ (by linarith [h1.2])
  have h0 : ∀ ω, 0 ≤ g ω := fun ω => by
    show 0 ≤ -(_ * _)
    rw [hW]
    by_cases hne : moved ϕ T (fun _ => 1) (trans D) ω = 0
    · rw [hne, mul_zero, neg_zero]
    · rw [← neg_mul]
      exact mul_nonneg (neg_nonneg.2 (hneg ω hne).le) (moved_nonneg hϕ (fun _ => zero_le_one) ω)
  have hi : Integrable g μ := (int_weight (T := T) h hϕ (cont_radW h γ X) (bdd_radW h γ X) continuous_const fun _ => ⟨zero_le_one, le_rfl⟩).neg
  have e : radPart γ X (1 + Real.log D) |Real.log D| ϕ T (trans D) = -∫ ω, g ω ∂μ := by rw [hg, integral_neg, neg_neg]; rfl
  rw [e, neg_lt_zero]
  refine lt_of_le_of_ne (integral_nonneg h0) fun h1 => ?_
  have h2 := (integral_eq_zero_iff_of_nonneg h0 hi).1 h1.symm
  have h3 : ∫ ω, moved ϕ T (fun _ => 1) (trans D) ω ∂μ = 0 := by
    rw [← integral_zero ℂ ℝ (μ := μ)]
    refine integral_congr_ae (h2.mono fun ω hω => ?_)
    by_contra hne
    have h4 : -(radW γ X (trans D) ω * moved ϕ T (fun _ => 1) (trans D) ω) = 0 := hω
    rw [hW] at h4
    exact mul_ne_zero (hneg ω hne).ne hne (neg_eq_zero.1 h4)
  have h5 : ∫ ω, moved ϕ T (fun _ => 1) (trans D) ω ∂μ = 1 := mass_one h hϕ hT
  rw [h3] at h5; exact zero_ne_one h5

/-- The radial path is negative to the left of zero, and it is locally integrable in the plane. -/
theorem neg_aux (γ : ℝ) {d : ℝ} (hd : 0 ≤ d) : ∀ᵐ h ∂((radF 2 d).prod (gaussField hWin latH)).map (fieldOf γ),
    ∀ ϕ, IsBump ϕ → ∀ T D : ℝ, 1 ≤ T → 0 < D → T + 1 + Real.log D ≤ 0 →
      ∃ l, l < 0 ∧ SecPair ϕ T (chg γ farStrip (fun z => (D : ℂ) * Complex.exp z) h) l := by
  obtain ⟨Ψ, mΨ, hl, hcos⟩ := modes_half
  have hmp : MeasurePreserving (Prod.map two id) (((Lev.driftLaw 2 d 0).prod (Lev.condPosLaw 2 d)).prod (gaussField hWin latH))
      ((radF 2 d).prod (gaussField hWin latH)) := (mp_two _ _).prod (MeasurePreserving.id _)
  rw [← hmp.map_eq, Measure.map_map (measurable_fieldOf γ) hmp.measurable]
  refine ae_map_of_ae ((measurable_fieldOf γ).comp hmp.measurable) ?_
  have h1 : ∀ᵐ q ∂((Lev.driftLaw 2 d 0).prod (Lev.condPosLaw 2 d)).prod (gaussField hWin latH), Gd q.1.1 q.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_Gd two_pos hd)
  have h2 : ∀ᵐ q ∂((Lev.driftLaw 2 d 0).prod (Lev.condPosLaw 2 d)).prod (gaussField hWin latH), Tme (two q.1) :=
    Measure.quasiMeasurePreserving_fst.ae ((mp_two _ _).quasiMeasurePreserving.ae (ae_tme_F zero_le_two d))
  have h4 := ae_bounded
  rw [← hl] at h4
  have h5 : ∀ᵐ Y ∂gaussField hWin latH, CosSeries (Ψ Y) Y ∧ Bounded (Ψ Y) := hcos.and (ae_of_ae_map mΨ.aemeasurable h4)
  have h3 : ∀ᵐ q ∂((Lev.driftLaw 2 d 0).prod (Lev.condPosLaw 2 d)).prod (gaussField hWin latH), CosSeries (Ψ q.2) q.2 ∧ Bounded (Ψ q.2) :=
    Measure.quasiMeasurePreserving_snd.ae h5
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3 ϕ hϕ T D hT hD hTD
  have hneg : ∀ x < 0, two q.1 x < 0 := fun x hx => by
    rw [show two q.1 x = -q.1.2 (-x).toNNReal from two_nonpos hq1.p0 hx.le, neg_lt_zero]
    exact hq1.pos _ (Real.toNNReal_pos.2 (by linarith))
  obtain ⟨R, hR⟩ := exists_nat_ge (T + 1 + |Real.log D|)
  obtain ⟨A, hA0, hs, hA⟩ := hq3.2 R
  have e : (fieldOf γ ∘ Prod.map two id) q = radField γ (two q.1) q.2 := ite_eq_left hq2
  have hp := pairing (back_trans hD) (abs_nonneg _) hϕ hT γ hq3.1 hq2 hA0 hs fun n u hu =>
    hA n u ⟨by linarith [hu.1, abs_nonneg (Real.log D)], by linarith [hu.2]⟩
  rw [lat_trans, zero_add, ← e] at hp
  exact ⟨_, rad_trans hneg hϕ hT hD hTD, hp⟩

end MoT.S22G8
