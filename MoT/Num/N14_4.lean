import MoT.Num.N14_4A

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- The field `G_1 - β log|z| + c K_1(·,x)`, `eq:contactinsert`. -/
def insertLaw (γ w x : ℝ) : Measure HField :=
  (modelH (w / γ)).map fun h => h + regular hWin fun z => cExp γ w * S03F1.pinKer S03F1.kerH S03F1.semi z (x : ℂ)

/-- **14.4.** The contact Palm law `eq:contactpalm`: the curve has the disintegration of `P(dη) Λ_E(dx)` (with the weight of the
log singularity), the field is independent of the curve given `x` with the law `insertLaw`, the total mass is `C/a` and `x` has the
density `a x^{a-1}`. `C` is the constant of 14.3. -/
theorem n14_4 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (C : ℝ) (hC : 0 < C)
    (hden : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ a, lam γ w (Ioi 0) (contacts a) 1 ((Iio 1).indicator φ) ∂fwdLaw γ w =
        ∫⁻ x in Ioo 0 1, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w)))) :
    (∀ F : Stage → HField → ℝ → ℝ≥0∞, Measurable (fun p : Stage × HField × ℝ => F p.1 p.2.1 p.2.2) →
      ∫⁻ a, ∫⁻ h, ∫⁻ x in Ioo 0 1, F a h x ∂mLim γ w (Ioi 0) (contacts a) h ∂modelH (w / γ) ∂fwdLaw γ w =
        ∫⁻ a, lam γ w (Ioi 0) (contacts a) 1 ((Ioo 0 1).indicator fun x =>
          ENNReal.ofReal (x ^ (-(cExp γ w * (w / γ)))) * ∫⁻ h, F a h x ∂insertLaw γ w x) ∂fwdLaw γ w) ∧
    ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ a, ∫⁻ h, ∫⁻ x in Ioo 0 1, φ x ∂mLim γ w (Ioi 0) (contacts a) h ∂modelH (w / γ) ∂fwdLaw γ w =
        ∫⁻ x in Ioo 0 1, φ x * ENNReal.ofReal (C * x ^ (aExp γ w - 1)) := by
  have h1 := (n14_1 hγ hw hw').2.1 1 one_pos
  have hmeas : ∀ᵐ a ∂fwdLaw γ w, AEMeasurable (fun G => mLim γ w (Ioi 0) (contacts a) G) mu0 := by
    obtain ⟨g, hg, hfg⟩ := h1.1
    have hp : ∀ᵐ p ∂(fwdLaw γ w).prod mu0, mLim γ w (Ioi 0) (contacts p.1) p.2 = g p := hfg
    have h : ∀ᵐ a ∂fwdLaw γ w, ∀ᵐ G ∂mu0, mLim γ w (Ioi 0) (contacts a) G = g (a, G) :=
      Measure.ae_ae_of_ae_prod hp
    filter_upwards [h] with a ha
    exact ⟨fun G => g (a, G), hg.comp measurable_prodMk_left, ha⟩
  have hlim : ∀ᵐ a ∂fwdLaw γ w, ∀ᵐ G ∂mu0,
      IsCountLimit γ w (Ioi 0) (contacts a) G (mLim γ w (Ioi 0) (contacts a) G) := by
    have h := Measure.ae_ae_of_ae_prod (show ∀ᵐ p ∂(fwdLaw γ w).prod mu0,
      IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 (mLim γ w (Ioi 0) (contacts p.1) p.2) from
      h1.2.mono fun _ hp => hp.1)
    exact h
  have hfin : ∀ᵐ a ∂fwdLaw γ w, ∀ n, ∫⁻ G, mLim γ w (Ioi 0) (contacts a) G (In n) ∂mu0 < ⊤ := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨b0, b1, b2⟩ := In_bounds n
    have h := n14_2 hγ hw hw' (R := 1) b0 b1 b2
    have hm : AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2 (In n))
        ((fwdLaw γ w).prod mu0) := h.1
    have ht : ∫⁻ p, mLim γ w (Ioi 0) (contacts p.1) p.2 (In n) ∂(fwdLaw γ w).prod mu0 < ⊤ := h.2
    rw [lintegral_prod _ hm] at ht
    exact ae_lt_top' hm.lintegral_prod_right' ht.ne
  have hedge : ∀ᵐ G ∂mu0, S03A2.EdgeWeyl γ {0}ᶜ G :=
    S03A2.edge_class hγ hWin {0}ᶜ mu0 S04L5.flat0 (S15A52.edge_pin hγ S03F1.semi_isPin)
  obtain ⟨uR, huR⟩ : ∃ v : HField, v = regular hWin fun z => -(w / γ) * Real.log ‖z‖ := ⟨_, rfl⟩
  have hmod : modelH (w / γ) = mu0.map (shiftEq uR) := by rw [huR]; rfl
  have hu : ContinuousOn (fun z : ℂ => -(w / γ) * Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) := by
    refine continuousOn_const.mul (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 ?_)
    rcases hz with h | ⟨x, hx, rfl⟩
    · intro h0
      have := S03F1.mem_half.1 h
      rw [h0] at this
      simp at this
    · exact Complex.ofReal_ne_zero.2 hx
  have part1 : ∀ F : Stage → HField → ℝ → ℝ≥0∞, Measurable (fun p : Stage × HField × ℝ => F p.1 p.2.1 p.2.2) →
      ∫⁻ a, ∫⁻ h, ∫⁻ x in Ioo 0 1, F a h x ∂mLim γ w (Ioi 0) (contacts a) h ∂modelH (w / γ) ∂fwdLaw γ w =
        ∫⁻ a, lam γ w (Ioi 0) (contacts a) 1 ((Ioo 0 1).indicator fun x =>
          ENNReal.ofReal (x ^ (-(cExp γ w * (w / γ)))) * ∫⁻ h, F a h x ∂insertLaw γ w x) ∂fwdLaw γ w := by
    intro F hF
    refine lintegral_congr_ae ?_
    filter_upwards [hmeas, hlim, hfin] with a am al af
    have hFa : Measurable fun q : HField × ℝ => F a q.1 q.2 := hF.comp measurable_prodMk_left
    obtain ⟨H, hHd⟩ : ∃ H : HField × ℝ → ℝ≥0∞, H = fun q =>
        ENNReal.ofReal (q.2 ^ (-(cExp γ w * (w / γ)))) * F a (q.1 + uR) q.2 := ⟨_, rfl⟩
    have hH : Measurable H := by
      rw [hHd]
      exact (measurable_snd.pow_const _).ennreal_ofReal.mul
        (hFa.comp (((meas_add uR).comp measurable_fst).prodMk measurable_snd))
    have hgood := al.and hedge
    have L : ∫⁻ h, ∫⁻ x in Ioo 0 1, F a h x ∂mLim γ w (Ioi 0) (contacts a) h ∂modelH (w / γ) =
        ∫⁻ G, ∫⁻ x in Ioo 0 1, H (G, x) ∂mLim γ w (Ioi 0) (contacts a) G ∂mu0 := by
      rw [hmod, lintegral_map_equiv]
      refine lintegral_congr_ae ?_
      filter_upwards [hgood] with G hG
      have hW := weyl_shift hγ hw hw' (contacts a) G hG.1 hG.2 _ hu
      rw [← huR] at hW
      show ∫⁻ x in Ioo 0 1, F a (G + uR) x ∂mLim γ w (Ioi 0) (contacts a) (G + uR) = _
      have hd : Measurable fun x : ℝ =>
          ENNReal.ofReal (Real.exp (cExp γ w * (-(w / γ) * Real.log ‖(x : ℂ)‖))) :=
        (Real.measurable_exp.comp ((((Complex.continuous_ofReal.measurable.norm).log).const_mul _).const_mul
          _)).ennreal_ofReal
      have hf : Measurable fun x : ℝ => F a (G + uR) x := hFa.comp measurable_prodMk_left
      rw [hW, setLIntegral_withDensity_eq_setLIntegral_mul _ hd hf measurableSet_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have e : Real.exp (cExp γ w * (-(w / γ) * Real.log ‖(x : ℂ)‖)) = x ^ (-(cExp γ w * (w / γ))) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le, Real.rpow_def_of_pos hx.1]
        congr 1; ring
      simp only [Pi.mul_apply, hHd, e]
    have R : lam γ w (Ioi 0) (contacts a) 1 ((Ioo 0 1).indicator fun x =>
          ENNReal.ofReal (x ^ (-(cExp γ w * (w / γ)))) * ∫⁻ h, F a h x ∂insertLaw γ w x) =
        ∫⁻ G, ∫⁻ x in Ioo 0 1, (∫⁻ G', H (G' + Sx (cExp γ w) x, x) ∂mu0)
          ∂mLim γ w (Ioi 0) (contacts a) G ∂mu0 := by
      have K : ∀ x : ℝ, ENNReal.ofReal (x ^ (-(cExp γ w * (w / γ)))) * ∫⁻ h, F a h x ∂insertLaw γ w x =
          ∫⁻ G', H (G' + Sx (cExp γ w) x, x) ∂mu0 := by
        intro x
        have hi : insertLaw γ w x = (modelH (w / γ)).map (shiftEq (Sx (cExp γ w) x)) := rfl
        rw [hi, lintegral_map_equiv, hmod, lintegral_map_equiv, hHd,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun G => ?_
        show _ * F a (G + uR + Sx (cExp γ w) x) x = _ * F a (G + Sx (cExp γ w) x + uR) x
        rw [add_right_comm]
      simp only [K]
      unfold lam
      rw [Real.one_rpow, ENNReal.ofReal_one, one_mul]
      simp only [lintegral_indicator measurableSet_Ioo]
      rfl
    rw [L, R]
    exact palm hγ hw hw' (contacts a) am hgood af H hH
  refine ⟨part1, fun φ hφ => ?_⟩
  rw [part1 (fun _ _ x => φ x) (hφ.comp (measurable_snd.comp measurable_snd))]
  have hp : ∀ x : ℝ, ∫⁻ _ : HField, φ x ∂insertLaw γ w x = φ x := by
    intro x
    have : insertLaw γ w x univ = 1 := by
      have hi : insertLaw γ w x = (modelH (w / γ)).map (shiftEq (Sx (cExp γ w) x)) := rfl
      rw [hi, MeasurableEquiv.map_apply, preimage_univ, hmod, MeasurableEquiv.map_apply, preimage_univ,
        measure_univ]
    rw [lintegral_const, this, mul_one]
  simp only [hp]
  obtain ⟨φ', hφ'⟩ : ∃ φ' : ℝ → ℝ≥0∞, φ' = (Ioo 0 1).indicator fun x =>
      ENNReal.ofReal (x ^ (-(cExp γ w * (w / γ)))) * φ x := ⟨_, rfl⟩
  have hφ'm : Measurable φ' := by
    rw [hφ']
    exact ((measurable_id.pow_const _).ennreal_ofReal.mul hφ).indicator measurableSet_Ioo
  have hi : (Iio 1).indicator φ' = φ' := by
    rw [hφ', indicator_indicator, inter_eq_self_of_subset_right Ioo_subset_Iio_self]
  have h := hden φ' hφ'm
  rw [hi] at h
  rw [← hφ', h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have e : -(cExp γ w * (w / γ)) + -(qExp γ w) = aExp γ w - 1 := by
    have : γ ≠ 0 := ne_of_gt hγ.1
    unfold qExp dExp cExp aExp
    field_simp
    ring
  show φ' x * _ = _
  rw [hφ', indicator_of_mem hx, mul_comm (ENNReal.ofReal _) (φ x), mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.1.le _), mul_left_comm, ← Real.rpow_add hx.1, e]

end MoT.N14
