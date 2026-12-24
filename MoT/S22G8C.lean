import MoT.S22G8B

/-!
# 22.G8, part C: one integration by parts in the angle

The variation of the cutoff in `y` is at most two, whatever its width. So the `m`-th cosine integral of the moved test over a vertical
section is at most `const/m`, uniformly in the cutoff. This replaces the two integrations by parts of the text.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped Real

namespace MoT.S22G8
open Sec22

variable {f F : ℂ → ℂ} {ρ t₀ C : ℝ}

/-- The point `u + i v`. -/
def pnt (u v : ℝ) : ℂ := ⟨u, v⟩

theorem pnt_eq (u v : ℝ) : pnt u v = u + v * Complex.I := by
  apply Complex.ext <;> simp [pnt]

theorem hasDerivAt_pnt (u v : ℝ) : HasDerivAt (pnt u) Complex.I v := by
  have h : HasDerivAt (fun v : ℝ => (u : ℂ) + v * Complex.I) Complex.I v := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I).const_add (u : ℂ)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => pnt_eq u v)

theorem line_deriv {g : ℂ → ℂ} {u v : ℝ} (hg : DifferentiableAt ℂ g (pnt u v)) :
    HasDerivAt (fun v => (g (pnt u v)).re) (-(deriv g (pnt u v)).im) v ∧
      HasDerivAt (fun v => (g (pnt u v)).im) (deriv g (pnt u v)).re v := by
  have h := hg.hasDerivAt.scomp v (hasDerivAt_pnt u v)
  constructor
  · have := (Complex.reCLM.hasFDerivAt (x := g (pnt u v))).comp_hasDerivAt v h
    exact this.congr_deriv (by simp)
  · have := (Complex.imCLM.hasFDerivAt (x := g (pnt u v))).comp_hasDerivAt v h
    exact this.congr_deriv (by simp)

theorem open_right (ρ : ℝ) : IsOpen {ω : ℂ | ρ < ω.re} := isOpen_lt continuous_const Complex.continuous_re

theorem Back.dF' (h : Back f F ρ t₀ C) : DifferentiableOn ℂ (deriv F) {ω | ρ < ω.re} := h.dF.deriv (open_right ρ)
theorem Back.cF'' (h : Back f F ρ t₀ C) : ContinuousOn (deriv (deriv F)) {ω | ρ < ω.re} :=
  (h.dF'.deriv (open_right ρ)).continuousOn

theorem abs_combo {M a b l r N p x y z L R : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) (hl : 0 ≤ l ∧ l ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hN : 0 ≤ N ∧ N ≤ 9 / 4) (hp : p = 1 / π) (hx : |x| ≤ 3 / 2) (hy : 0 ≤ y) (hL : 0 ≤ L) (hR : R ≤ 0) (hz : |z| ≤ 12) :
    |((b * x * (l * r) + a * (L * y * r + l * (R * y))) * p * N + a * (l * r) * p * z)| ≤ M * (16 + 3 * (L * y) - 3 * (R * y)) := by
  have hπ : 0 ≤ p ∧ p ≤ 1 / 3 := by
    subst hp
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le⟩
  have hlr : 0 ≤ l * r ∧ l * r ≤ 1 := ⟨mul_nonneg hl.1 hr.1, by nlinarith [hl.1, hl.2, hr.1, hr.2]⟩
  have hLy := mul_nonneg hL hy
  have hRy : 0 ≤ -(R * y) := by nlinarith
  have h1 : |b * x * (l * r)| ≤ M * (3 / 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hlr.1]
    calc _ ≤ |b| * |x| * 1 := by gcongr; exact hlr.2
      _ ≤ _ := by rw [mul_one]; gcongr
  have h2 : |L * y * r + l * (R * y)| ≤ L * y - R * y := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hLy hr.1), show l * (R * y) = -(l * (-(R * y))) by ring, abs_neg, abs_of_nonneg (mul_nonneg hl.1 hRy)]
    nlinarith [hl.2, hr.2]
  have h3 : |a * (L * y * r + l * (R * y))| ≤ M * (L * y - R * y) := by
    rw [abs_mul]; exact mul_le_mul ha h2 (abs_nonneg _) hM
  have h4 : |(b * x * (l * r) + a * (L * y * r + l * (R * y))) * p * N| ≤ (M * (3 / 2) + M * (L * y - R * y)) * (1 / 3) * (9 / 4) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hπ.1, abs_of_nonneg hN.1]
    have h5 := (abs_add_le (b * x * (l * r)) (a * (L * y * r + l * (R * y)))).trans (add_le_add h1 h3)
    have h6 : 0 ≤ M * (3 / 2) + M * (L * y - R * y) := (abs_nonneg _).trans h5
    exact mul_le_mul (mul_le_mul h5 hπ.2 hπ.1 h6) hN.2 hN.1 (by positivity)
  have h7 : |a * (l * r) * p * z| ≤ M * 1 * (1 / 3) * 12 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hπ.1, abs_of_nonneg hlr.1]
    refine mul_le_mul (mul_le_mul (mul_le_mul ha hlr.2 hlr.1 hM) hπ.2 hπ.1 (by positivity)) hz (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h4 h7).trans ?_)
  have h8 : 0 ≤ M * (L * y - R * y) := mul_nonneg hM (by linarith)
  nlinarith

/-- **The cosine integrals of the moved test**, uniformly in the cutoff. -/
theorem cos_bound (h : Back f F ρ t₀ C) {ϕ : ℝ → ℝ} (hϕ : IsBump ϕ) {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ x, |ϕ x| ≤ M) (h1 : ∀ x, |deriv ϕ x| ≤ M)
    (T : ℝ) (n m : ℕ) {u : ℝ} (hu : ρ < u) :
    |∫ v in (0 : ℝ)..π, Real.cos (((m : ℝ) + 1) * v) * moved ϕ T (edgeCut n) F (pnt u v)| ≤ 60 * M / ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hin : ∀ v, pnt u v ∈ {ω : ℂ | ρ < ω.re} := fun v => hu
  have hnh : ∀ v, {ω : ℂ | ρ < ω.re} ∈ 𝓝 (pnt u v) := fun v => (open_right ρ).mem_nhds (hin v)
  have cp : Continuous (pnt u) := continuous_iff_continuousAt.2 fun v => (hasDerivAt_pnt u v).continuousAt
  have c0 : Continuous fun v => F (pnt u v) := h.dF.continuousOn.comp_continuous cp hin
  have c1 : Continuous fun v => deriv F (pnt u v) := h.dF'.continuousOn.comp_continuous cp hin
  have c2 : Continuous fun v => deriv (deriv F) (pnt u v) := h.cF''.comp_continuous cp hin
  have d0 := fun v => line_deriv (h.dF.differentiableAt (hnh v))
  have d1 := fun v => line_deriv (h.dF'.differentiableAt (hnh v))
  have hϕ1 : ContDiff ℝ 1 ϕ := hϕ.smooth.of_le (by simp)
  have eϕ : ∀ x, HasDerivAt ϕ (deriv ϕ x) x := fun x => (hϕ1.differentiable one_ne_zero x).hasDerivAt
  have eL : ∀ x, HasDerivAt (cutL n) (deriv (cutL n) x) x := fun x => ((smooth_cutL n).differentiable one_ne_zero x).hasDerivAt
  have eR : ∀ x, HasDerivAt (cutR n) (deriv (cutR n) x) x := fun x => ((smooth_cutR n).differentiable one_ne_zero x).hasDerivAt
  have cϕ := hϕ1.continuous_deriv le_rfl
  have cL := (smooth_cutL n).continuous_deriv le_rfl
  have cR := (smooth_cutR n).continuous_deriv le_rfl
  set q : ℝ → ℝ := fun v => moved ϕ T (edgeCut n) F (pnt u v) with hq
  set X := fun v => (F (pnt u v)).re - T with hX
  set Y := fun v => (F (pnt u v)).im with hY
  set D := fun v => deriv F (pnt u v) with hD
  set E := fun v => deriv (deriv F) (pnt u v) with hE
  set q' : ℝ → ℝ := fun v => ((deriv ϕ (X v) * -(D v).im * (cutL n (Y v) * cutR n (Y v)) +
      ϕ (X v) * (deriv (cutL n) (Y v) * (D v).re * cutR n (Y v) + cutL n (Y v) * (deriv (cutR n) (Y v) * (D v).re))) * (1 / π) *
        Complex.normSq (D v) +
      ϕ (X v) * (cutL n (Y v) * cutR n (Y v)) * (1 / π) *
        (2 * ((D v).re * -(E v).im) + 2 * ((D v).im * (E v).re))) with hq'
  have hder : ∀ v, HasDerivAt q (q' v) v := fun v => by
    have g1 : HasDerivAt (fun v => ϕ (X v)) (deriv ϕ (X v) * -(D v).im) v := (eϕ _).comp v ((d0 v).1.sub_const T)
    have g2 : HasDerivAt (fun v => cutL n (Y v)) (deriv (cutL n) (Y v) * (D v).re) v := (eL _).comp v (d0 v).2
    have g3 : HasDerivAt (fun v => cutR n (Y v)) (deriv (cutR n) (Y v) * (D v).re) v := (eR _).comp v (d0 v).2
    have g4 : HasDerivAt (fun v => Complex.normSq (D v)) (2 * ((D v).re * -(E v).im) + 2 * ((D v).im * (E v).re)) v := by
      have := ((d1 v).1.mul (d1 v).1).add ((d1 v).2.mul (d1 v).2)
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_deriv ?_
      · exact Complex.normSq_apply _
      · simp only [hD, hE]; ring
    refine (((g1.mul (g2.mul g3)).mul_const (1 / π)).mul g4).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    show ϕ _ * edgeCut n _ / π * _ = ϕ _ * (_ * _) * (1 / π) * _
    rw [edgeCut_eq, div_eq_mul_one_div]
  have kX : Continuous X := (Complex.continuous_re.comp c0).sub continuous_const
  have kY : Continuous Y := Complex.continuous_im.comp c0
  have kq' : Continuous q' := by
    have a1 := cϕ.comp kX
    have a2 := hϕ1.continuous.comp kX
    have a3 := cL.comp kY
    have a4 := cR.comp kY
    have a5 := (smooth_cutL n).continuous.comp kY
    have a6 := (smooth_cutR n).continuous.comp kY
    have b1 := Complex.continuous_re.comp c1
    have b2 := Complex.continuous_im.comp c1
    have b3 := Complex.continuous_re.comp c2
    have b4 := Complex.continuous_im.comp c2
    have b5 := Complex.continuous_normSq.comp c1
    exact ((((a1.mul b2.neg).mul (a5.mul a6)).add (a2.mul (((a3.mul b1).mul a6).add (a5.mul (a4.mul b1))))).mul continuous_const |>.mul b5).add
      (((a2.mul (a5.mul a6)).mul continuous_const).mul ((continuous_const.mul (b1.mul b4.neg)).add (continuous_const.mul (b2.mul b3))))
  set b : ℝ → ℝ := fun v => M * (16 + 3 * (deriv (cutL n) (Y v) * (D v).re) - 3 * (deriv (cutR n) (Y v) * (D v).re)) with hb
  have hDn : ∀ v, ‖D v‖ ≤ 3 / 2 ∧ 0 ≤ (D v).re := fun v => by
    have h2 := h.near _ (hin v)
    have h3 := norm_le_norm_add_norm_sub' (D v) 1
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
    rw [Complex.sub_re, Complex.one_re] at h4
    rw [norm_one] at h3
    constructor
    · linarith
    · show 0 ≤ (deriv F (pnt u v)).re; linarith
  have hle : ∀ v, |q' v| ≤ b v := fun v => by
    have hE2 : ‖E v‖ ≤ 2 := h.snd _ (hin v)
    obtain ⟨hD1, hD2⟩ := hDn v
    have r1 := (Complex.abs_re_le_norm (D v)).trans hD1
    have r2 := (Complex.abs_im_le_norm (D v)).trans hD1
    have r3 := (Complex.abs_re_le_norm (E v)).trans hE2
    have r4 := (Complex.abs_im_le_norm (E v)).trans hE2
    refine abs_combo hM (h0 _) (h1 _) (cutL_mem n _) (cutR_mem n _) ⟨Complex.normSq_nonneg _, ?_⟩ rfl (by rw [abs_neg]; exact r2) hD2
      ((mono_cutL n).deriv_nonneg) ((anti_cutR n).deriv_nonpos) ?_
    · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (D v)]
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_two]
      nlinarith [mul_le_mul r1 r4 (abs_nonneg _) (by norm_num), mul_le_mul r2 r3 (abs_nonneg _) (by norm_num)]
  -- the two parts of the cutoff have variation at most one
  have kL : Continuous fun v => deriv (cutL n) (Y v) * (D v).re := (cL.comp kY).mul (Complex.continuous_re.comp c1)
  have kR : Continuous fun v => deriv (cutR n) (Y v) * (D v).re := (cR.comp kY).mul (Complex.continuous_re.comp c1)
  have iL : ∫ v in (0 : ℝ)..π, deriv (cutL n) (Y v) * (D v).re ≤ 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => cutL n (Y v)) (fun v _ => (eL _).comp v (d0 v).2) (kL.intervalIntegrable _ _)]
    linarith [(cutL_mem n (Y π)).2, (cutL_mem n (Y 0)).1]
  have iR : -1 ≤ ∫ v in (0 : ℝ)..π, deriv (cutR n) (Y v) * (D v).re := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => cutR n (Y v)) (fun v _ => (eR _).comp v (d0 v).2) (kR.intervalIntegrable _ _)]
    linarith [(cutR_mem n (Y 0)).2, (cutR_mem n (Y π)).1]
  have kb : Continuous b := continuous_const.mul ((continuous_const.add (continuous_const.mul kL)).sub (continuous_const.mul kR))
  have ib : ∫ v in (0 : ℝ)..π, b v ≤ 60 * M := by
    have e : ∫ v in (0 : ℝ)..π, b v = M * (16 * π + 3 * (∫ v in (0 : ℝ)..π, deriv (cutL n) (Y v) * (D v).re) -
        3 * ∫ v in (0 : ℝ)..π, deriv (cutR n) (Y v) * (D v).re) := by
      rw [hb, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub, intervalIntegral.integral_add,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · simp only [smul_eq_mul]; ring
      · exact continuous_const.intervalIntegrable _ _
      · exact (continuous_const.mul kL).intervalIntegrable _ _
      · exact (continuous_const.add (continuous_const.mul kL)).intervalIntegrable _ _
      · exact (continuous_const.mul kR).intervalIntegrable _ _
    rw [e]
    have := Real.pi_lt_d2
    nlinarith
  -- by parts
  have hs : ∀ v, HasDerivAt (fun v => Real.sin (((m : ℝ) + 1) * v) / ((m : ℝ) + 1)) (Real.cos (((m : ℝ) + 1) * v)) v := fun v => by
    have := (((hasDerivAt_id v).const_mul ((m : ℝ) + 1)).sin).div_const ((m : ℝ) + 1)
    refine this.congr_deriv ?_
    simp only [id, mul_one]; field_simp
  have hπs : Real.sin (((m : ℝ) + 1) * π) = 0 := by
    have := Real.sin_nat_mul_pi (m + 1); push_cast at this; exact this
  have hbp := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := π) (fun v _ => hs v) (fun v _ => hder v)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _) (kq'.intervalIntegrable _ _)
  have kq : Continuous q := continuous_iff_continuousAt.2 fun v => (hder v).continuousAt
  have kc : Continuous fun v : ℝ => Real.cos (((m : ℝ) + 1) * v) := by fun_prop
  have ks : Continuous fun v : ℝ => Real.sin (((m : ℝ) + 1) * v) / ((m : ℝ) + 1) := by fun_prop
  replace hbp := (intervalIntegral.integral_add (μ := volume) (f := fun v => Real.cos (((m : ℝ) + 1) * v) * q v)
    (g := fun v => Real.sin (((m : ℝ) + 1) * v) / ((m : ℝ) + 1) * q' v) ((kc.mul kq).intervalIntegrable 0 π)
    ((ks.mul kq').intervalIntegrable 0 π)).symm.trans hbp
  simp only [hπs, mul_zero, Real.sin_zero, zero_div, zero_mul, sub_zero] at hbp
  rw [eq_neg_of_add_eq_zero_left hbp, abs_neg]
  have hle2 : ∀ v ∈ Icc (0 : ℝ) π, |Real.sin (((m : ℝ) + 1) * v) / ((m : ℝ) + 1) * q' v| ≤ b v / ((m : ℝ) + 1) := fun v _ => by
    rw [abs_mul, abs_div, abs_of_pos hm, div_mul_eq_mul_div]
    gcongr
    calc _ ≤ 1 * |q' v| := by gcongr; exact Real.abs_sin_le_one _
      _ ≤ _ := by rw [one_mul]; exact hle v
  refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans
    ((intervalIntegral.integral_mono_on Real.pi_pos.le ((ks.mul kq').abs.intervalIntegrable _ _) ((kb.div_const _).intervalIntegrable _ _) hle2).trans ?_)
  rw [intervalIntegral.integral_div]
  gcongr

end MoT.S22G8
