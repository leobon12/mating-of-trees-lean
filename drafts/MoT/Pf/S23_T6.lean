import MoT.Pf.S22_G1
import QuantumZipper.Proofs.Analysis.Pushforward

/-!
# 23.T6: the cost of one cell

A homeomorphism `V` of the plane, holomorphic off a disc of radius `q` and `z + O(1/z)` at `∞`, satisfies
`|V z - z| ≤ 3 q² / r` and `|V' z - 1| ≤ 6 q² / r²` at distance `r ≥ 2 q` from the centre, and maps the disc of
radius `r ≥ q` into the disc of radius `2 r`. Both come from the exterior map bounds of 22.G1. Then change of
variables outside the disc of radius `2 q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace MoT.Pf.S23_T6

lemma isPreconnected_compl_closedBall (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) : IsPreconnected (closedBall z₀ r)ᶜ := by
  have h : (fun p : ℝ × ℝ => z₀ + p.1 * Complex.exp (p.2 * Complex.I)) '' (Ioi r ×ˢ univ) = (closedBall z₀ r)ᶜ := by
    apply Subset.antisymm
    · rintro _ ⟨⟨s, θ⟩, ⟨hs, -⟩, rfl⟩
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      have hs0 : 0 < s := hr.trans_lt hs
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hs0] using hs
    · intro z hz
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
      refine ⟨(‖z - z₀‖, Complex.arg (z - z₀)), ⟨hz, mem_univ _⟩, ?_⟩
      show z₀ + (‖z - z₀‖ : ℂ) * Complex.exp (Complex.arg (z - z₀) * Complex.I) = z
      rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  rw [← h]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

lemma tendsto_affine_cobounded (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun w : ℂ => z₀ + r * w) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun w => ?_)
    (tendsto_atTop_add_const_right _ (-‖z₀‖) (tendsto_norm_cobounded_atTop.const_mul_atTop hr))
  have h := norm_sub_norm_le ((r : ℂ) * w) (-z₀)
  rw [norm_neg, sub_neg_eq_add, add_comm ((r : ℂ) * w), norm_mul, Complex.norm_of_nonneg hr.le] at h
  linarith

lemma tendsto_exterior {V : ℂ → ℂ} (hlim : Tendsto (fun z => V z - z) (Bornology.cobounded ℂ) (𝓝 0))
    (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun w : ℂ => V (z₀ + r * w) - r * w) (Bornology.cobounded ℂ) (𝓝 z₀) := by
  have h := (hlim.comp (tendsto_affine_cobounded z₀ hr)).add_const z₀
  rw [zero_add] at h
  refine h.congr fun w => ?_
  simp only [Function.comp_apply]
  ring

section

variable {V : ℂ ≃ₜ ℂ} {z₀ : ℂ} {q : ℝ}

lemma differentiableOn_exterior (hd : ∀ z, q < ‖z - z₀‖ → DifferentiableAt ℂ V z) {r : ℝ} (hr : 0 < r)
    (hqr : q ≤ r) : DifferentiableOn ℂ (fun w : ℂ => V (z₀ + r * w)) {w | 1 < ‖w‖} := fun w hw => by
  have h : q < ‖z₀ + r * w - z₀‖ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le]
    exact hqr.trans_lt (lt_mul_of_one_lt_right hr hw)
  exact ((hd _ h).comp w (by fun_prop)).differentiableWithinAt

lemma injOn_exterior {r : ℝ} (hr : 0 < r) : InjOn (fun w : ℂ => V (z₀ + r * w)) {w | 1 < ‖w‖} :=
  fun _ _ _ _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel (V.injective h))

lemma dist_image_le (hd : ∀ z, q < ‖z - z₀‖ → DifferentiableAt ℂ V z)
    (hlim : Tendsto (fun z => V z - z) (Bornology.cobounded ℂ) (𝓝 0)) {r : ℝ} (hr : 0 < r) (hqr : q ≤ r)
    {z : ℂ} (hz : z ∈ closedBall z₀ r) : ‖z₀ - V z‖ ≤ 2 * r := by
  have hA : IsCompact (V '' closedBall z₀ r) := (isCompact_closedBall _ _).image V.continuous
  have hcon : IsConnected (V '' closedBall z₀ r) :=
    ⟨(nonempty_closedBall.2 hr.le).image V,
      (convex_closedBall z₀ r).isPreconnected.image _ V.continuous.continuousOn⟩
  have hn : (V '' closedBall z₀ r).Nontrivial := by
    refine ⟨V z₀, mem_image_of_mem _ (mem_closedBall_self hr.le), V (z₀ + r),
      mem_image_of_mem _ (by simp [abs_of_pos hr]), fun h => ?_⟩
    exact hr.ne' (Complex.ofReal_eq_zero.1 (left_eq_add.1 (V.injective h)))
  have him : (fun w : ℂ => V (z₀ + r * w)) '' {w | 1 < ‖w‖} = V '' (closedBall z₀ r)ᶜ := by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have : (fun w : ℂ => z₀ + r * w) '' {w | 1 < ‖w‖} = (closedBall z₀ r)ᶜ := by
      apply Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, add_sub_cancel_left, norm_mul,
          Complex.norm_of_nonneg hr.le]
        exact lt_mul_of_one_lt_right hr hw
      · intro u hu
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hu
        refine ⟨(u - z₀) / r, ?_, ?_⟩
        · rw [mem_ofPred_eq, norm_div, Complex.norm_of_nonneg hr.le, one_lt_div hr]
          exact hu
        · show z₀ + (r : ℂ) * ((u - z₀) / r) = u
          rw [mul_div_cancel₀ _ hr', add_sub_cancel]
    rw [← this, image_image]
  have hcompl : V '' (closedBall z₀ r)ᶜ = (V '' closedBall z₀ r)ᶜ := image_compl_eq V.bijective
  have hpre : IsPreconnected (V '' closedBall z₀ r)ᶜ :=
    hcompl ▸ (isPreconnected_compl_closedBall z₀ hr.le).image _ V.continuous.continuousOn
  have hout : (fun w : ℂ => V (z₀ + r * w)) '' {w | 1 < ‖w‖} = {w | w ∈ (V '' closedBall z₀ r)ᶜ ∧
      ¬ Bornology.IsBounded (connectedComponentIn (V '' closedBall z₀ r)ᶜ w)} := by
    rw [him, hcompl]
    ext w
    refine ⟨fun hw => ⟨hw, fun hb => ?_⟩, fun hw => hw.1⟩
    rw [hpre.connectedComponentIn hw] at hb
    have hu := hA.isBounded.union hb
    rw [union_compl_self] at hu
    exact NormedSpace.unbounded_univ ℝ ℂ hu
  have h := (MoT.Pf.S22_G1.exterior_cap_diam hA hcon hn (differentiableOn_exterior hd hr hqr)
    (injOn_exterior hr) hout (tendsto_exterior hlim z₀ hr)).2.2 (V z) (mem_image_of_mem _ hz)
  rwa [Complex.norm_of_nonneg hr.le] at h

lemma tail_bounds (hd : ∀ z, q < ‖z - z₀‖ → DifferentiableAt ℂ V z)
    (hlim : Tendsto (fun z => V z - z) (Bornology.cobounded ℂ) (𝓝 0)) (hq : 0 < q)
    {z : ℂ} (hz : 2 * q ≤ ‖z - z₀‖) :
    ‖V z - z‖ ≤ 3 * q ^ 2 / ‖z - z₀‖ ∧ ‖deriv V z - 1‖ ≤ 6 * q ^ 2 / ‖z - z₀‖ ^ 2 := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  set w : ℂ := (z - z₀) / q with hw
  have hzw : z₀ + q * w = z := by rw [hw, mul_div_cancel₀ _ hq', add_sub_cancel]
  have hnw : ‖w‖ = ‖z - z₀‖ / q := by rw [hw, norm_div, Complex.norm_of_nonneg hq.le]
  have h2 : 2 ≤ ‖w‖ := by rwa [hnw, le_div_iff₀ hq]
  have h := MoT.Pf.S22_G1.exterior_tail hq' (differentiableOn_exterior hd hq le_rfl) (injOn_exterior hq)
    (tendsto_exterior hlim z₀ hq) h2
  have hρ : 0 < ‖z - z₀‖ := (mul_pos two_pos hq).trans_le hz
  have hdz : DifferentiableAt ℂ V z := hd z (by linarith)
  have hder : deriv (fun w : ℂ => V (z₀ + q * w)) w = deriv V z * q := by
    have h1 : HasDerivAt (fun w : ℂ => z₀ + q * w) q w := by
      simpa using ((hasDerivAt_id w).const_mul (q : ℂ)).const_add z₀
    have h0 : HasDerivAt V (deriv V z) (z₀ + q * w) := by rw [hzw]; exact hdz.hasDerivAt
    exact (h0.comp w h1).deriv
  rw [hder, Complex.norm_of_nonneg hq.le, hnw, hzw] at h
  have e1 : V z - q * w - z₀ = V z - z := by linear_combination (-1 : ℂ) * hzw
  have e2 : deriv V z * q - q = (deriv V z - 1) * q := by ring
  rw [e1, e2, norm_mul, Complex.norm_of_nonneg hq.le] at h
  refine ⟨h.1.trans_eq ?_, le_of_mul_le_mul_right (h.2.trans_eq ?_) hq⟩
  · field_simp
  · field_simp

end

lemma integrableOn_rpow_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(3 / 2) : ℝ)) (closedBall 0 R) := by
  have h : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(3 / 2) : ℝ)) (ball 0 (R + 1)) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => y ^ (-(3 / 2) : ℝ)),
      Complex.finrank_real_complex]
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 / 2)) (by linarith : 0 < R + 1)).2
      (by norm_num)).congr_fun (fun y hy => ?_) measurableSet_Ioo
    show y ^ (-(1 / 2) : ℝ) = y ^ (2 - 1) • y ^ (-(3 / 2) : ℝ)
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, smul_eq_mul]
    nth_rw 2 [← Real.rpow_one y]
    rw [← Real.rpow_add hy.1]
    norm_num
  exact h.mono_set (closedBall_subset_ball (by linarith))

lemma rpow_neg_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (-(3 / 2) : ℝ) = (√x ^ 3)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_div_two_eq_sqrt _ hx]
  norm_cast

/-- The difference of the two densities at distance `ρ` from the centre. -/
lemma density_bound {q ρ M R a b b' Cψ L : ℝ} (hq : 0 < q) (hqM : q ≤ M) (hρ : 2 * q ≤ ρ) (hρR : ρ ≤ R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (ha1 : |a - 1| ≤ 6 * q ^ 2 / ρ ^ 2) (hb : |b| ≤ Cψ)
    (hbb : |b - b'| ≤ L * (3 * q ^ 2 / ρ)) :
    |a ^ 2 * b - b'| ≤ (21 * Cψ + 3 * L * (√M * √R)) * √q ^ 3 * ρ ^ (-(3 / 2) : ℝ) := by
  have hρ0 : 0 < ρ := (mul_pos two_pos hq).trans_le hρ
  have hCψ : 0 ≤ Cψ := (abs_nonneg _).trans hb
  set s := √q with hs
  set t := √ρ with ht
  have hs0 : 0 < s := Real.sqrt_pos.2 hq
  have ht0 : 0 < t := Real.sqrt_pos.2 hρ0
  have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hsM : s ≤ √M := Real.sqrt_le_sqrt hqM
  have htR : t ≤ √R := Real.sqrt_le_sqrt hρR
  have hqs : q = s ^ 2 := (Real.sq_sqrt hq.le).symm
  have hρt : ρ = t ^ 2 := (Real.sq_sqrt hρ0.le).symm
  have k1 : q ^ 2 / ρ ^ 2 ≤ s ^ 3 / t ^ 3 := by
    have : q ^ 2 / ρ ^ 2 = s ^ 3 / t ^ 3 * (s / t) := by rw [hqs, hρt]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one ht0).2 hst)
  have k2 : q ^ 2 / ρ ≤ s ^ 3 / t ^ 3 * (√M * √R) := by
    have : q ^ 2 / ρ = s ^ 3 / t ^ 3 * (s * t) := by rw [hqs, hρt]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hsM htR ht0.le (Real.sqrt_nonneg _)) (by positivity)
  have hquarter : q ^ 2 / ρ ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have ha2 : |a ^ 2 - 1| ≤ 21 * (q ^ 2 / ρ ^ 2) := by
    have h1 : |a - 1| ≤ 6 * (q ^ 2 / ρ ^ 2) := by rwa [← mul_div_assoc]
    have h2 : a + 1 ≤ 7 / 2 := by
      have := (abs_le.1 h1).2
      linarith
    rw [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + 1)]
    exact (mul_le_mul h1 h2 (by linarith) (by positivity)).trans_eq (by ring)
  rw [rpow_neg_three_halves hρ0.le, ← ht]
  calc |a ^ 2 * b - b'| = |(a ^ 2 - 1) * b + (b - b')| := by ring_nf
    _ ≤ |a ^ 2 - 1| * |b| + |b - b'| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 21 * (s ^ 3 / t ^ 3) * Cψ + L * (3 * (s ^ 3 / t ^ 3 * (√M * √R))) := by
        refine add_le_add (mul_le_mul (ha2.trans (by linarith)) hb (abs_nonneg _) (by positivity))
          (hbb.trans (mul_le_mul_of_nonneg_left ?_ hL))
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left k2 (by norm_num)
    _ = (21 * Cψ + 3 * L * (√M * √R)) * s ^ 3 * (t ^ 3)⁻¹ := by ring

theorem cost_bound {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (M : ℝ) :
    ∃ C : ℝ, ∀ (E : Set ℂ) (z₀ : ℂ) (q : ℝ) (V : ℂ ≃ₜ ℂ), E ⊆ closedBall z₀ q → ‖z₀‖ ≤ M → 0 < q → q ≤ M →
      DifferentiableOn ℂ V Eᶜ → (∃ R K : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖z * (V z - z)‖ ≤ K) →
      ∀ S : Set ℂ, MeasurableSet S → ((∫ z in V '' S, ψ z) - ∫ z in S, ψ z) ^ 2 ≤ C * q ^ 3 := by
  obtain ⟨L, hL⟩ := hψ.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨Cψ, hCψ⟩ := hc.exists_bound_of_continuous hψ.continuous
  obtain ⟨R0, hR0⟩ := (show IsCompact (tsupport ψ) from hc).isBounded.subset_closedBall 0
  set R := |R0| + 3 * |M| + 1 with hR
  have hR1 : 0 < R := by positivity
  set I := ∫ z in closedBall (0 : ℂ) R, ‖z‖ ^ (-(3 / 2) : ℝ) with hI
  set K := 21 * Cψ + 3 * L * (√M * √R) with hK
  set A := 20 * π * Cψ * √M + K * I with hA
  refine ⟨A ^ 2, fun E z₀ q V hE hz₀ hq hqM hVd hinf S hS => ?_⟩
  have hM : 0 < M := hq.trans_le hqM
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  have hd : ∀ z, q < ‖z - z₀‖ → DifferentiableAt ℂ V z := fun z hz => by
    have hsub : (closedBall z₀ q)ᶜ ⊆ Eᶜ := compl_subset_compl.2 hE
    refine (hVd.mono hsub).differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds ?_)
    rwa [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
  have hlim : Tendsto (fun z => V z - z) (Bornology.cobounded ℂ) (𝓝 0) := by
    obtain ⟨R1, K1, h⟩ := hinf
    refine squeeze_zero_norm' (a := fun z : ℂ => K1 / ‖z‖) ?_
      (tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop)
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop (max R1 1)] with z hz
    rw [le_div_iff₀ (one_pos.trans_le ((le_max_right _ _).trans hz)), mul_comm, ← norm_mul]
    exact h z ((le_max_left _ _).trans hz)
  set B := closedBall z₀ (2 * q) with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hm : ∀ T : Set ℂ, MeasurableSet T → MeasurableSet (V '' T) := fun T hT => by
    rw [V.image_eq_preimage_symm]
    exact V.symm.continuous.measurable hT
  have hint : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hc
  have hsplit : ∫ z in V '' S, ψ z = (∫ z in V '' (S ∩ B), ψ z) + ∫ z in V '' (S \ B), ψ z := by
    rw [← setIntegral_union ((disjoint_image_iff V.injective).2 disjoint_sdiff_inter.symm)
      (hm _ (hS.diff hBm)) hint.integrableOn hint.integrableOn, ← image_union, inter_union_sdiff]
  have hsplit' : ∫ z in S, ψ z = (∫ z in S ∩ B, ψ z) + ∫ z in S \ B, ψ z :=
    (integral_inter_add_sdiff hBm hint.integrableOn).symm
  -- the disc
  have hball : ∀ (T : Set ℂ) (c : ℂ) (r : ℝ), 0 ≤ r → T ⊆ closedBall c r → ‖∫ z in T, ψ z‖ ≤ Cψ * (π * r ^ 2) := by
    intro T c r hr hT
    have hfin : volume (closedBall c r) < ⊤ := measure_closedBall_lt_top
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := T) (C := Cψ) (f := ψ)
      ((measure_mono hT).trans_lt hfin) (fun x _ => hCψ x)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCψ0)
    refine (measureReal_mono hT hfin.ne).trans_eq ?_
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  have hin : ‖∫ z in V '' (S ∩ B), ψ z‖ ≤ Cψ * (π * (4 * q) ^ 2) := by
    refine hball _ z₀ (4 * q) (by positivity) ?_
    rintro _ ⟨z, hz, rfl⟩
    have h := dist_image_le hd hlim (mul_pos two_pos hq) (by linarith) hz.2
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    linarith
  have hin' : ‖∫ z in S ∩ B, ψ z‖ ≤ Cψ * (π * (2 * q) ^ 2) :=
    hball _ z₀ (2 * q) (by positivity) inter_subset_right
  -- change of variables outside the disc
  have hfar : ∀ z ∈ S \ B, 2 * q ≤ ‖z - z₀‖ := fun z hz => by
    have := hz.2
    rw [hB, mem_closedBall, dist_eq_norm, not_le] at this
    exact this.le
  have hdiff : ∀ z ∈ S \ B, DifferentiableAt ℂ V z := fun z hz => hd z (by linarith [hfar z hz])
  have hfd : ∀ z ∈ S \ B, HasFDerivWithinAt V (fderiv ℝ V z) (S \ B) z := fun z hz =>
    ((hdiff z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hcv : ∫ z in V '' (S \ B), ψ z = ∫ z in S \ B, |(fderiv ℝ V z).det| • ψ (V z) :=
    integral_image_eq_integral_abs_det_fderiv_smul volume (hS.diff hBm) hfd V.injective.injOn ψ
  have hcvi : IntegrableOn (fun z => |(fderiv ℝ V z).det| • ψ (V z)) (S \ B) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hS.diff hBm) hfd V.injective.injOn ψ).1
      hint.integrableOn
  set g : ℂ → ℝ := fun z => K * √q ^ 3 * (closedBall (0 : ℂ) R).indicator (fun u => ‖u‖ ^ (-(3 / 2) : ℝ)) (z - z₀)
    with hg
  have hK0 : 0 ≤ K := by positivity
  have hgi : Integrable g :=
    (((integrableOn_rpow_ball hR1).integrable_indicator measurableSet_closedBall).comp_sub_right z₀).const_mul _
  have hg0 : ∀ z, 0 ≤ g z := fun z =>
    mul_nonneg (by positivity) (indicator_nonneg (fun u _ => Real.rpow_nonneg (norm_nonneg u) _) _)
  have hgI : ∫ z, g z = K * √q ^ 3 * I := by
    rw [hg, integral_const_mul,
      integral_sub_right_eq_self (fun u => (closedBall (0 : ℂ) R).indicator (fun u => ‖u‖ ^ (-(3 / 2) : ℝ)) u) z₀,
      integral_indicator measurableSet_closedBall]
  have hpt : ∀ z ∈ S \ B, ‖|(fderiv ℝ V z).det| • ψ (V z) - ψ z‖ ≤ g z := by
    intro z hz
    have hρ := hfar z hz
    obtain ⟨t1, t2⟩ := tail_bounds hd hlim hq hρ
    rw [QuantumZipper.abs_det_fderiv_eq_normSq (hdiff z hz), smul_eq_mul, Real.norm_eq_abs]
    by_cases hρR : ‖z - z₀‖ ≤ R
    · have hmem : z - z₀ ∈ closedBall (0 : ℂ) R := by rwa [mem_closedBall_zero_iff]
      simp only [hg, indicator_of_mem hmem]
      refine density_bound hq hqM hρ hρR L.coe_nonneg (norm_nonneg _) ?_ (hCψ _) ?_
      · exact (abs_norm_sub_norm_le _ 1 |>.trans_eq' (by rw [norm_one])).trans t2
      · rw [← Real.dist_eq]
        refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
        rwa [dist_eq_norm]
    · have hρ0 : 0 < ‖z - z₀‖ := (mul_pos two_pos hq).trans_le hρ
      have hbig : |R0| + 3 * M < ‖z - z₀‖ := by
        have := not_le.1 hρR
        rw [hR, abs_of_pos hM] at this
        linarith
      have hzz : ‖z - z₀‖ ≤ ‖z‖ + M := (norm_sub_le _ _).trans (by linarith)
      have hsupp : ∀ u : ℂ, |R0| < ‖u‖ → ψ u = 0 := fun u hu => by
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        have := mem_closedBall_zero_iff.1 (hR0 h)
        linarith [le_abs_self R0]
      have h1 : ψ z = 0 := hsupp z (by linarith)
      have h2 : ψ (V z) = 0 := by
        refine hsupp _ ?_
        have h3 : ‖V z - z‖ ≤ 2 * M := by
          refine t1.trans ?_
          rw [div_le_iff₀ hρ0]
          nlinarith
        have h4 := norm_sub_norm_le z (V z)
        rw [norm_sub_rev] at h4
        linarith
      rw [h1, h2, mul_zero, sub_zero, abs_zero]
      exact hg0 z
  have hout : ‖(∫ z in V '' (S \ B), ψ z) - ∫ z in S \ B, ψ z‖ ≤ K * √q ^ 3 * I := by
    rw [hcv, ← integral_sub hcvi hint.integrableOn]
    refine (norm_integral_le_of_norm_le hgi.integrableOn
      ((ae_restrict_iff' (hS.diff hBm)).2 (Eventually.of_forall hpt))).trans ?_
    exact (setIntegral_le_integral hgi (Eventually.of_forall hg0)).trans_eq hgI
  have hq2 : q ^ 2 ≤ √M * √q ^ 3 := by
    have h1 : q ^ 2 = √q * √q ^ 3 := by
      rw [show √q * √q ^ 3 = (√q ^ 2) ^ 2 by ring, Real.sq_sqrt hq.le]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqM) (by positivity)
  have htot : |(∫ z in V '' S, ψ z) - ∫ z in S, ψ z| ≤ A * √q ^ 3 := by
    rw [← Real.norm_eq_abs, hsplit, hsplit', add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hin hin')) hout).trans ?_)
    have h1 : Cψ * (π * (4 * q) ^ 2) + Cψ * (π * (2 * q) ^ 2) = 20 * π * Cψ * q ^ 2 := by ring
    have h2 : 20 * π * Cψ * q ^ 2 ≤ 20 * π * Cψ * (√M * √q ^ 3) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    rw [h1, hA]
    linarith
  have h := pow_le_pow_left₀ (abs_nonneg _) htot 2
  rw [sq_abs] at h
  refine h.trans_eq ?_
  rw [mul_pow, show (√q ^ 3) ^ 2 = (√q ^ 2) ^ 3 by ring, Real.sq_sqrt hq.le]

end MoT.Pf.S23_T6
