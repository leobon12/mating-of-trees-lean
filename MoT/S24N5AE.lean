import MoT.S24N5AC
import MoT.S24N5AD

/-!
# 24.N5a, part E: `∫ P_b(y,y') J_ξ(y') dy' = (1/2) ∫_b^∞ ∂P_s(y,ξ) ds`

Text 34-potential 245-262 ("Finally ..."), here for `b > 0`, for almost every `y`, and for the points `ξ` of the side for which `J_ξ` is integrable
against all Gaussians (`exit_gauss`: almost all). Both sides have the same integrals against all test functions of 2.C2 (`exit_test`, `side_test`), and
these determine a finite measure on the sector (`S02_C2iii.measure_ext_testFn`). No Green function is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.Pf.S02_C2i MoT.Pf.S02_C2ii MoT.Pf.S02_C2iii MoT.Pf.S02_C3 MoT.Pf.S02_C3a

variable {θ : ℝ} {ξ : ℂ}

/-- `J_ξ` is integrable against all Gaussians. -/
def GaussInt (θ : ℝ) (ξ : ℂ) : Prop := ∀ n : ℕ, ∫⁻ y in Lev.sector θ, ENNReal.ofReal (exitDens (π / θ) ξ y) *
  ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖y‖ ^ 2)) < ⊤

lemma measurable_exit (p : ℝ) (ξ : ℂ) : Measurable (exitDens p ξ) := by
  have := S02C10B.measurable_harm p
  unfold exitDens
  fun_prop

lemma measurable_ker (θ b : ℝ) : Measurable fun q : ℂ × ℂ => coneKernel θ b q.1 q.2 := by
  unfold coneKernel
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun j => ?_)
  have := measurable_besselI (((j : ℝ) + 1) * (π / θ))
  fun_prop

lemma GaussInt.integrable (hθ : θ ∈ Ioo 0 π) (h : GaussInt θ ξ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => exitDens (π / θ) ξ y * Real.exp (-ε * ‖y‖ ^ 2)) (Lev.sector θ) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hm : Measurable fun y : ℂ => exitDens (π / θ) ξ y * Real.exp (-ε * ‖y‖ ^ 2) := (measurable_exit _ _).mul (by fun_prop)
  refine ⟨hm.aestronglyMeasurable, lt_of_le_of_lt (setLIntegral_mono' (isOpen_sector hθ).measurableSet fun y hy => ?_) (h n)⟩
  have h0 := Pf.S02_C8a.exitDens_nonneg hθ hy ξ
  rw [Real.enorm_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le), ENNReal.ofReal_mul h0]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hn.le) (sq_nonneg _)

/-! ## Shift in time -/

lemma testFn_shift (ν : ℝ) {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (y : ℂ) :
    testFn ν d b y = (1 + d * b) ^ (-1 - ν) * testFn ν (d / (1 + d * b)) 0 y := by
  have h0 : 0 < 1 + d * b := by positivity
  rw [testFn, testFn, mul_zero, add_zero, Real.one_rpow, mul_one]
  have e : -d * ‖y‖ ^ 2 / (2 * (1 + d * b)) = -(d / (1 + d * b)) * ‖y‖ ^ 2 / 2 := by field_simp
  rw [e]; ring

lemma Dt_shift (ν r : ℝ) {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) {u : ℝ} (hu : 0 ≤ u) :
    Dt ν d r (b + u) = (1 + d * b) ^ (-1 - ν) * Dt ν (d / (1 + d * b)) r u := by
  have h0 : 0 < 1 + d * b := by positivity
  have h1 : 0 < 1 + d / (1 + d * b) * u := by positivity
  have e : 1 + d * (b + u) = (1 + d * b) * (1 + d / (1 + d * b) * u) := by field_simp; ring
  rw [Dt, Dt, e, Real.mul_rpow h0.le h1.le]
  have e2 : -d * r ^ 2 / (2 * ((1 + d * b) * (1 + d / (1 + d * b) * u))) = -(d / (1 + d * b)) * r ^ 2 / (2 * (1 + d / (1 + d * b) * u)) := by
    field_simp
  rw [e2]; ring

lemma int_shift (g : ℝ → ℝ) (b : ℝ) : ∫ u in Ioi (0 : ℝ), g (b + u) = ∫ s in Ioi b, g s := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) b).setIntegral_preimage_emb (measurableEmbedding_addLeft b) g (Ioi b)
  rw [← h]
  congr 2
  ext u; simp

lemma exit_test_shift (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) {j : ℕ} (hj : 1 ≤ j) {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) :
    ∫ y in Lev.sector θ, exitDens (π / θ) ξ y * testFn (j * (π / θ)) d b y =
      1 / 2 * ((-1) ^ (j + 1) * ∫ s in Ioi b, Dt (j * (π / θ)) d ‖ξ‖ s) := by
  have h := (exit_test hθ hξ ha hj (d := d / (1 + d * b)) (by positivity)).2
  have e1 : ∀ y, exitDens (π / θ) ξ y * testFn (j * (π / θ)) d b y =
      (1 + d * b) ^ (-1 - j * (π / θ)) * (exitDens (π / θ) ξ y * testFn (j * (π / θ)) (d / (1 + d * b)) 0 y) := fun y => by
    rw [testFn_shift _ hd hb]; ring
  simp only [e1]
  rw [integral_const_mul, h, ← int_shift (Dt (j * (π / θ)) d ‖ξ‖) b, setIntegral_congr_fun measurableSet_Ioi fun u hu => Dt_shift _ _ hd hb (le_of_lt hu), integral_const_mul]
  ring

/-! ## The identity -/

lemma testFn_exp (ν d : ℝ) (y : ℂ) : testFn ν d 0 y * Real.exp (-(1 / 2) * ‖y‖ ^ 2) = testFn ν (d + 1) 0 y := by
  rw [testFn, testFn, mul_assoc, ← Real.exp_add]
  congr 1
  · simp
  · congr 1; ring

lemma ker_gauss (hθ : θ ∈ Ioo 0 π) {b : ℝ} (hb : 0 < b) : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Lev.sector θ, ∀ y' ∈ Lev.sector θ,
    coneKernel θ b y y' * Real.exp (-(1 / 2) * ‖y‖ ^ 2) ≤ (2 * π * b)⁻¹ * (Real.exp (-(1 / 4) * ‖y‖ ^ 2) * Real.exp (-c * ‖y'‖ ^ 2)) := by
  refine ⟨min (1 / (4 * b)) (1 / 8), by positivity, fun y hy y' hy' => ?_⟩
  set c := min (1 / (4 * b)) (1 / 8) with hc
  have hc0 : 0 < c := by positivity
  have h1 : coneKernel θ b y y' ≤ (2 * π * b)⁻¹ * Real.exp (-‖y - y'‖ ^ 2 / (2 * b)) := by
    refine (coneKernel_le_hk hθ hb hy hy').trans ?_
    have e : ‖y - y'‖ ^ 2 = (y.re - y'.re) ^ 2 + (y.im - y'.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [hk, e]
    have hπ := Real.pi_pos
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Real.exp_pos (-((y.re - y'.re) ^ 2 + (y.im + y'.im) ^ 2) / (2 * b))]
  have h2 : ‖y'‖ ^ 2 ≤ 2 * ‖y - y'‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have h := norm_sub_le y (y - y')
    rw [sub_sub_cancel] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖y‖ - ‖y - y'‖)]
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have hπ := Real.pi_pos
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h3 : c * (2 * ‖y - y'‖ ^ 2) ≤ ‖y - y'‖ ^ 2 / (2 * b) := by
    calc c * (2 * ‖y - y'‖ ^ 2) ≤ 1 / (4 * b) * (2 * ‖y - y'‖ ^ 2) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := by field_simp; ring
  have h4 : c * (2 * ‖y‖ ^ 2) ≤ 1 / 8 * (2 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h2 hc0.le
  rw [neg_div]
  linarith

/-- **The identity**, in the form of lower integrals. -/
theorem ident (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) (hG : GaussInt θ ξ) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ y ∂(volume : Measure ℂ).restrict (Lev.sector θ),
      ∫⁻ y' in Lev.sector θ, ENNReal.ofReal (coneKernel θ b y y') * ENNReal.ofReal (exitDens (π / θ) ξ y') =
        ∫⁻ s in Ioi b, ENNReal.ofReal (1 / 2 * sideDeriv θ s y ξ) := by
  have hSm := (isOpen_sector hθ).measurableSet
  have hπ := Real.pi_pos
  set S := Lev.sector θ with hS
  set m : Measure ℂ := volume.restrict S with hm
  set J := exitDens (π / θ) ξ with hJ
  have mJ : Measurable J := measurable_exit _ _
  have hSae : ∀ᵐ y ∂m, y ∈ S := ae_restrict_mem hSm
  have J0 : ∀ y ∈ S, 0 ≤ J y := fun y hy => Pf.S02_C8a.exitDens_nonneg hθ hy ξ
  set e : ℂ → ℝ := fun y => Real.exp (-(1 / 2) * ‖y‖ ^ 2) with he
  have me : Measurable e := by fun_prop
  have e0 : ∀ y, 0 < e y := fun y => Real.exp_pos _
  -- the two product functions
  set K : ℂ × ℂ → ℝ := fun q => coneKernel θ b q.1 q.2 * J q.2 * e q.1 with hK
  have mK : Measurable K := ((measurable_ker θ b).mul (mJ.comp measurable_snd)).mul (me.comp measurable_fst)
  obtain ⟨c, hc, hkc⟩ := ker_gauss hθ hb
  have pS : ∀ᵐ q ∂m.prod m, q.1 ∈ S ∧ q.2 ∈ S :=
    (Measure.quasiMeasurePreserving_fst.ae hSae).and (Measure.quasiMeasurePreserving_snd.ae hSae)
  have iK : Integrable K (m.prod m) := by
    have h1 : Integrable (fun q : ℂ × ℂ => Real.exp (-(1 / 4) * ‖q.1‖ ^ 2) * (J q.2 * Real.exp (-c * ‖q.2‖ ^ 2))) (m.prod m) :=
      Integrable.mul_prod (integrable_gauss_complex (by norm_num)).integrableOn (hG.integrable hθ hc)
    refine Integrable.mono' (h1.const_mul (2 * π * b)⁻¹) mK.aestronglyMeasurable ?_
    filter_upwards [pS] with q hq
    have k0 := coneKernel_nonneg hθ hb hq.1 hq.2
    have j0 := J0 _ hq.2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg k0 j0) (e0 _).le)]
    calc K q = J q.2 * (coneKernel θ b q.1 q.2 * e q.1) := by simp only [hK]; ring
      _ ≤ J q.2 * _ := mul_le_mul_of_nonneg_left (hkc _ hq.1 _ hq.2) j0
      _ = _ := by ring
  set l : Measure ℝ := volume.restrict (Ioi b) with hl
  set L : ℂ × ℝ → ℝ := fun q => 1 / 2 * sideDeriv θ q.2 q.1 ξ * e q.1 with hL
  have mL : Measurable L := (((measurable_side θ ξ).comp measurable_swap).const_mul _).mul (me.comp measurable_fst)
  have pL : ∀ᵐ q ∂m.prod l, q.1 ∈ S ∧ b < q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hSae).and (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
  have ine : Integrable (fun y : ℂ => ‖y‖ * e y) := by
    refine Integrable.mono' ((integrable_gauss_complex (b := 1 / 4) (by norm_num))) (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (e0 _).le)]
    have h1 : ‖y‖ ≤ Real.exp (1 / 4 * ‖y‖ ^ 2) := by
      have := Real.add_one_le_exp (1 / 4 * ‖y‖ ^ 2)
      nlinarith [sq_nonneg (‖y‖ / 2 - 1)]
    refine (mul_le_mul_of_nonneg_right h1 (e0 y).le).trans_eq ?_
    simp only [he]; rw [← Real.exp_add]; congr 1; ring
  have iL : Integrable L (m.prod l) := by
    have h1 : IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ)) (Ioi b) := integrableOn_Ioi_rpow_of_lt (by norm_num) hb
    refine Integrable.mono' ((ine.integrableOn.mul_prod h1).const_mul (1 / (2 * π))) mL.aestronglyMeasurable ?_
    filter_upwards [pL] with q hq
    have hs : 0 < q.2 := hb.trans hq.2
    obtain ⟨s0, s1⟩ := side_bd hθ hξ ha hs hq.1
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) s0) (e0 _).le)]
    calc L q ≤ 1 / 2 * (‖q.1‖ / (π * q.2 ^ 2)) * e q.1 := by simp only [hL]; gcongr
      _ = _ := by rw [Real.rpow_neg hs.le, Real.rpow_two]; field_simp
  -- the two densities
  set A : ℂ → ℝ := fun y => ∫ y', K (y, y') ∂m with hA
  set B : ℂ → ℝ := fun y => ∫ s, L (y, s) ∂l with hB
  have mA : Measurable A := (StronglyMeasurable.integral_prod_right' mK.stronglyMeasurable).measurable
  have mB : Measurable B := (StronglyMeasurable.integral_prod_right' mL.stronglyMeasurable).measurable
  have iA : Integrable A m := iK.integral_prod_left
  have iB : Integrable B m := iL.integral_prod_left
  have A0 : ∀ y ∈ S, 0 ≤ A y := fun y hy => integral_nonneg_of_ae (by
    filter_upwards [hSae] with y' hy'
    exact mul_nonneg (mul_nonneg (coneKernel_nonneg hθ hb hy hy') (J0 _ hy')) (e0 _).le)
  have B0 : ∀ y ∈ S, 0 ≤ B y := fun y hy => integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (mul_nonneg (by norm_num) (side_bd hθ hξ ha (hb.trans hs) hy).1) (e0 _).le)
  -- the tests
  have test : ∀ j : ℕ, 1 ≤ j → ∀ d : ℝ, 0 < d → ∫ y, A y * testFn (j * (π / θ)) d 0 y ∂m = ∫ y, B y * testFn (j * (π / θ)) d 0 y ∂m := by
    intro j hj d hd
    set ν := j * (π / θ) with hν
    have hν0 : 0 ≤ ν := (nu_pos hθ hj).le
    obtain ⟨C, hC, hTb⟩ := testFn_gauss hν0 hd
    have mT := measurable_testFn ν d 0
    have Tb : ∀ y, ‖testFn ν d 0 y‖ ≤ C := fun y => (hTb y).1.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y‖])))
    have iK' : Integrable (fun q : ℂ × ℂ => testFn ν d 0 q.1 * K q) (m.prod m) :=
      iK.bdd_mul (mT.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun q => Tb q.1)
    have iL' : Integrable (fun q : ℂ × ℝ => testFn ν d 0 q.1 * L q) (m.prod l) :=
      iL.bdd_mul (mT.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun q => Tb q.1)
    have h1 : ∫ y, A y * testFn ν d 0 y ∂m = ∫ y', J y' * testFn ν (d + 1) b y' ∂m := by
      calc _ = ∫ y, ∫ y', testFn ν d 0 y * K (y, y') ∂m ∂m := integral_congr_ae (Eventually.of_forall fun y => by
              simp only [hA]; rw [integral_const_mul, mul_comm])
        _ = ∫ y', ∫ y, testFn ν d 0 y * K (y, y') ∂m ∂m := integral_integral_swap iK'
        _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [hSae] with y' hy'
          rw [← integral_coneKernel_testFn hθ hb (by linarith : (0 : ℝ) ≤ d + 1) j hj hy', ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [hK]
          rw [← testFn_exp, coneKernel_comm θ b y y']
          ring
    have h2 : ∫ y, B y * testFn ν d 0 y ∂m = ∫ s in Ioi b, 1 / 2 * ((-1) ^ (j + 1) * Dt ν (d + 1) ‖ξ‖ s) := by
      calc _ = ∫ y, ∫ s, testFn ν d 0 y * L (y, s) ∂l ∂m := integral_congr_ae (Eventually.of_forall fun y => by
              simp only [hB]; rw [integral_const_mul, mul_comm])
        _ = ∫ s, ∫ y, testFn ν d 0 y * L (y, s) ∂m ∂l := integral_integral_swap iL'
        _ = _ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          rw [← side_test hθ hξ ha hj (by linarith : (0 : ℝ) < d + 1) (hb.trans hs), ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [hL]
          rw [← testFn_exp]
          ring
    rw [h1, h2, integral_const_mul, integral_const_mul]
    exact exit_test_shift hθ hξ ha hj (by linarith) hb.le
  -- equality of the measures
  have fin : ∀ {F : ℂ → ℝ}, Integrable F m → IsFiniteMeasure (m.withDensity fun y => ENNReal.ofReal (F y)) := fun h =>
    isFiniteMeasure_withDensity_ofReal h.2
  have := fin iA
  have := fin iB
  have null : ∀ F : ℂ → ℝ≥0∞, m.withDensity F Sᶜ = 0 := fun F =>
    withDensity_absolutelyContinuous _ _ (by rw [hm, Measure.restrict_apply hSm.compl, compl_inter_self, measure_empty])
  have dens : ∀ {F : ℂ → ℝ}, Measurable F → (∀ y ∈ S, 0 ≤ F y) → ∀ T : ℂ → ℝ,
      ∫ y, T y ∂m.withDensity (fun y => ENNReal.ofReal (F y)) = ∫ y, F y * T y ∂m := fun hF h0 T => by
    rw [integral_withDensity_eq_integral_toReal_smul hF.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hSae] with y hy
    rw [ENNReal.toReal_ofReal (h0 y hy), smul_eq_mul]
  have hEq : m.withDensity (fun y => ENNReal.ofReal (A y)) = m.withDensity fun y => ENNReal.ofReal (B y) :=
    measure_ext_testFn hθ _ _ (null _) (null _) fun j hj d hd => by rw [dens mA A0, dens mB B0]; exact test j hj d hd
  have hae := (withDensity_eq_iff_of_sigmaFinite mA.ennreal_ofReal.aemeasurable mB.ennreal_ofReal.aemeasurable).1 hEq
  filter_upwards [hae, hSae, iK.prod_right_ae, iL.prod_right_ae] with y hy hyS h1 h2
  have hyr : ENNReal.ofReal (e y) ≠ 0 := (ENNReal.ofReal_pos.2 (e0 y)).ne'
  have g1 : ENNReal.ofReal (A y) = (∫⁻ y' in S, ENNReal.ofReal (coneKernel θ b y y') * ENNReal.ofReal (J y')) * ENNReal.ofReal (e y) := by
    rw [hA, ofReal_integral_eq_lintegral_ofReal h1 (by
      filter_upwards [hSae] with y' hy'
      exact mul_nonneg (mul_nonneg (coneKernel_nonneg hθ hb hyS hy') (J0 _ hy')) (e0 _).le),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hSae] with y' hy'
    have k0 := coneKernel_nonneg hθ hb hyS hy'
    rw [← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_mul (mul_nonneg k0 (J0 _ hy'))]
  have g2 : ENNReal.ofReal (B y) = (∫⁻ s in Ioi b, ENNReal.ofReal (1 / 2 * sideDeriv θ s y ξ)) * ENNReal.ofReal (e y) := by
    rw [hB, ofReal_integral_eq_lintegral_ofReal h2 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (mul_nonneg (by norm_num) (side_bd hθ hξ ha (hb.trans hs) hyS).1) (e0 _).le),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (side_bd hθ hξ ha (hb.trans hs) hyS).1)]
  have hy' : ENNReal.ofReal (A y) = ENNReal.ofReal (B y) := hy
  rw [g1, g2] at hy'
  exact (ENNReal.mul_left_inj hyr ENNReal.ofReal_ne_top).1 hy'

end MoT.S24N5A
