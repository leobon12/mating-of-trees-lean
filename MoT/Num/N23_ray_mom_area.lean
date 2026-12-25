import MoT.Num.N23_ray_mom_split
import MoT.S08KC
import MoT.S03A12B
import MoT.S03A6B
import MoT.S09D2K

/-! # 23.6, first moment along a ray, c: the density on the event that the area is bounded

`low_dens`: the density of the chaos at `z`, integrated over the fields of the cone with area at most `A` in `ball 0 n`, is at least a
constant, for all points of the patch and all small scales at once.

The sample space of the cone is `(b, Y)`, `Y` lateral, and the field is `Y + regular ⊤ (coneRad γ W b)`.
1. The mean of the density under the lateral field is at least `(3/10)^(γ²/8)` (`lat_dens`).
2. The tilt by the density adds the potential of the test (`tilt_shift`), which is at most `(γ/2) (log n + C - log |x-z|)` on
   `ball 0 n` (`pot_le`).
3. So the new area is at most a constant times the area of the cone in `ball 0 n` plus a constant times `Iz z Y`, the integral of
   `|x-z|^(-γ²/2)` near `z` against the area of `Y` (`area_tilt`).
4. The mean of `Iz z Y` is bounded uniformly in `z` (`mean_Iz`), since `γ²/2 < 2`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.RayMom

open MoT.S03A1A MoT.S03F1

/-! ## The density under the lateral field -/

private theorem abs_log_max (a b : ℝ) : |Real.log (max a b)| ≤ |Real.log a| + |Real.log b| := by
  rcases max_choice a b with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

private theorem ker_lat : Ker ⊤ latC := by
  refine ⟨fun z w => ?_, fun φ ψ => ?_⟩
  · unfold latC; rw [norm_sub_rev z w, max_comm ‖z‖ ‖w‖]
  · have lg : ∀ χ : Test ⊤, Integrable fun z : ℂ => ‖Real.log ‖z‖ * χ z‖ := fun χ => (S04L4.int_test S04L4.loc_log χ).norm
    have li : ∀ χ : Test ⊤, Integrable fun z : ℂ => ‖χ z‖ := fun χ =>
      (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).norm
    have i2 : Integrable (fun p : ℂ × ℂ => Real.log (max ‖p.1‖ ‖p.2‖) * φ p.1 * ψ p.2) (volume.prod volume) := by
      refine (((lg φ).mul_prod (li ψ)).add ((li φ).mul_prod (lg ψ))).mono' ?_ (ae_of_all _ fun p => ?_)
      · exact (((Real.measurable_log.comp (measurable_fst.norm.max measurable_snd.norm)).mul
          (φ.continuous.measurable.comp measurable_fst)).mul (ψ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
      · show _ ≤ ‖Real.log ‖p.1‖ * φ p.1‖ * ‖ψ p.2‖ + ‖φ p.1‖ * ‖Real.log ‖p.2‖ * ψ p.2‖
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (Real.log _), Real.norm_eq_abs (Real.log _),
          Real.norm_eq_abs (Real.log _)]
        have h := abs_log_max ‖p.1‖ ‖p.2‖
        calc _ ≤ (|Real.log ‖p.1‖| + |Real.log ‖p.2‖|) * ‖φ p.1‖ * ‖ψ p.2‖ := by gcongr
          _ = _ := by ring
    refine (((MoT.S03A1B.ker_lk0 0 ⊤).int φ ψ).add i2).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, MoT.S03A1B.lk, latC]; ring

/-- The exponential moment of a pairing with the lateral field. -/
private theorem exp_lat (χ : Test ⊤) (a : ℝ) :
    ∫⁻ h, ENNReal.ofReal (Real.exp (a * h χ)) ∂gaussField ⊤ latC = ENNReal.ofReal (Real.exp (pair latC χ χ * a ^ 2 / 2)) := by
  have H : Gau ⊤ latC (gaussField ⊤ latC) id := isGauss_iff_gau.1 (isGauss_id.2 S08K.lat_gauss)
  obtain ⟨hV, hl⟩ := H.law ker_lat (φ := χ) trivial
  have hm : Measurable fun h : Fld ⊤ => h χ := measurable_eval χ
  have hl' : (gaussField ⊤ latC).map (fun h : Fld ⊤ => h χ) = gaussianReal 0 (pair latC χ χ).toNNReal := hl
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (a * x)) := by fun_prop
  have h1 : ∫⁻ h, ENNReal.ofReal (Real.exp (a * h χ)) ∂gaussField ⊤ latC =
      ∫⁻ x, ENNReal.ofReal (Real.exp (a * x)) ∂gaussianReal 0 (pair latC χ χ).toNNReal := by
    rw [← hl', lintegral_map hf hm]
  have h2 : ∫ x, Real.exp (a * x) ∂gaussianReal 0 (pair latC χ χ).toNNReal = Real.exp (pair latC χ χ * a ^ 2 / 2) := by
    have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := (pair latC χ χ).toNNReal)) a
    rw [Real.coe_toNNReal _ hV, zero_mul, zero_add] at h3
    exact h3
  have h4 : Integrable (fun x => Real.exp (a * x)) (gaussianReal 0 (pair latC χ χ).toNNReal) :=
    Integrable.of_integral_ne_zero (by rw [h2]; exact (Real.exp_pos _).ne')
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun x => (Real.exp_pos _).le), h2]

private theorem T_nonneg (s : ℝ) (z w : ℂ) : 0 ≤ Chaos.T s z w := by
  rw [Chaos.T_coe]; exact atScale_nonneg isMoll_bulkBump _ _ _

private theorem T_win {s : ℝ} (hs : 9 ≤ s) {z w : ℂ} (hz : z ∈ Kp) (h : Chaos.T s z w ≠ 0) : 3 / 10 ≤ ‖w‖ ∧ ‖w‖ ≤ 7 / 10 := by
  refine near_patch hz (exp_small hs) ?_
  by_contra h1
  exact h (by rw [Chaos.T_coe]; exact atScale_off isMoll_bulkBump (not_lt.1 h1))

private theorem T_mass (s : ℝ) (z : ℂ) : ∫ w, Chaos.T s z w = 1 := by
  simp only [Chaos.T_coe]; exact integral_atScale_one isMoll_bulkBump z s

private theorem T_int (s : ℝ) (z : ℂ) : Integrable fun w => Chaos.T s z w :=
  (Chaos.T s z).continuous.integrable_of_hasCompactSupport (Chaos.T s z).hasCompactSupport

/-- The variance of the lateral field against a test at a point of the patch. -/
private theorem pair_low {s : ℝ} (hs : 9 ≤ s) {z : ℂ} (hz : z ∈ Kp) :
    s + logEnergy bulkBump + Real.log (3 / 10) ≤ pair latC (Chaos.T s z) (Chaos.T s z) := by
  have hQ : 0 ≤ Chaos.Q s z := integral_nonneg fun u => mul_nonneg (isMoll_bulkBump.nonneg u) Real.posLog_nonneg
  have h1 := Chaos.pair_T s z s z
  rw [Chaos.E_self, pair_prod Chaos.ker_g] at h1
  have i1 := Chaos.ker_g.int (Chaos.T s z) (Chaos.T s z)
  have i2 : Integrable (fun p : ℂ × ℂ => Real.log (3 / 10) * (Chaos.T s z p.1 * Chaos.T s z p.2)) (volume.prod volume) :=
    ((T_int s z).mul_prod (T_int s z)).const_mul _
  have e2 : ∫ p : ℂ × ℂ, Real.log (3 / 10) * (Chaos.T s z p.1 * Chaos.T s z p.2) ∂(volume.prod volume) = Real.log (3 / 10) := by
    rw [integral_const_mul, integral_prod_mul (fun w => Chaos.T s z w) (fun w => Chaos.T s z w), T_mass, mul_one, mul_one]
  have h3 := integral_mono (i1.add i2) (ker_lat.int (Chaos.T s z) (Chaos.T s z)) fun p => by
    show MoT.Anc.bulkKer Chaos.gg p.1 p.2 * Chaos.T s z p.1 * Chaos.T s z p.2 +
      Real.log (3 / 10) * (Chaos.T s z p.1 * Chaos.T s z p.2) ≤ latC p.1 p.2 * Chaos.T s z p.1 * Chaos.T s z p.2
    by_cases p1 : Chaos.T s z p.1 = 0
    · simp only [p1, mul_zero, zero_mul, add_zero, le_refl]
    by_cases p2 : Chaos.T s z p.2 = 0
    · simp only [p2, mul_zero, add_zero, le_refl]
    obtain ⟨a1, a2⟩ := T_win hs hz p1
    obtain ⟨b1, b2⟩ := T_win hs hz p2
    have q1 : Real.posLog ‖p.1‖ = 0 := (Real.posLog_eq_zero_iff _).2 (by rw [abs_norm]; linarith)
    have q2 : Real.posLog ‖p.2‖ = 0 := (Real.posLog_eq_zero_iff _).2 (by rw [abs_norm]; linarith)
    have h4 : Real.log (3 / 10) ≤ Real.log (max ‖p.1‖ ‖p.2‖) := Real.log_le_log (by norm_num) (a1.trans (le_max_left _ _))
    have h5 : MoT.Anc.bulkKer Chaos.gg p.1 p.2 + Real.log (3 / 10) ≤ latC p.1 p.2 := by
      unfold MoT.Anc.bulkKer Chaos.gg latC
      rw [q1, q2]; linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (T_nonneg s z p.1) (T_nonneg s z p.2))
    linarith
  have h7 := integral_add i1 i2
  rw [pair_prod ker_lat]
  have h8 : ∫ p : ℂ × ℂ, (MoT.Anc.bulkKer Chaos.gg p.1 p.2 * Chaos.T s z p.1 * Chaos.T s z p.2 +
      Real.log (3 / 10) * (Chaos.T s z p.1 * Chaos.T s z p.2)) ∂(volume.prod volume) ≤ _ := h3
  rw [h7, e2, h1] at h8
  linarith

/-- The mean of the density under the lateral field is bounded below. -/
private theorem lat_dens (γ : ℝ) {s : ℝ} (hs : 9 ≤ s) {z : ℂ} (hz : z ∈ Kp) :
    ENNReal.ofReal (Real.exp (γ ^ 2 / 8 * Real.log (3 / 10))) ≤ ENNReal.ofReal (Real.exp (-(γ ^ 2 / 8) * (s + logEnergy bulkBump))) *
      ∫⁻ h, ENNReal.ofReal (Real.exp (γ / 2 * h (Chaos.T s z))) ∂gaussField ⊤ latC := by
  rw [exp_lat, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h := mul_le_mul_of_nonneg_left (pair_low hs hz) (show 0 ≤ γ ^ 2 / 8 by positivity)
  linarith

/-! ## The potential of the test -/

/-- The logarithmic potential of the mollifier is at least `log |y| - C`. -/
private theorem lp_low : ∃ C : ℝ, ∀ y : ℂ, y ≠ 0 → Real.log ‖y‖ - C ≤ MoT.S03A1B.lp bulkBump y := by
  have hd : MoT.S03A1B.Dns bulkBump := MoT.S03A5.dns_bulk
  obtain ⟨M, hM, hb⟩ := hd.log_aux
  refine ⟨40 + M, fun y hy => ?_⟩
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  rcases le_total 20 ‖y‖ with h | h
  · have h1 : ∫ w, Real.log (‖y‖ / 2) * bulkBump w ≤ MoT.S03A1B.lp bulkBump y := by
      refine integral_mono (hd.int.const_mul _) (hd.int_log y) fun w => ?_
      dsimp only
      by_cases hw : bulkBump w = 0
      · rw [hw, mul_zero, mul_zero]
      · have h2 := hd.supp w hw
        have h3 := norm_sub_norm_le y w
        exact mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (hd.nonneg w)
    rw [integral_const_mul, hd.mass, mul_one, Real.log_div hy0.ne' two_ne_zero] at h1
    have h4 := Real.log_two_lt_d9
    linarith
  · have h1 := (hd.lp_le y).trans (hb y).2
    have h2 := (abs_le.1 h1).1
    have h3 := Real.log_le_sub_one_of_pos hy0
    linarith

/-- `log max(|w|, |x|)` with `|w|` cut off below: a continuous kernel. -/
private def cg (w x : ℂ) : ℝ := Real.log (max (max ‖w‖ (3 / 10)) ‖x‖)

private theorem cg_cont : MoT.Anc.Cont2 cg (points ⊤) := by
  show ContinuousOn (fun p : ℂ × ℂ => Real.log (max (max ‖p.1‖ (3 / 10)) ‖p.2‖)) _
  refine Continuous.continuousOn (Continuous.log (by fun_prop) fun p => ?_)
  exact (lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_left _ _)) : (0 : ℝ) < _).ne'

/-- The potential which the tilt adds to the field. -/
private def pot (γ s : ℝ) (z : ℂ) : ℂ → ℝ := MoT.S03A12.potL latC ((γ / 2) • Chaos.T s z : Test ⊤)

private theorem pot_eq (γ : ℝ) {s : ℝ} (hs : 9 ≤ s) {z : ℂ} (hz : z ∈ Kp) :
    pot γ s z = MoT.S03A12.potL (MoT.Anc.bulkKer cg) ((γ / 2) • Chaos.T s z : Test ⊤) := by
  funext x
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show latC w x * (γ / 2 * Chaos.T s z w) = MoT.Anc.bulkKer cg w x * (γ / 2 * Chaos.T s z w)
  by_cases hw : Chaos.T s z w = 0
  · rw [hw, mul_zero, mul_zero, mul_zero]
  · unfold latC MoT.Anc.bulkKer cg
    rw [max_eq_left (T_win hs hz hw).1]

private theorem pot_cont (γ : ℝ) {s : ℝ} (hs : 9 ≤ s) {z : ℂ} (hz : z ∈ Kp) : ContinuousOn (pot γ s z) (points ⊤) := by
  rw [pot_eq γ hs hz]; exact MoT.S03A12.cont_bulk cg_cont _

private theorem pot_le {C : ℝ} (hC : ∀ y : ℂ, y ≠ 0 → Real.log ‖y‖ - C ≤ MoT.S03A1B.lp bulkBump y) {γ : ℝ} (hγ : 0 < γ) {n : ℕ}
    (hn : 2 ≤ n) {s : ℝ} (hs : 9 ≤ s) {z : ℂ} (hz : z ∈ Kp) {x : ℂ} (hx : ‖x‖ ≤ n) (hxz : x ≠ z) :
    pot γ s z x ≤ γ / 2 * (Real.log n + C - Real.log ‖x - z‖) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have i1 : Integrable fun w => MoT.Anc.bulkKer cg w x * ((γ / 2) • Chaos.T s z : Test ⊤) w :=
    MoT.S03F4.integrable_mul_test (MoT.S03A12.loc_bulk cg_cont trivial) _
  have i2 : Integrable fun w => kerC w x * Chaos.T s z w := MoT.S03A12.int_kerC _ x
  have i3 : Integrable fun w => Real.log n * Chaos.T s z w := (T_int s z).const_mul _
  have h1 : pot γ s z x ≤ ∫ w, γ / 2 * (kerC w x * Chaos.T s z w + Real.log n * Chaos.T s z w) := by
    rw [pot_eq γ hs hz]
    refine integral_mono i1 ((i2.add i3).const_mul _) fun w => ?_
    show MoT.Anc.bulkKer cg w x * (γ / 2 * Chaos.T s z w) ≤ γ / 2 * (kerC w x * Chaos.T s z w + Real.log n * Chaos.T s z w)
    by_cases hw : Chaos.T s z w = 0
    · rw [hw]; simp only [mul_zero, add_zero, le_refl]
    · have h2 := T_win hs hz hw
      have h3 : cg w x ≤ Real.log n := by
        refine Real.log_le_log (lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_left _ _)) : (0 : ℝ) < _) ?_
        exact max_le (max_le (by linarith) (by linarith)) hx
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (half_pos hγ).le (T_nonneg s z w))
      have h5 : MoT.Anc.bulkKer cg w x = kerC w x + cg w x := rfl
      rw [h5]; linarith
  have h6 : ∫ w, kerC w x * Chaos.T s z w = -Chaos.G s z x := by
    have e : ∀ w, kerC w x * Chaos.T s z w = -(Real.log ‖x - w‖ * atScale bulkBump z s w) := fun w => by
      rw [Chaos.T_coe]; unfold kerC; rw [norm_sub_rev w x]; ring
    simp only [e]
    rw [integral_neg, MoT.S03A1B.integral_atScale bulkBump z s fun w => Real.log ‖x - w‖, Chaos.G_eq]
  rw [integral_const_mul, integral_add i2 i3, h6, integral_const_mul, T_mass, mul_one] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (half_pos hγ).le)
  have hd : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  have h7 := hC (Real.exp s • (x - z)) (smul_ne_zero (Real.exp_pos s).ne' (sub_ne_zero.2 hxz))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, Real.log_mul (Real.exp_pos s).ne' hd.ne', Real.log_exp] at h7
  unfold Chaos.G
  linarith

/-- The factor of the area under the tilt. -/
private theorem fac_le {C : ℝ} (hC : ∀ y : ℂ, y ≠ 0 → Real.log ‖y‖ - C ≤ MoT.S03A1B.lp bulkBump y) {γ : ℝ} (hγ : 0 < γ) {n : ℕ}
    (hn : 2 ≤ n) {s : ℝ} (hs : 9 ≤ s) {z : ℂ} (hz : z ∈ Kp) {x : ℂ} (hx : ‖x‖ ≤ n) (hxz : x ≠ z) :
    Real.exp (γ * pot γ s z x) ≤ Real.exp (γ ^ 2 / 2 * (Real.log n + C)) * ‖x - z‖ ^ (-(γ ^ 2 / 2)) := by
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxz)), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h := mul_le_mul_of_nonneg_left (pot_le hC hγ hn hs hz hx hxz) hγ.le
  linarith

/-! ## The integral of the singular factor -/

/-- The small disk around `z`. -/
private def Bz (z : ℂ) : Set ℂ := Metric.ball z (1 / 20)

private theorem bz_meas (z : ℂ) : MeasurableSet (Bz z) := measurableSet_ball

private theorem bz_win {z x : ℂ} (hz : z ∈ Kp) (hx : x ∈ Bz z) : 3 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 7 / 10 :=
  near_patch hz (r := 1 / 20) (by norm_num) (mem_ball_iff_norm.1 hx)

/-- The singular factor near `z` against the area of `Y`. -/
private def Iz (γ : ℝ) (z : ℂ) (Y : PlaneField) : ℝ≥0∞ := ∫⁻ x in Bz z, edist x z ^ (-(γ ^ 2 / 2)) ∂planeArea γ Y

private theorem meas_edist (γ : ℝ) (z : ℂ) : Measurable fun x : ℂ => edist x z ^ (-(γ ^ 2 / 2)) :=
  (measurable_id.edist measurable_const).pow_const _

private theorem meas_area (γ : ℝ) : Measurable (planeArea γ) := S08K.ar_meas γ (V := deletedPlane) le_top

private theorem meas_near (γ : ℝ) (z : ℂ) : Measurable fun Y : PlaneField => (planeArea γ Y).restrict (Bz z) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [Measure.restrict_apply hS]
  exact (Measure.measurable_coe (hS.inter (bz_meas z))).comp (meas_area γ)

private theorem meas_Iz (γ : ℝ) (z : ℂ) : Measurable (Iz γ z) :=
  (Measure.measurable_lintegral (meas_edist γ z)).comp (meas_near γ z)

private theorem sing_fin {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∫⁻ x in Metric.ball (0 : ℂ) (1 / 20), edist x 0 ^ (-(γ ^ 2 / 2)) < ⊤ := by
  have hg : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have h : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(γ ^ 2 / 2))) (Metric.ball 0 (1 / 20)) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => y ^ (-(γ ^ 2 / 2))), Complex.finrank_real_complex]
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - γ ^ 2 / 2) (by norm_num : (0 : ℝ) < 1 / 20)).2
      (by linarith)).congr_fun (fun y hy => ?_) measurableSet_Ioo
    show y ^ (1 - γ ^ 2 / 2) = y ^ (2 - 1) • y ^ (-(γ ^ 2 / 2))
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, smul_eq_mul, sub_eq_add_neg, Real.rpow_add hy.1, Real.rpow_one]
  refine lt_of_eq_of_lt (lintegral_congr_ae (ae_restrict_of_ae ?_)) (hasFiniteIntegral_iff_enorm.1 h.2)
  have h0 : ∀ᵐ x : ℂ, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))
  filter_upwards [h0] with x hx
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_pos hx', Real.enorm_eq_ofReal (Real.rpow_nonneg hx'.le _)]

private theorem sing_shift (γ : ℝ) (z : ℂ) :
    ∫⁻ x in Bz z, edist x z ^ (-(γ ^ 2 / 2)) = ∫⁻ x in Metric.ball (0 : ℂ) (1 / 20), edist x 0 ^ (-(γ ^ 2 / 2)) := by
  rw [← lintegral_indicator (bz_meas z), ← lintegral_indicator measurableSet_ball,
    ← lintegral_sub_right_eq_self (μ := (volume : Measure ℂ))
      ((Metric.ball (0 : ℂ) (1 / 20)).indicator fun x => edist x 0 ^ (-(γ ^ 2 / 2))) z]
  refine lintegral_congr fun x => ?_
  have e : (x - z ∈ Metric.ball (0 : ℂ) (1 / 20)) ↔ x ∈ Bz z := by
    unfold Bz; rw [mem_ball_zero_iff, mem_ball_iff_norm]
  by_cases h : x ∈ Bz z
  · rw [indicator_of_mem h, indicator_of_mem (e.2 h), edist_dist, edist_dist, dist_zero_right, dist_eq_norm]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (e.1 h')]

/-- The mean area of the lateral field in a set of the window is at most its volume. -/
private theorem area_mean {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {B : Set ℂ} (hB : MeasurableSet B)
    (hw : ∀ x ∈ B, 3 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 7 / 10) : ∫⁻ Y, planeArea γ Y B ∂gaussField ⊤ latC ≤ volume B := by
  have hc : MoT.Anc.Cont2 MoT.S03A6B.lm (points deletedPlane) := MoT.S03A6B.lm_cont MoT.S03A6B.del_ne0
  have hs : B ⊆ points deletedPlane := fun x hx => S08K.mem_del.2 fun h0 => by
    have := (hw x hx).1
    rw [h0, norm_zero] at this; linarith
  have h1 := (S03A5.mean hγ).1 deletedPlane MoT.S03A6B.lm MoT.S03A6B.latD hc MoT.S03A6B.gauss_latD MoT.S03A6B.loc_latD B hs hB
  have hm : Measurable fun h : Fld deletedPlane => qArea γ h B := (Measure.measurable_coe hB).comp (S08K.area_meas γ deletedPlane)
  rw [MoT.S03A6B.latD, lintegral_map hm MoT.S03A6B.meas_rest] at h1
  refine (le_of_eq h1).trans ((setLIntegral_mono' hB fun x hx => ?_).trans (le_of_eq (setLIntegral_one B)))
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
  have h2 : MoT.S03A6B.lm x x ≤ 0 := by
    unfold MoT.S03A6B.lm
    rw [max_self]; exact Real.log_nonpos (norm_nonneg _) (by linarith [(hw x hx).2])
  have h3 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ) h2
  linarith

private theorem mean_Iz {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {z : ℂ} (hz : z ∈ Kp) :
    ∫⁻ Y, Iz γ z Y ∂gaussField ⊤ latC ≤ ∫⁻ x in Metric.ball (0 : ℂ) (1 / 20), edist x 0 ^ (-(γ ^ 2 / 2)) := by
  have hm := meas_near γ z
  have h1 : (gaussField ⊤ latC).bind (fun Y => (planeArea γ Y).restrict (Bz z)) ≤ volume.restrict (Bz z) := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.bind_apply hS hm.aemeasurable, Measure.restrict_apply hS]
    simp only [Measure.restrict_apply hS]
    exact area_mean hγ (hS.inter (bz_meas z)) fun x hx => bz_win hz hx.2
  have h2 := Measure.lintegral_bind (m := gaussField ⊤ latC) hm.aemeasurable (meas_edist γ z).aemeasurable
  unfold Iz
  rw [← h2, ← sing_shift γ z]
  exact lintegral_mono' h1 le_rfl

/-! ## The area after the tilt -/

private theorem area_tilt {C : ℝ} (hC : ∀ y : ℂ, y ≠ 0 → Real.log ‖y‖ - C ≤ MoT.S03A1B.lp bulkBump y) {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 9 ≤ s) {z : ℂ} (hz : z ∈ Kp) (W : ℝ) {b : TwoSided} (hb : S03S2.Good b) {Y : PlaneField}
    (hY : MoT.S03A2.AreaGood γ (restrictField deletedPlane Y)) :
    planeArea γ (Y + regular ⊤ (S08K.coneRad γ W b) + regular ⊤ (pot γ s z)) (Metric.ball 0 n) ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * (Real.log n + C)) * (1 / 20 : ℝ) ^ (-(γ ^ 2 / 2))) *
          planeArea γ (Y + regular ⊤ (S08K.coneRad γ W b)) (Metric.ball 0 n) +
        ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * (Real.log n + C))) * (ENNReal.ofReal (Real.exp (γ * (3 * Q γ))) * Iz γ z Y) := by
  obtain ⟨c1, c2⟩ := S08K.coneRad_loc (γ := γ) hb W ⊤
  obtain ⟨g1, e1⟩ := S08K.ar_add (γ := γ) (V := deletedPlane) le_top hY c1 c2
  have pc := pot_cont γ hs hz
  have pd : ContinuousOn (pot γ s z) (points deletedPlane) := pc.mono fun _ _ => trivial
  have e2 := (S08K.ar_add (γ := γ) (V := deletedPlane) le_top g1 (S03S2.loc_cont pc) pd).2
  rw [S08K.ar_plane, S08K.ar_plane] at e1 e2
  set c := Real.exp (γ ^ 2 / 2 * (Real.log n + C)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  set Ab := planeArea γ (Y + regular ⊤ (S08K.coneRad γ W b)) with hAb
  set a := γ ^ 2 / 2 with ha
  have ha0 : 0 < a := half_pos (pow_pos hγ.1 2)
  -- the area of the cone near `z`
  have h1 : Ab.restrict (Bz z) ≤ ENNReal.ofReal (Real.exp (γ * (3 * Q γ))) • (planeArea γ Y).restrict (Bz z) := by
    refine Measure.le_iff.2 fun S hS => ?_
    have hSB := hS.inter (bz_meas z)
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, Measure.restrict_apply hS, e1, withDensity_apply _ hSB,
      ← setLIntegral_const]
    refine setLIntegral_mono' hSB fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    obtain ⟨w1, w2⟩ := bz_win hz hx.2
    exact mul_le_mul_of_nonneg_left (coneRad_win hγ W b w1 w2).1 hγ.1.le
  have h2 : ∫⁻ x in Bz z, edist x z ^ (-a) ∂Ab ≤ ENNReal.ofReal (Real.exp (γ * (3 * Q γ))) * Iz γ z Y := by
    refine (lintegral_mono' h1 le_rfl).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, smul_eq_mul]; rfl
  -- the factor
  have h3 : ∀ x ∈ Metric.ball (0 : ℂ) n, ENNReal.ofReal (Real.exp (γ * pot γ s z x)) ≤
      ENNReal.ofReal (c * (1 / 20 : ℝ) ^ (-a)) + ENNReal.ofReal c * (Bz z).indicator (fun x => edist x z ^ (-a)) x := by
    intro x hx
    have hxn : ‖x‖ ≤ n := (mem_ball_zero_iff.1 hx).le
    by_cases hxB : x ∈ Bz z
    · refine le_trans ?_ le_add_self
      rw [indicator_of_mem hxB]
      by_cases hxz : x = z
      · rw [hxz, edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.2 ha0), ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne']
        exact le_top
      · have hd : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hd, ← ENNReal.ofReal_mul hc0.le]
        exact ENNReal.ofReal_le_ofReal (fac_le hC hγ.1 hn hs hz hxn hxz)
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      have hd : 1 / 20 ≤ ‖x - z‖ := by
        by_contra h; exact hxB (mem_ball_iff_norm.2 (not_le.1 h))
      have hxz : x ≠ z := fun h => by
        rw [h, sub_self, norm_zero] at hd; norm_num at hd
      refine (fac_le hC hγ.1 hn hs hz hxn hxz).trans (mul_le_mul_of_nonneg_left ?_ hc0.le)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hd (neg_nonpos.2 ha0.le)
  rw [e2, withDensity_apply _ measurableSet_ball]
  refine (setLIntegral_mono' measurableSet_ball h3).trans ?_
  have hmi : Measurable ((Bz z).indicator fun x => edist x z ^ (-a)) := (meas_edist γ z).indicator (bz_meas z)
  rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ hmi]
  refine add_le_add le_rfl (mul_le_mul' le_rfl (le_trans ?_ h2))
  rw [← lintegral_indicator (bz_meas z)]
  exact setLIntegral_le_lintegral _ _

/-! ## The good event -/

/-- A finite variable is bounded outside a small event. -/
private theorem tight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hf : ∀ᵐ ω ∂P, X ω < ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ N : ℕ, P {ω | X ω ≤ N}ᶜ ≤ ε := by
  have hm : Antitone fun N : ℕ => {ω | X ω ≤ N}ᶜ := fun N N' h =>
    compl_subset_compl.2 fun ω hω => le_trans (show X ω ≤ N from hω) (by exact_mod_cast h)
  have hs : ∀ N : ℕ, MeasurableSet {ω | X ω ≤ N} := fun N => measurableSet_le hX measurable_const
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun N : ℕ => (hs N).compl.nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  have h0 : P (⋂ N : ℕ, {ω | X ω ≤ N}ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hf)
    show ¬X ω < ⊤
    intro h
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt h.ne
    exact mem_iInter.1 hω N hN.le
  rw [h0] at ht
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const hε).exists
  exact ⟨N, hN.le⟩

/-- **The density is bounded below in the mean on the event that the area near the origin is bounded**, uniformly over the patch and
the small scales. -/
theorem low_dens {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A c : ℝ≥0, 0 < c ∧ ∀ z ∈ Kp, ∀ s : ℝ, 9 ≤ s →
      (c : ℝ≥0∞) ≤ ∫⁻ h in {h | planeArea γ h (Metric.ball 0 n) ≤ A}, ENNReal.ofReal (Chaos.D γ s z h) ∂coneField γ (4 - γ ^ 2) := by
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨C, hC⟩ := lp_low
  set W := 4 - γ ^ 2 with hWd
  set f : TwoSided × PlaneField → PlaneField := fun p => radField γ (firstHit 1 (coneDrift γ W) p.1) p.2 with hf
  have mf : AEMeasurable f (fieldSample ⊤ latC) := S08K.cone_meas γ W
  have mX : Measurable fun h : PlaneField => planeArea γ h (Metric.ball 0 n) :=
    (Measure.measurable_coe measurableSet_ball).comp (meas_area γ)
  have mS : ∀ a : ℝ≥0∞, MeasurableSet {h : PlaneField | planeArea γ h (Metric.ball 0 n) ≤ a} := fun a =>
    measurableSet_le mX measurable_const
  -- the constants of the good event
  obtain ⟨o, h8, ho3⟩ : ∃ o : ℝ≥0∞, 0 < o ∧ o + o + o ≤ 1 / 2 := by
    refine ⟨1 / 2 / 2 / 2, ENNReal.half_pos (ENNReal.half_pos (by norm_num)).ne', ?_⟩
    calc (1 / 2 / 2 / 2 + 1 / 2 / 2 / 2 + 1 / 2 / 2 / 2 : ℝ≥0∞)
        ≤ 1 / 2 / 2 / 2 + 1 / 2 / 2 / 2 + (1 / 2 / 2 / 2 + 1 / 2 / 2 / 2) :=
          add_le_add le_rfl le_self_add
      _ = 1 / 2 := by rw [ENNReal.add_halves, ENNReal.add_halves]
  have hot : o ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) (le_add_self.trans ho3)
  obtain ⟨N, hN⟩ := Fb_full h8
  obtain ⟨A₁, hA₁⟩ := tight (P := coneField γ W) mX ((S09D2.good_cone hγ hW).mono fun h hh => hh.2.1 n) h8
  set I₀ := ∫⁻ x in Metric.ball (0 : ℂ) (1 / 20), edist x 0 ^ (-(γ ^ 2 / 2)) with hI₀
  have hI : I₀ < ⊤ := sing_fin hγ
  set A₂ : ℝ≥0∞ := o⁻¹ * I₀ + 1 with hA₂
  have hA₂t : A₂ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h8.ne') hI.ne, ENNReal.one_ne_top⟩
  set k₁ := ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * (Real.log n + C)) * (1 / 20 : ℝ) ^ (-(γ ^ 2 / 2))) with hk₁
  set k₂ := ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * (Real.log n + C))) with hk₂
  set k₃ := ENNReal.ofReal (Real.exp (γ * (3 * Q γ))) with hk₃
  set A : ℝ≥0∞ := k₁ * A₁ + k₂ * (k₃ * A₂) with hA
  have hAt : A ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA₂t)⟩
  set r₁ := Real.exp (γ / 2 * -(3 * N + 3 * |coneDrift γ W|)) with hr₁
  set r₂ := Real.exp (γ ^ 2 / 8 * Real.log (3 / 10)) with hr₂
  have hr1 : 0 < r₁ := Real.exp_pos _
  have hr2 : 0 < r₂ := Real.exp_pos _
  have hr : 0 < r₁ * r₂ * (1 / 2) := by positivity
  refine ⟨A.toNNReal, (r₁ * r₂ * (1 / 2)).toNNReal, Real.toNNReal_pos.2 hr, fun z hz s hs => ?_⟩
  rw [ENNReal.coe_toNNReal hAt]
  set S : Set PlaneField := {h | planeArea γ h (Metric.ball 0 n) ≤ A} with hS
  set V : Set (TwoSided × PlaneField) := (Prod.fst ⁻¹' Fb (N : ℝ) ∩ f ⁻¹' {h | planeArea γ h (Metric.ball 0 n) ≤ A₁}) ∩
    Prod.snd ⁻¹' {Y | Iz γ z Y ≤ A₂} with hV
  have mI : MeasurableSet {Y : PlaneField | Iz γ z Y ≤ A₂} := measurableSet_le (meas_Iz γ z) measurable_const
  have mV : NullMeasurableSet V (fieldSample ⊤ latC) :=
    (((meas_Fb (N : ℝ)).preimage measurable_fst).nullMeasurableSet.inter (mf.nullMeasurableSet_preimage (mS _))).inter
      (mI.preimage measurable_snd).nullMeasurableSet
  -- the good event has probability at least one half
  have hVc : fieldSample ⊤ latC Vᶜ ≤ 1 / 2 := by
    have e : Vᶜ ⊆ (Prod.fst ⁻¹' (Fb (N : ℝ))ᶜ ∪ f ⁻¹' {h | planeArea γ h (Metric.ball 0 n) ≤ A₁}ᶜ) ∪
        Prod.snd ⁻¹' {Y | Iz γ z Y ≤ A₂}ᶜ := by
      intro q hq
      have hq' : ¬((q.1 ∈ Fb (N : ℝ) ∧ planeArea γ (f q) (Metric.ball 0 n) ≤ A₁) ∧ Iz γ z q.2 ≤ A₂) := hq
      rcases not_and_or.1 hq' with h | h
      · rcases not_and_or.1 h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have p1 : fieldSample ⊤ latC (Prod.fst ⁻¹' (Fb (N : ℝ))ᶜ) ≤ o := by
      have h := (measurePreserving_fst (μ := twoSided) (ν := gaussField ⊤ latC)).measure_preimage
        (meas_Fb (N : ℝ)).compl.nullMeasurableSet
      exact (le_of_eq h).trans hN
    have p2 : fieldSample ⊤ latC (f ⁻¹' {h | planeArea γ h (Metric.ball 0 n) ≤ A₁}ᶜ) ≤ o := by
      rw [← Measure.map_apply_of_aemeasurable mf (mS _).compl]; exact hA₁
    have p3 : fieldSample ⊤ latC (Prod.snd ⁻¹' {Y | Iz γ z Y ≤ A₂}ᶜ) ≤ o := by
      have h := (measurePreserving_snd (μ := twoSided) (ν := gaussField ⊤ latC)).measure_preimage mI.compl.nullMeasurableSet
      refine (le_of_eq h).trans ?_
      have h1 := meas_ge_le_lintegral_div (μ := gaussField ⊤ latC) (meas_Iz γ z).aemeasurable (ε := A₂) (by simp [hA₂]) hA₂t
      refine (measure_mono fun Y hY => ?_).trans (h1.trans ?_)
      · exact (not_le.1 (show ¬Iz γ z Y ≤ A₂ from hY)).le
      · refine ENNReal.div_le_of_le_mul ((mean_Iz hγ hz).trans ?_)
        rw [hA₂, mul_add, ← mul_assoc, ENNReal.mul_inv_cancel h8.ne' hot, one_mul]
        exact le_self_add
    have p4 := add_le_add ((measure_union_le _ _).trans (add_le_add p1 p2)) p3
    exact (measure_mono e).trans ((measure_union_le _ _).trans (p4.trans ho3))
  have hVp : (1 / 2 : ℝ≥0∞) ≤ fieldSample ⊤ latC V := by
    have h1 : (1 : ℝ≥0∞) ≤ fieldSample ⊤ latC V + 1 / 2 := by
      have h2 := measure_union_le (μ := fieldSample ⊤ latC) V Vᶜ
      rw [union_compl_self, measure_univ] at h2
      exact h2.trans (add_le_add le_rfl hVc)
    exact (ENNReal.add_le_add_iff_right (by norm_num)).1 ((ENNReal.add_halves 1).le.trans h1)
  -- the integral on the sample space
  have mD : Measurable fun h : PlaneField => ENNReal.ofReal (Chaos.D γ s z h) := by
    unfold Chaos.D
    exact (((measurable_eval (Chaos.T s z)).const_mul _).exp.const_mul _).ennreal_ofReal
  have mG : Measurable (S.indicator fun h => ENNReal.ofReal (Chaos.D γ s z h)) := mD.indicator (mS A)
  have e1 : ∫⁻ h in S, ENNReal.ofReal (Chaos.D γ s z h) ∂coneField γ W =
      ∫⁻ b, ∫⁻ Y, S.indicator (fun h => ENNReal.ofReal (Chaos.D γ s z h)) (f (b, Y)) ∂gaussField ⊤ latC ∂twoSided := by
    have cf : coneField γ W = (fieldSample ⊤ latC).map f := rfl
    rw [← lintegral_indicator (mS A), cf, lintegral_map' mG.aemeasurable mf]
    exact lintegral_prod _ (mG.comp_aemeasurable mf)
  rw [e1]
  have low : ENNReal.ofReal (r₁ * r₂) * fieldSample ⊤ latC V ≤
      ∫⁻ b, ∫⁻ Y, V.indicator (fun _ => ENNReal.ofReal (r₁ * r₂)) (b, Y) ∂gaussField ⊤ latC ∂twoSided := by
    rw [← lintegral_indicator_const₀ mV]
    exact lintegral_prod_le _
  have e0 : ((r₁ * r₂ * (1 / 2)).toNNReal : ℝ≥0∞) = ENNReal.ofReal (r₁ * r₂) * (1 / 2) := by
    show ENNReal.ofReal _ = _
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [e0]
  refine (mul_le_mul' le_rfl hVp).trans (low.trans (lintegral_mono_ae ?_))
  filter_upwards [S03S2.good_ae] with b hb
  by_cases hbN : b ∈ Fb (N : ℝ)
  swap
  · have h0 : ∀ Y, V.indicator (fun _ => ENNReal.ofReal (r₁ * r₂)) (b, Y) = 0 := fun Y =>
      indicator_of_notMem (fun h => hbN h.1.1) _
    simp only [h0, lintegral_zero]; exact bot_le
  obtain ⟨c1, c2⟩ := S08K.coneRad_loc (γ := γ) hb W ⊤
  set u := S08K.coneRad γ W b with hu
  have hfb : ∀ Y, f (b, Y) = Y + regular ⊤ u := fun Y => rfl
  simp only [hfb]
  -- the tilt
  obtain ⟨κ, hκ⟩ := MoT.S03A12.tilt_shift ker_lat (fun _ _ _ _ => rfl) S08K.lat_gauss ((γ / 2) • Chaos.T s z : Test ⊤)
    (S03S2.loc_cont (pot_cont γ hs hz))
  have hex : ∀ Y : PlaneField, MoT.S03A5.ex (Y ((γ / 2) • Chaos.T s z : Test ⊤)) =
      ENNReal.ofReal (Real.exp (γ / 2 * Y (Chaos.T s z))) := fun Y => by rw [map_smul, smul_eq_mul]; rfl
  simp only [hex] at hκ
  set Ks := Real.exp (-(γ ^ 2 / 8) * (s + logEnergy bulkBump)) with hKs
  have hKs0 : 0 < Ks := Real.exp_pos _
  have hκ2 : ENNReal.ofReal r₂ ≤ ENNReal.ofReal Ks * MoT.S03A5.ex κ := by
    have h1 := hκ (fun _ => 1) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at h1
    rw [← h1]; exact lat_dens γ hs hz
  have mt : Measurable fun Y : PlaneField => S.indicator (fun _ => (1 : ℝ≥0∞)) (Y + regular ⊤ u) :=
    (measurable_const.indicator (mS A)).comp (Lib.N2_3R.measurable_fld_iff.2 fun φ => (Lib.N25_2.measurable_eval φ).add_const _)
  have t1 : ∀ Y : PlaneField, ENNReal.ofReal r₁ * (ENNReal.ofReal Ks *
      (ENNReal.ofReal (Real.exp (γ / 2 * Y (Chaos.T s z))) * S.indicator (fun _ => (1 : ℝ≥0∞)) (Y + regular ⊤ u))) ≤
      S.indicator (fun h => ENNReal.ofReal (Chaos.D γ s z h)) (Y + regular ⊤ u) := by
    intro Y
    by_cases hYS : Y + regular ⊤ u ∈ S
    · rw [indicator_of_mem hYS, indicator_of_mem hYS, mul_one, ← ENNReal.ofReal_mul hKs0.le,
        ← ENNReal.ofReal_mul hr1.le, dens_add]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (dens_nonneg γ s z Y))
      refine mul_le_mul_of_nonneg_left ?_ (half_pos hγ.1).le
      rw [← test_const (-(3 * N + 3 * |coneDrift γ W|)) s z]
      refine test_mono ((locallyIntegrable_const _).locallyIntegrableOn _) c1 fun w hw => ?_
      obtain ⟨w1, w2⟩ := near_patch hz (exp_small hs) hw
      exact (coneRad_win hγ W b w1 w2).2 N hbN
    · rw [indicator_of_notMem hYS, mul_zero, mul_zero, mul_zero]; exact bot_le
  have t2 : ∀ᵐ Y ∂gaussField ⊤ latC, V.indicator (fun _ => ENNReal.ofReal (r₁ * r₂)) (b, Y) ≤
      ENNReal.ofReal (r₁ * r₂) * S.indicator (fun _ => (1 : ℝ≥0∞)) (Y + regular ⊤ (pot γ s z) + regular ⊤ u) := by
    filter_upwards [S08K.lat_good hγ] with Y hY
    by_cases hYV : (b, Y) ∈ V
    · have h1 : planeArea γ (Y + regular ⊤ u) (Metric.ball 0 n) ≤ A₁ := hYV.1.2
      have h2 : Iz γ z Y ≤ A₂ := hYV.2
      have h3 : Y + regular ⊤ (pot γ s z) + regular ⊤ u ∈ S := by
        rw [add_right_comm]
        exact (area_tilt hC hγ hn hs hz W hb hY).trans
          (add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)))
      rw [indicator_of_mem hYV, indicator_of_mem h3, mul_one]
    · rw [indicator_of_notMem hYV]; exact bot_le
  have j1 : ∫⁻ Y, ENNReal.ofReal r₁ * (ENNReal.ofReal Ks * (ENNReal.ofReal (Real.exp (γ / 2 * Y (Chaos.T s z))) *
      S.indicator (fun _ => (1 : ℝ≥0∞)) (Y + regular ⊤ u))) ∂gaussField ⊤ latC =
      ENNReal.ofReal r₁ * (ENNReal.ofReal Ks * (MoT.S03A5.ex κ *
        ∫⁻ Y, S.indicator (fun _ => (1 : ℝ≥0∞)) (Y + regular ⊤ (pot γ s z) + regular ⊤ u) ∂gaussField ⊤ latC)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg (fun x => ENNReal.ofReal r₁ * (ENNReal.ofReal Ks * x)) (hκ _ mt)
  refine (lintegral_mono_ae t2).trans (le_trans ?_ (lintegral_mono t1))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, j1, ENNReal.ofReal_mul hr1.le, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← mul_assoc (ENNReal.ofReal Ks)]
  exact mul_le_mul' hκ2 le_rfl

end MoT.N23.RayMom

#print axioms MoT.N23.RayMom.low_dens
