import MoT.S04L6F
import MoT.S03A1BT
import MoT.S03F1
import MoT.S03J1A
import MoT.S10Ck
import MoT.Num.N14_Pin
import MoT.Num.N14Def

/-!
# The length of a short boundary interval

The free field on the half-plane pinned at the semicircle of radius `R`. The approximations of the
boundary length of `(l, l + Δ)` are compared with the field at the bump of radius `Δ`: the two have a
covariance that does not depend on the point up to a bounded error, and this gives a bound of the
probability of a large length by a Gaussian integral of the form used in the sum over dyadic scales.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.S03F1 MoT.S03A1B MoT.S10
open QuantumZipper (foldedCircle)
open scoped ENNReal NNReal

namespace MoT.N14

/-- The kernel of the field. -/
def gKer (R : ℝ) : ℂ → ℂ → ℝ := pinKer kerH (foldedCircle 0 R)

theorem pot_kerH_fc {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    pot kerH (foldedCircle 0 R) z = -(2 * Real.log R) := by
  have hm : Measurable fun w : ℂ => (R : ℂ) * w := measurable_const_mul _
  have hint := (isPin_foldedCircle hR).int
  have key : ∀ a : ℂ, pot kerC (foldedCircle 0 R) a = pot kerC semi (a / R) - Real.log R := by
    intro a
    have : IsProbabilityMeasure semi := semi_isPin.prob
    have mk : Measurable (kerC a) := (Real.measurable_log.comp ((measurable_const.sub measurable_id).norm)).neg
    unfold pot
    rw [foldedCircle_scale hR, integral_map hm.aemeasurable mk.aestronglyMeasurable,
      integral_congr_ae (kerC_scale hR a), integral_sub (int_semi (a / R)) (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have e : star z / (R : ℂ) = star (z / R) := by
    rw [star_div₀]; congr 1; exact (Complex.conj_ofReal R).symm
  have h1 : ‖z / (R : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_of_nonneg hR.le]; exact (div_le_one hR).2 hz
  have h2 := pot_kerH_semi (z / R)
  rw [pot_kerH int_semi, ← e] at h2
  rw [pot_kerH hint, key, key]
  have h3 : Real.posLog ‖z / (R : ℂ)‖ = 0 := (Real.posLog_eq_zero_iff _).2 (by rwa [abs_norm])
  rw [h3] at h2
  linarith

theorem gKer_eq {R : ℝ} (hR : 0 < R) {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) : gKer R z w = kerH z w + 2 * Real.log R := by
  have : IsProbabilityMeasure (foldedCircle 0 R) := (isPin_foldedCircle hR).prob
  have h : ∀ᵐ u ∂foldedCircle 0 R, pot kerH (foldedCircle 0 R) u = -(2 * Real.log R) := by
    have hm : Measurable fun w : ℂ => (R : ℂ) * w := measurable_const_mul _
    have mp : MeasurableSet {u : ℂ | ‖u‖ ≤ R} := measurableSet_le measurable_norm measurable_const
    have : ∀ᵐ u ∂foldedCircle 0 R, ‖u‖ ≤ R := by
      rw [foldedCircle_scale hR]
      refine (ae_map_iff hm.aemeasurable mp).2 ?_
      filter_upwards [semi_norm] with v hv
      rw [norm_mul, Complex.norm_of_nonneg hR.le, hv, mul_one]
    filter_upwards [this] with u hu
    exact pot_kerH_fc hR hu
  unfold gKer pinKer
  rw [pot_kerH_fc hR hz, pot_kerH_fc hR hw, integral_congr_ae h, integral_const, probReal_univ, one_smul]
  ring

theorem gauss_gKer {R : ℝ} (hR : 0 < R) : IsGaussField hWin (gKer R) (fieldR R) :=
  isGaussField_pin_aux .half (isPin_foldedCircle hR)

/-- The covariance of the field. -/
def cov (R : ℝ) (φ ψ : ℂ → ℝ) : ℝ := ∫ z, ∫ w, gKer R z w * φ z * ψ w

theorem bump_norm {u : ℂ} (hu : edgeBump u ≠ 0) : ‖u‖ ≤ 1 := (S03A1B.edgeBump_ne hu).2.le

theorem mem_ball {x s R : ℝ} {a : ℂ} (hx : |x| + Real.exp (-s) ≤ R) (ha : edgeBump a ≠ 0) :
    ‖(x : ℂ) + Real.exp (-s) • a‖ ≤ R := by
  refine (norm_add_le _ _).trans (le_trans ?_ hx)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have := mul_le_mul_of_nonneg_left (bump_norm ha) (Real.exp_pos (-s)).le
  linarith

/-- **The covariance of two bumps, one inside the range of the other.** -/
theorem cov_near {R : ℝ} (hR : 0 < R) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s s' x x' : ℝ, s' ≤ s → 0 ≤ x - x' → x - x' ≤ Real.exp (-s') →
    |x| + Real.exp (-s) ≤ R → |x'| + Real.exp (-s') ≤ R →
    |cov R (atScale edgeBump (x : ℂ) s) (atScale edgeBump (x' : ℂ) s') - (2 * s' + 2 * Real.log R)| ≤ 2 * B := by
  obtain ⟨B, hB, hP⟩ := MoT.S04L6.dns_edge.prof
  refine ⟨B, hB, fun s s' x x' hs h0 h1 hx hx' => ?_⟩
  set F : ℂ → ℂ → ℝ := fun a b => gKer R ((x : ℂ) + Real.exp (-s) • a) ((x' : ℂ) + Real.exp (-s') • b) with hF
  have e : cov R (atScale edgeBump (x : ℂ) s) (atScale edgeBump (x' : ℂ) s') =
      ∫ a, edgeBump a * ∫ b, edgeBump b * F a b := by
    have inner : ∀ z, ∫ w, gKer R z w * atScale edgeBump (x : ℂ) s z * atScale edgeBump (x' : ℂ) s' w =
        (∫ b, edgeBump b * gKer R z ((x' : ℂ) + Real.exp (-s') • b)) * atScale edgeBump (x : ℂ) s z := by
      intro z
      rw [← integral_atScale edgeBump (x' : ℂ) s' (fun w => gKer R z w), ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only; ring
    unfold cov
    simp only [inner]
    rw [integral_atScale edgeBump (x : ℂ) s (fun z => ∫ b, edgeBump b * gKer R z ((x' : ℂ) + Real.exp (-s') • b))]
  set c : ℂ → ℂ := fun a => ((Real.exp s' * (x - x') : ℝ) : ℂ) + Real.exp (s' - s) • a with hc
  have hcn : ∀ a, edgeBump a ≠ 0 → ‖c a‖ ≤ 2 := by
    intro a ha
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖((Real.exp s' * (x - x') : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos s').le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have t2 : ‖Real.exp (s' - s) • a‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_one₀ (Real.exp_le_one_iff.2 (by linarith)) (norm_nonneg _) (bump_norm ha)
    linarith
  have hsub : ∀ a, (x : ℂ) + Real.exp (-s) • a - x' = Real.exp (-s') • c a := by
    intro a
    have e1 : Real.exp (-s') * (Real.exp s' * (x - x')) = x - x' := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have e2 : Real.exp (-s') * Real.exp (s' - s) = Real.exp (-s) := by rw [← Real.exp_add]; congr 1; ring
    simp only [hc, Complex.real_smul]
    rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, e1, e2, Complex.ofReal_sub]
    ring
  have hlog : ∀ v : ℂ, v ≠ 0 → Real.log ‖Real.exp (-s') • v‖ = -s' + Real.log ‖v‖ := by
    intro v hv
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hv),
      Real.log_exp]
  have hD := hP.toDns
  set c0 : ℝ := 2 * s' + 2 * Real.log R with hc0
  set G : ℂ → ℝ := fun a => c0 - lp edgeBump (c a) - lp edgeBump (star (c a)) with hG
  have mc : Measurable c := by
    simp only [hc]; exact measurable_const.add (measurable_const_smul _)
  have mG : Measurable G :=
    ((measurable_const.sub ((measurable_lp hD.cont).comp mc)).sub ((measurable_lp hD.cont).comp (continuous_star.measurable.comp mc)))
  have bG : ∀ a, edgeBump a ≠ 0 → |G a - c0| ≤ 2 * B := by
    intro a ha
    have b1 : ∀ v : ℂ, ‖v‖ ≤ 100 → |lp edgeBump v| ≤ B := fun v hv => (hD.lp_le v).trans (hP.pot v hv)
    have q1 := abs_le.1 (b1 (c a) ((hcn a ha).trans (by norm_num)))
    have q2 := abs_le.1 (b1 (star (c a)) (by rw [norm_star]; exact (hcn a ha).trans (by norm_num)))
    simp only [hG]
    exact abs_le.2 ⟨by linarith [q1.2, q2.2], by linarith [q1.1, q2.1]⟩
  have inner : ∀ a, edgeBump a * ∫ b, edgeBump b * F a b = edgeBump a * G a := by
    intro a
    by_cases ha : edgeBump a = 0
    · simp [ha]
    congr 1
    have hstar : ∀ b, ‖c a - star b‖ = ‖star (c a) - b‖ := fun b => by rw [← norm_star, star_sub, star_star]
    have ae1 : ∀ᵐ b : ℂ ∂volume, edgeBump b * F a b =
        c0 * edgeBump b - Real.log ‖c a - b‖ * edgeBump b - Real.log ‖star (c a) - b‖ * edgeBump b := by
      filter_upwards [volume.ae_ne (c a), volume.ae_ne (star (c a))] with b n1 n2
      by_cases hb : edgeBump b = 0
      · simp [hb]
      have m1 := mem_ball hx ha
      have m2 := mem_ball hx' hb
      have z1 : c a - b ≠ 0 := sub_ne_zero.2 (Ne.symm n1)
      have z2 : c a - star b ≠ 0 := by
        refine sub_ne_zero.2 fun h => n2 ?_
        rw [h, star_star]
      have w1 : (x : ℂ) + Real.exp (-s) • a - ((x' : ℂ) + Real.exp (-s') • b) = Real.exp (-s') • (c a - b) := by
        rw [smul_sub, ← hsub]; ring
      have w2 : (x : ℂ) + Real.exp (-s) • a - star ((x' : ℂ) + Real.exp (-s') • b) = Real.exp (-s') • (c a - star b) := by
        rw [smul_sub, ← hsub, star_add, show star (Real.exp (-s') • b) = Real.exp (-s') • star b by
          rw [star_smul, star_trivial (Real.exp (-s'))], show star (x' : ℂ) = x' from Complex.conj_ofReal x']
        abel
      simp only [hF]
      rw [gKer_eq hR m1 m2]
      unfold kerH
      rw [w1, w2, hlog _ z1, hlog _ z2, ← hstar, hc0]
      ring
    have i0 : Integrable fun b => c0 * edgeBump b := hD.int.const_mul _
    have i01 : Integrable fun b => c0 * edgeBump b - Real.log ‖c a - b‖ * edgeBump b := i0.sub (hD.int_log _)
    rw [integral_congr_ae ae1, integral_sub i01 (hD.int_log _), integral_sub i0 (hD.int_log _), integral_const_mul, hD.mass,
      mul_one]
    rfl
  rw [e]
  simp only [inner]
  have e2 : (fun a => edgeBump a * G a) = fun a => edgeBump a * (if edgeBump a = 0 then c0 else G a) := by
    funext a; split_ifs with h0 <;> simp [h0]
  have mG' : Measurable fun a => if edgeBump a = 0 then c0 else G a :=
    Measurable.ite (hD.cont.measurable (measurableSet_singleton 0)) measurable_const mG
  have bG' : ∀ a, |(if edgeBump a = 0 then c0 else G a) - c0| ≤ 2 * B := by
    intro a
    split_ifs with h0
    · rw [sub_self, abs_zero]; positivity
    · exact bG a h0
  rw [e2]
  refine hD.avg ?_ fun a _ => bG' a
  refine (hD.int.mul_const (|c0| + 2 * B)).mono' (hD.cont.measurable.mul mG').aestronglyMeasurable (ae_of_all _ fun a => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hD.nonneg a), Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (hD.nonneg a)
  linarith [abs_sub_abs_le_abs_sub (if edgeBump a = 0 then c0 else G a) c0, bG' a]

/-! ## Gaussian facts -/

/-- Exponential tilt of a centred Gaussian. -/
theorem tilt_gauss (v : ℝ≥0) (l : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x * ENNReal.ofReal (Real.exp (l * x)) ∂gaussianReal 0 v =
      ENNReal.ofReal (Real.exp (l ^ 2 * v / 2)) * ∫⁻ x, g (x + l * v) ∂gaussianReal 0 v := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have e1 : ∫⁻ x, g (x + l * v) ∂gaussianReal 0 v = ∫⁻ x, g x ∂gaussianReal (l * v) v := by
    rw [← lintegral_map hg (measurable_add_const _), gaussianReal_map_add_const, zero_add]
  rw [e1, gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg,
    ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hg)]
  refine lintegral_congr fun x => ?_
  have key : gaussianPDFReal 0 v x * Real.exp (l * x) = Real.exp (l ^ 2 * v / 2) * gaussianPDFReal (l * v) v x := by
    simp only [gaussianPDFReal_def]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have key' := congrArg ENNReal.ofReal key
  rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ENNReal.ofReal_mul (Real.exp_pos _).le] at key'
  simp only [Pi.mul_apply, gaussianPDF]
  rw [mul_comm (g x), ← mul_assoc, key', mul_assoc]

/-- A monotone function has almost the larger mean under the larger variance. -/
theorem gauss_mono {v w : ℝ≥0} (h : v ≤ w) {F : ℝ → ℝ≥0∞} (hF : Monotone F) :
    ∫⁻ x, F x ∂gaussianReal 0 v ≤ 2 * ∫⁻ x, F x ∂gaussianReal 0 w := by
  set d : ℝ≥0 := w - v with hd
  have e : gaussianReal 0 w = (gaussianReal 0 v).conv (gaussianReal 0 d) := by
    rw [gaussianReal_conv_gaussianReal, add_zero, hd, add_tsub_cancel_of_le h]
  have half : 1 ≤ 2 * gaussianReal 0 d (Ici 0) := by
    have s : gaussianReal 0 d (Iic 0) = gaussianReal 0 d (Ici 0) := by
      have hn : (gaussianReal 0 d).map (fun x => -x) = gaussianReal 0 d := by rw [gaussianReal_map_neg, neg_zero]
      conv_lhs => rw [← hn]
      rw [Measure.map_apply measurable_neg measurableSet_Iic]
      congr 1
      ext x; simp
    have u : (univ : Set ℝ) ⊆ Iic 0 ∪ Ici 0 := fun x _ => le_total x 0
    have := (measure_mono u).trans (measure_union_le (μ := gaussianReal 0 d) _ _)
    rwa [measure_univ, s, ← two_mul] at this
  have low : gaussianReal 0 d (Ici 0) * ∫⁻ x, F x ∂gaussianReal 0 v ≤ ∫⁻ x, F x ∂gaussianReal 0 w := by
    rw [e, Measure.lintegral_conv hF.measurable]
    rw [lintegral_lintegral_swap (show Measurable (Function.uncurry fun x y : ℝ => F (x + y)) from
      hF.measurable.comp (measurable_fst.add measurable_snd)).aemeasurable]
    rw [mul_comm, ← lintegral_indicator_const measurableSet_Ici]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hy]
      exact lintegral_mono fun x => hF (le_add_of_nonneg_right hy)
    · rw [indicator_of_notMem hy]; exact zero_le
  calc ∫⁻ x, F x ∂gaussianReal 0 v = 1 * ∫⁻ x, F x ∂gaussianReal 0 v := (one_mul _).symm
    _ ≤ 2 * gaussianReal 0 d (Ici 0) * ∫⁻ x, F x ∂gaussianReal 0 v := mul_le_mul_left half _
    _ = 2 * (gaussianReal 0 d (Ici 0) * ∫⁻ x, F x ∂gaussianReal 0 v) := mul_assoc _ _ _
    _ ≤ 2 * ∫⁻ x, F x ∂gaussianReal 0 w := mul_le_mul_right low _

/-- **The shift of one pairing by the exponential of another.** -/
theorem shift_field {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ} {h : Ω → Fld U}
    (H : Gau (⊤ : Submodule ℝ (Test U)) K P h) (hK : Ker U K) (φ ψ : Test U) (a : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (h ω ψ) * ENNReal.ofReal (Real.exp (a * (h ω φ - h ω ψ))) ∂P =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2 * (pair K φ φ - 2 * pair K φ ψ + pair K ψ ψ))) *
        ∫⁻ ω, g (h ω ψ + a * (pair K φ ψ - pair K ψ ψ)) ∂P := by
  have := H.prob
  obtain ⟨hv, lawX⟩ := H.law hK (show ψ ∈ (⊤ : Submodule ℝ (Test U)) from trivial)
  set v := pair K ψ ψ with hvdef
  set c : ℝ := pair K φ ψ - v with hcdef
  set k : ℝ := c / v with hkdef
  set χ : Test U := φ - (1 + k) • ψ with hχ
  have hχv : ∀ ω, h ω χ = h ω φ - (1 + k) * h ω ψ := fun ω => by rw [hχ, map_sub, map_smul, smul_eq_mul]
  have mX := H.memLp hK (show ψ ∈ (⊤ : Submodule ℝ (Test U)) from trivial)
  have mF := H.memLp hK (show φ ∈ (⊤ : Submodule ℝ (Test U)) from trivial)
  have cFX : cov[fun ω => h ω φ, fun ω => h ω ψ; P] = pair K φ ψ := H.cov hK trivial trivial
  have cXX : cov[fun ω => h ω ψ, fun ω => h ω ψ; P] = v := H.cov hK trivial trivial
  have cFF : cov[fun ω => h ω φ, fun ω => h ω φ; P] = pair K φ φ := H.cov hK trivial trivial
  have hck : c = k * v := by
    by_cases h0 : v = 0
    · have z : ∀ᵐ ω ∂P, h ω ψ = 0 := by
        have : ∀ᵐ x ∂P.map (fun ω => h ω ψ), x = 0 := by
          rw [lawX, h0, Real.toNNReal_zero, gaussianReal_zero_var]
          exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
        exact ae_of_ae_map (H.aem ψ) this
      have : pair K φ ψ = 0 := by
        rw [← cFX]
        unfold covariance
        refine integral_eq_zero_of_ae ?_
        have e0 : P[fun ω => h ω ψ] = 0 := integral_eq_zero_of_ae z
        filter_upwards [z] with ω hω
        rw [hω, e0, sub_zero, mul_zero]
        rfl
      rw [hcdef, this, h0, mul_zero, sub_zero]
    · rw [hkdef, div_mul_cancel₀ _ h0]
  have mkX : MemLp (fun ω => (1 + k) * h ω ψ) 2 P := mX.const_mul _
  have eχ : (fun ω => h ω χ) = (fun ω => h ω φ) - fun ω => (1 + k) * h ω ψ := funext hχv
  have cXW : cov[fun ω => h ω ψ, fun ω => h ω χ; P] = 0 := by
    rw [eχ, covariance_sub_right mX mF mkX, covariance_const_mul_right, covariance_comm, cFX, cXX]
    linear_combination hck
  have vW : pair K χ χ = pair K φ φ - 2 * pair K φ ψ + v - k ^ 2 * v := by
    have e1 : cov[fun ω => h ω χ, fun ω => h ω χ; P] = pair K χ χ := H.cov hK trivial trivial
    have m2 : MemLp ((fun ω => h ω φ) - fun ω => (1 + k) * h ω ψ) 2 P := mF.sub mkX
    rw [← e1, eχ, covariance_sub_left mF mkX m2, covariance_sub_right mF mF mkX, covariance_sub_right mkX mF mkX,
      covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_right,
      covariance_comm (fun ω => h ω ψ) (fun ω => h ω φ), cFF, cFX, cXX]
    have hp : pair K φ ψ = v + k * v := by rw [← hck, hcdef]; ring
    clear_value k
    rw [hp]
    ring
  obtain ⟨hw, lawW⟩ := H.law hK (show χ ∈ (⊤ : Submodule ℝ (Test U)) from trivial)
  have ind : IndepFun (fun ω => h ω ψ) (fun ω => h ω χ) P :=
    ((H.gaussian hK).hasGaussianLaw_prodMk (s := ⟨ψ, trivial⟩) (t := ⟨χ, trivial⟩)).indepFun_of_covariance_eq_zero cXW
  set G : ℝ → ℝ≥0∞ := fun x => g x * ENNReal.ofReal (Real.exp (a * k * x)) with hG
  set E : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (a * y)) with hE
  have mG : Measurable G := hg.mul (by fun_prop)
  have mE : Measurable E := by fun_prop
  have split : ∀ ω, g (h ω ψ) * ENNReal.ofReal (Real.exp (a * (h ω φ - h ω ψ))) = G (h ω ψ) * E (h ω χ) := by
    intro ω
    simp only [hG, hE]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hχv]
    congr 3
    ring
  have prod : ∫⁻ ω, G (h ω ψ) * E (h ω χ) ∂P = (∫⁻ ω, G (h ω ψ) ∂P) * ∫⁻ ω, E (h ω χ) ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (mG.comp_aemeasurable (H.aem ψ)) (mE.comp_aemeasurable (H.aem χ))
      (ind.comp mG mE)
  have eW : ∫⁻ ω, E (h ω χ) ∂P = ENNReal.ofReal (Real.exp (a ^ 2 / 2 * pair K χ χ)) := by
    rw [← lintegral_map' mE.aemeasurable (H.aem χ), lawW]
    have hi : Integrable (fun x : ℝ => Real.exp (a * x)) (gaussianReal 0 (pair K χ χ).toNNReal) := integrable_exp_mul_gaussianReal _
    have hq := congrFun (mgf_id_gaussianReal (μ := 0) (v := (pair K χ χ).toNNReal)) a
    simp only [mgf, id] at hq
    simp only [hE]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le), hq]
    congr 2
    rw [Real.coe_toNNReal _ hw]; ring
  have eX : ∫⁻ ω, G (h ω ψ) ∂P =
      ENNReal.ofReal (Real.exp ((a * k) ^ 2 * v / 2)) * ∫⁻ ω, g (h ω ψ + a * c) ∂P := by
    have m1 : Measurable fun x => g (x + a * c) := hg.comp (measurable_add_const _)
    rw [← lintegral_map' mG.aemeasurable (H.aem ψ), ← lintegral_map' m1.aemeasurable (H.aem ψ), lawX]
    simp only [hG]
    rw [tilt_gauss _ _ hg, Real.coe_toNNReal _ hv]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [hck, mul_assoc]
  rw [lintegral_congr split, prod, eW, eX, mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  rw [vW]; ring

/-- **Splitting off a Gaussian factor** that is only weakly dependent on the remaining one. -/
theorem split_factor {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P] {lam : Measure α} [SFinite lam]
    {X : Ω → ℝ} (hX : Measurable X) {W : α → Ω → ℝ≥0∞} (hW : Measurable fun p : Ω × α => W p.2 p.1) {m : α → ℝ≥0∞} {d : α → ℝ}
    {a D M ε : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hM : 0 < M) (hε : 0 < ε)
    (hs : ∀ᵐ i ∂lam, |d i| ≤ D ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ ω, g (X ω) * W i ω ∂P = m i * ∫⁻ ω, g (X ω + d i) ∂P)
    (hmM : ∫⁻ i, m i ∂lam ≤ ENNReal.ofReal M) :
    ∫⁻ ω, min 1 (ENNReal.ofReal (Real.exp (a * X ω) / ε) * ∫⁻ i, W i ω ∂lam) ∂P ≤
      ENNReal.ofReal (1 + Real.exp (a * D)) * ∫⁻ ω, ENNReal.ofReal (min 1 (Real.exp (a * X ω) * M / ε)) ∂P := by
  set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (min 1 (Real.exp (a * X ω) * M / ε)) with hF
  set g : ℝ → ℝ≥0∞ := fun x => if Real.exp (a * x) * M < ε then ENNReal.ofReal (Real.exp (a * x) / ε) else 0 with hg
  have mg : Measurable g :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have mF : Measurable F := by
    have : Measurable fun x : ℝ => ENNReal.ofReal (min 1 (Real.exp (a * x) * M / ε)) := by fun_prop
    exact this.comp hX
  have mgW : Measurable fun p : Ω × α => g (X p.1) * W p.2 p.1 := (mg.comp (hX.comp measurable_fst)).mul hW
  have pt : ∀ ω, min 1 (ENNReal.ofReal (Real.exp (a * X ω) / ε) * ∫⁻ i, W i ω ∂lam) ≤ F ω + ∫⁻ i, g (X ω) * W i ω ∂lam := by
    intro ω
    by_cases h : Real.exp (a * X ω) * M < ε
    · refine (min_le_right _ _).trans (le_add_left ?_)
      have e : g (X ω) = ENNReal.ofReal (Real.exp (a * X ω) / ε) := if_pos h
      rw [lintegral_const_mul _ (show Measurable fun i => W i ω from hW.comp measurable_prodMk_left), e]
    · refine (min_le_left _ _).trans (le_add_right ?_)
      have : min 1 (Real.exp (a * X ω) * M / ε) = 1 := min_eq_left ((one_le_div hε).2 (not_lt.1 h))
      simp only [hF, this, ENNReal.ofReal_one, le_refl]
  set K : ℝ := Real.exp (a * D) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (mul_nonneg ha hD)
  set G : Ω → ℝ≥0∞ := fun ω => min (ENNReal.ofReal (Real.exp (a * X ω) / ε)) (ENNReal.ofReal M⁻¹) with hGdef
  have mGG : Measurable G := by
    have : Measurable fun x : ℝ => min (ENNReal.ofReal (Real.exp (a * x) / ε)) (ENNReal.ofReal M⁻¹) := by fun_prop
    exact this.comp hX
  have bound : ∀ x e : ℝ, |e| ≤ D →
      g (x + e) ≤ ENNReal.ofReal K * min (ENNReal.ofReal (Real.exp (a * x) / ε)) (ENNReal.ofReal M⁻¹) := by
    intro x e he
    simp only [hg]
    split_ifs with h
    swap
    · exact zero_le
    have e1 : Real.exp (a * (x + e)) ≤ K * Real.exp (a * x) := by
      rw [hK, ← Real.exp_add, Real.exp_le_exp, mul_add, add_comm (a * D)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) ha)
    rw [← ENNReal.ofReal_mono.map_min, ← ENNReal.ofReal_mul (zero_le_one.trans hK1)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hK1)]
    refine le_min ?_ ?_
    · rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hε).2 e1
    · have : Real.exp (a * (x + e)) / ε ≤ M⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ hε hM, one_mul]
        exact h.le
      exact this.trans (le_mul_of_one_le_left (inv_nonneg.2 hM.le) hK1)
  have second : ∫⁻ ω, ∫⁻ i, g (X ω) * W i ω ∂lam ∂P ≤ ENNReal.ofReal K * ∫⁻ ω, F ω ∂P := by
    rw [lintegral_lintegral_swap mgW.aemeasurable]
    have h1 : ∀ᵐ i ∂lam, ∫⁻ ω, g (X ω) * W i ω ∂P ≤ m i * (ENNReal.ofReal K * ∫⁻ ω, G ω ∂P) := by
      filter_upwards [hs] with i hi
      rw [hi.2 g mg, ← lintegral_const_mul _ mGG]
      exact mul_le_mul_right (lintegral_mono fun ω => bound _ _ hi.1) _
    refine (lintegral_mono_ae h1).trans ?_
    have fin : ENNReal.ofReal K * ∫⁻ ω, G ω ∂P ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => min_le_right _ _))
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [lintegral_mul_const' _ _ fin]
    refine (mul_le_mul_left hmM _).trans_eq ?_
    rw [mul_left_comm, ← lintegral_const_mul _ mGG]
    congr 1
    refine lintegral_congr fun ω => ?_
    simp only [hGdef, hF]
    rw [← (ENNReal.ofReal_mono.map_min), ← ENNReal.ofReal_mul hM.le]
    congr 1
    rw [mul_min_of_nonneg _ _ hM.le, mul_inv_cancel₀ hM.ne', min_comm]
    congr 1
    ring
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left mF, ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one, add_mul, one_mul]
  exact add_le_add le_rfl second

/-- The mass of an open interval does not grow in a vague limit. -/
theorem vague_Ioo_le {I : Set ℝ} {νs : ℕ → Measure ℝ} {ν : Measure ℝ} (H : QuantumZipper.IsVagueLimitOnR I νs ν) {l r : ℝ}
    (hlr : l < r) (hI : Ioo l r ⊆ I) {t : ℝ≥0∞} (ht : t < ν (Ioo l r)) : ∀ᶠ j in atTop, t < νs j (Ioo l r) := by
  set c : ℕ → Set ℝ := fun n => Icc (l + (r - l) / (n + 3)) (r - (r - l) / (n + 3)) with hc
  have mono : Monotone c := by
    intro n n' h
    have : (r - l) / (n' + 3) ≤ (r - l) / (n + 3) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.add_le_add_right h 3)
    exact Icc_subset_Icc (by linarith) (by linarith)
  have sub : ∀ n, c n ⊆ Ioo l r := by
    intro n x hx
    have : 0 < (r - l) / (n + 3) := div_pos (by linarith) (by positivity)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have U : ⋃ n, c n = Ioo l r := by
    refine Subset.antisymm (iUnion_subset sub) fun x hx => ?_
    have hm : 0 < min (x - l) (r - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
    obtain ⟨n, hn⟩ := exists_nat_gt ((r - l) / min (x - l) (r - x))
    have : (r - l) / (n + 3) ≤ min (x - l) (r - x) := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hm] at hn
      nlinarith
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · linarith [this.trans (min_le_left _ _)]
    · linarith [this.trans (min_le_right _ _)]
  rw [← U, mono.measure_iUnion] at ht
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 ht
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_Icc : IsCompact (c n)) isOpen_Ioo (sub n)
  have lim := H.2.2 f f.continuous f2 (f3.trans hI)
  have f0 : ∀ x, 0 ≤ f x := fun x => (f4 x).1
  have le1 : ∀ μ : Measure ℝ, ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ (Ioo l r) := by
    intro μ
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ f0) f.continuous.aestronglyMeasurable]
    refine ENNReal.ofReal_toReal_le.trans ?_
    rw [← lintegral_indicator_one measurableSet_Ioo]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Ioo l r
    · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_one.2 (f4 x).2
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (f3 h)), ENNReal.ofReal_zero]; exact zero_le
  have low : t < ENNReal.ofReal (∫ x, f x ∂ν) := by
    refine hn.trans_le ?_
    have fin : ν (tsupport f) < ⊤ := H.2.1 _ f2 (f3.trans hI)
    have i1 : Integrable f ν := by
      have i0 : Integrable ((tsupport f).indicator (fun _ : ℝ => (1 : ℝ))) ν :=
        (integrable_indicator_iff (isClosed_tsupport _).measurableSet).2 (integrableOn_const fin.ne)
      refine i0.mono' f.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (f0 x)]
      by_cases hx : x ∈ tsupport f
      · rw [indicator_of_mem hx]; exact (f4 x).2
      · rw [image_eq_zero_of_notMem_tsupport hx, indicator_of_notMem hx]
    rw [ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ f0), ← lintegral_indicator_one (show MeasurableSet (c n) from measurableSet_Icc)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ c n
    · rw [indicator_of_mem hx, f1 hx]; simp
    · rw [indicator_of_notMem hx]; exact zero_le
  filter_upwards [(ENNReal.tendsto_ofReal lim).eventually_const_lt low] with j hj
  exact hj.trans_le (le1 _)

set_option maxHeartbeats 1000000 in
/-- **The length of a short interval.** -/
theorem gap_law {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) : ∃ C K c₀ : ℝ, 0 < C ∧ 0 < K ∧ ∀ l Δ ε u : ℝ, 0 ≤ l → 0 < Δ → l + Δ < R → 0 < ε →
    Real.log (R / Δ) + c₀ ≤ u →
    fieldR R {h | ENNReal.ofReal ε < qLen γ h (Ioo l (l + Δ))} ≤
      ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (min 1 (K / ε * Real.exp (-(1 + γ ^ 2 / 4) * -Real.log Δ + z)))
        ∂gaussianReal 0 (γ ^ 2 / 2 * u).toNNReal := by
  obtain ⟨B, hB, hcov⟩ := cov_near hR
  set I := logEnergy (evenPart edgeBump) with hI
  set a : ℝ := γ / 2 with haa
  have ha : 0 ≤ a := by positivity
  set C₁ : ℝ := Real.exp (γ ^ 2 * B - γ ^ 2 / 4 * I) with hC₁
  refine ⟨(1 + Real.exp (a * (a * (4 * B)))) * 2, C₁, B, by positivity, Real.exp_pos _, fun l Δ ε u hl hΔ hlR hε hu => ?_⟩
  have hP := gauss_gKer hR
  have H : Gau (⊤ : Submodule ℝ (Test hWin)) (gKer R) (fieldR R) id := isGauss_iff_gau.1 (isGauss_id.2 hP)
  have hK : Ker hWin (gKer R) := MoT.S03J1.ker_pin (ker_kerH hWin) (good_of_pin .half (isPin_foldedCircle hR))
  have := H.prob
  set s₀ : ℝ := -Real.log Δ with hs₀
  have es₀ : Real.exp (-s₀) = Δ := by rw [hs₀, neg_neg, Real.exp_log hΔ]
  set ψ : Test hWin := edT s₀ l with hψ
  set X : HField → ℝ := fun h => h ψ with hXdef
  have mX : Measurable X := measurable_eval ψ
  set J := Ioo l (l + Δ) with hJ
  set M : ℝ := C₁ * (Δ * Real.exp (-(γ ^ 2 / 4) * s₀)) with hM
  have hM0 : 0 < M := by positivity
  have pe : ∀ s s' x x' : ℝ, pair (gKer R) (edT s x) (edT s' x') = cov R (atScale edgeBump (x : ℂ) s) (atScale edgeBump (x' : ℂ) s') := by
    intro s s' x x'
    unfold pair cov
    simp only [edT_coe]
  have habs : ∀ {x : ℝ}, x ∈ J → |x| = x := fun hx => abs_of_nonneg (hl.trans hx.1.le)
  have hl' : |l| + Real.exp (-s₀) ≤ R := by rw [abs_of_nonneg hl, es₀]; exact hlR.le
  have vψ := abs_le.1 (hcov s₀ s₀ l l le_rfl (by rw [sub_self]) (by rw [sub_self]; exact (Real.exp_pos _).le) hl' hl')
  rw [← pe] at vψ
  -- the bound at one large scale
  have one : ∃ N₀ : ℝ, ∀ j : ℕ, N₀ ≤ 2 ^ j → fieldR R {h | ENNReal.ofReal ε < lenSeq γ h j J} ≤
      ENNReal.ofReal (1 + Real.exp (a * (a * (4 * B)))) *
        ∫⁻ h, ENNReal.ofReal (min 1 (Real.exp (a * X h) * M / ε)) ∂fieldR R := by
    have hgap : 0 < R - (l + Δ) := by linarith
    refine ⟨max (max s₀ (-Real.log (R - (l + Δ)))) 1, fun j hj => ?_⟩
    set N : ℕ := 2 ^ j with hN
    have hNr : ((N : ℕ) : ℝ) = 2 ^ j := by rw [hN]; push_cast; ring
    have hN0 : (0 : ℝ) < N := by rw [hNr]; positivity
    have hNs : s₀ ≤ N := by rw [hNr]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans hj
    have hNg : Real.exp (-(N : ℝ)) ≤ R - (l + Δ) := by
      have : -Real.log (R - (l + Δ)) ≤ N := by rw [hNr]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans hj
      rw [← Real.exp_log hgap, Real.exp_le_exp]
      linarith
    set lam : Measure (ℝ × ℝ) := (volume.restrict J).prod (volume.restrict (Ioc (N : ℝ) (2 * N))) with hlam
    set cs : ℝ → ℝ := fun s => Real.exp (-(γ ^ 2 / 4) * (s + I)) with hcs
    set W : ℝ × ℝ → HField → ℝ≥0∞ := fun i h =>
      ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (lenDens γ h i.2 i.1 * Real.exp (-(a * X h))) with hWd
    have mD : Measurable fun p : HField × ℝ × ℝ => lenDens γ p.1 p.2.1 p.2.2 := by
      have h : Measurable fun p : HField × ℝ × ℝ => (ENNReal.ofReal (lenDens γ p.1 p.2.1 p.2.2)).toReal :=
        (MoT.S04L6.measurable_dens).ennreal_toReal
      convert h using 1
      funext p; exact (ENNReal.toReal_ofReal (by unfold lenDens; positivity)).symm
    have mW : Measurable fun p : HField × ℝ × ℝ => W p.2 p.1 := by
      have m1 : Measurable fun p : HField × ℝ × ℝ => lenDens γ p.1 p.2.2 p.2.1 :=
        mD.comp (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
      exact measurable_const.mul
        ((m1.mul (((mX.comp measurable_fst).const_mul a).neg.exp)).ennreal_ofReal)
    clear_value W
    set m : ℝ × ℝ → ℝ≥0∞ := fun i => ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (cs i.2 *
      Real.exp (a ^ 2 / 2 * (pair (gKer R) (edT i.2 i.1) (edT i.2 i.1) - 2 * pair (gKer R) (edT i.2 i.1) ψ +
        pair (gKer R) ψ ψ))) with hmd
    set d : ℝ × ℝ → ℝ := fun i => a * (pair (gKer R) (edT i.2 i.1) ψ - pair (gKer R) ψ ψ) with hdd
    -- the facts at one point and one scale
    have pt : ∀ x ∈ J, ∀ s ∈ Ioc (N : ℝ) (2 * N), |d (x, s)| ≤ a * (4 * B) ∧
        m (x, s) ≤ ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (C₁ * Real.exp (-(γ ^ 2 / 4) * s₀)) := by
      intro x hx s hs
      have hs0 : s₀ ≤ s := hNs.trans hs.1.le
      have hxs : |x| + Real.exp (-s) ≤ R := by
        rw [habs hx]
        have : Real.exp (-s) ≤ Real.exp (-(N : ℝ)) := Real.exp_le_exp.2 (by linarith [hs.1])
        linarith [hx.2]
      have v1 := abs_le.1 (hcov s s x x le_rfl (by rw [sub_self]) (by rw [sub_self]; exact (Real.exp_pos _).le) hxs hxs)
      have v2 := abs_le.1 (hcov s s₀ x l hs0 (by linarith [hx.1]) (by rw [es₀]; linarith [hx.2]) hxs hl')
      rw [← pe] at v1 v2
      rw [← hψ] at v2 vψ
      constructor
      · simp only [hdd]
        rw [abs_mul, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [v2.1, vψ.2], by linarith [v2.2, vψ.1]⟩) ha
      · simp only [hmd, hcs]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        rw [hC₁, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have q : pair (gKer R) (edT s x) (edT s x) - 2 * pair (gKer R) (edT s x) ψ + pair (gKer R) ψ ψ ≤ 2 * (s - s₀) + 8 * B := by
          linarith [v1.2, v2.1, vψ.2]
        have := mul_le_mul_of_nonneg_left q (show (0 : ℝ) ≤ a ^ 2 / 2 by positivity)
        rw [haa] at this ⊢
        nlinarith
    have aemem : ∀ᵐ i ∂lam, i.1 ∈ J ∧ i.2 ∈ Ioc (N : ℝ) (2 * N) := by
      rw [hlam, Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)
    have hs : ∀ᵐ i ∂lam, |d i| ≤ a * (4 * B) ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
        ∫⁻ h, g (X h) * W i h ∂fieldR R = m i * ∫⁻ h, g (X h + d i) ∂fieldR R := by
      filter_upwards [aemem] with i hi
      refine ⟨(pt _ hi.1 _ hi.2).1, fun g hg => ?_⟩
      have e1 : ∀ h : HField, g (X h) * W i h = (ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (cs i.2)) *
          (g (X h) * ENNReal.ofReal (Real.exp (a * (h (edT i.2 i.1) - h ψ)))) := by
        intro h
        have e2 : lenDens γ h i.2 i.1 * Real.exp (-(a * X h)) = cs i.2 * Real.exp (a * (h (edT i.2 i.1) - h ψ)) := by
          have e3 : lenDens γ h i.2 i.1 = cs i.2 * Real.exp (a * h (edT i.2 i.1)) := rfl
          rw [e3, mul_assoc, ← Real.exp_add, hXdef]
          congr 2; ring
        simp only [hWd]
        rw [e2, ENNReal.ofReal_mul (show 0 ≤ cs i.2 from (Real.exp_pos _).le)]
        ring
      have mi : Measurable fun h : HField => g (X h) * ENNReal.ofReal (Real.exp (a * (h (edT i.2 i.1) - h ψ))) :=
        (hg.comp mX).mul ((((measurable_eval (edT i.2 i.1)).sub mX).const_mul a).exp.ennreal_ofReal)
      rw [lintegral_congr e1, lintegral_const_mul _ mi]
      have sf := shift_field H hK (edT i.2 i.1) ψ a hg
      simp only [id] at sf
      rw [sf]
      simp only [hmd, hdd, hXdef]
      rw [ENNReal.ofReal_mul (show 0 ≤ cs i.2 from (Real.exp_pos _).le)]
      ring
    have hmM : ∫⁻ i, m i ∂lam ≤ ENNReal.ofReal M := by
      refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (C₁ * Real.exp (-(γ ^ 2 / 4) * s₀)))
        (by filter_upwards [aemem] with i hi; exact (pt _ hi.1 _ hi.2).2)).trans ?_
      have vol : lam univ = ENNReal.ofReal Δ * ENNReal.ofReal N := by
        rw [hlam, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ, hJ,
          Real.volume_Ioo, Real.volume_Ioc]
        congr 2 <;> ring
      rw [lintegral_const, vol, ← ENNReal.ofReal_mul (inv_nonneg.2 hN0.le), ← ENNReal.ofReal_mul hΔ.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg _ ?_)
      rw [hM]
      field_simp
    have len : ∀ h : HField, lenSeq γ h j J ≤ ENNReal.ofReal (Real.exp (a * X h)) * ∫⁻ i, W i h ∂lam := by
      intro h
      have e1 : lenSeq γ h j J = ∫⁻ x in J, ENNReal.ofReal ((N : ℝ)⁻¹ * ∫ s in (N : ℝ)..(2 * N : ℝ), lenDens γ h s x) := by
        unfold lenSeq lenApp
        rw [withDensity_apply _ measurableSet_Ioo]
      have le2 : ∀ x : ℝ, ENNReal.ofReal ((N : ℝ)⁻¹ * ∫ s in (N : ℝ)..(2 * N : ℝ), lenDens γ h s x) ≤
          ENNReal.ofReal (Real.exp (a * X h)) * ∫⁻ s in Ioc (N : ℝ) (2 * N), W (x, s) h := by
        intro x
        have i1 : ENNReal.ofReal (∫ s in (N : ℝ)..(2 * N : ℝ), lenDens γ h s x) ≤
            ∫⁻ s in Ioc (N : ℝ) (2 * N), ENNReal.ofReal (lenDens γ h s x) := by
          rw [intervalIntegral.integral_of_le (by linarith), integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun s => by unfold lenDens; positivity)
            ((show Measurable fun s => lenDens γ h s x from
              mD.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aestronglyMeasurable)]
          exact ENNReal.ofReal_toReal_le
        have mW' : Measurable fun s : ℝ => W (x, s) h := mW.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hN0.le), ← lintegral_const_mul _ mW']
        refine (mul_le_mul_right i1 _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun s => le_of_eq ?_
        simp only [hWd]
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos (a * X h)).le, mul_comm (Real.exp (a * X h)), mul_assoc,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have mWh : Measurable fun i : ℝ × ℝ => W i h := mW.comp (measurable_const.prodMk measurable_id)
      rw [e1, hlam, lintegral_prod _ mWh.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun x => le2 x
    have sp := split_factor (P := fieldR R) (lam := lam) mX mW (m := m) (d := d) ha (show 0 ≤ a * (4 * B) by positivity) hM0 hε hs hmM
    refine le_trans ?_ sp
    set F : HField → ℝ≥0∞ := fun h => min 1 (ENNReal.ofReal (Real.exp (a * X h) / ε) * ∫⁻ i, W i h ∂lam) with hFd
    have mF : Measurable F :=
      measurable_const.min (((mX.const_mul a).exp.div_const ε).ennreal_ofReal.mul mW.lintegral_prod_right')
    have sub : {h | ENNReal.ofReal ε < lenSeq γ h j J} ⊆ {h | 1 ≤ F h} := by
      intro h hh
      show (1 : ℝ≥0∞) ≤ min 1 (ENNReal.ofReal (Real.exp (a * X h) / ε) * ∫⁻ i, W i h ∂lam)
      refine le_min le_rfl ?_
      have h2 := (lt_of_lt_of_le (show ENNReal.ofReal ε < lenSeq γ h j J from hh) (len h)).le
      rw [ENNReal.ofReal_div_of_pos hε, ENNReal.div_eq_inv_mul, mul_assoc]
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hε).ne') (Or.inl ENNReal.ofReal_ne_top),
        one_mul]
      exact h2
    refine (measure_mono sub).trans ?_
    have := mul_meas_ge_le_lintegral₀ mF.aemeasurable 1 (μ := fieldR R)
    rwa [one_mul] at this
  obtain ⟨N₀, one⟩ := one
  -- pass to the limit
  have lim : fieldR R {h | ENNReal.ofReal ε < qLen γ h J} ≤
      ENNReal.ofReal (1 + Real.exp (a * (a * (4 * B)))) *
        ∫⁻ h, ENNReal.ofReal (min 1 (Real.exp (a * X h) * M / ε)) ∂fieldR R := by
    set E : ℕ → Set HField := fun j => {h | ENNReal.ofReal ε < lenSeq γ h j J} with hE
    have sub : {h | ENNReal.ofReal ε < qLen γ h J} ⊆ ⋃ n, ⋂ j, ⋂ (_ : n ≤ j), E j := by
      intro h hh
      simp only [mem_setOf_eq, qLen, qLenOn] at hh
      split_ifs at hh with hv
      swap
      · simp at hh
      have hI : J ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 => by
        rw [mem_singleton_iff] at h0
        linarith [hx.1]
      have ev := vague_Ioo_le hv.choose_spec (show l < l + Δ by linarith) hI hh
      obtain ⟨n, hn⟩ := eventually_atTop.1 ev
      exact mem_iUnion.2 ⟨n, mem_iInter₂.2 fun j hj => hn j hj⟩
    refine (measure_mono sub).trans ?_
    have mono : Monotone fun n => ⋂ j, ⋂ (_ : n ≤ j), E j := fun n n' h =>
      subset_iInter₂ fun j hj => iInter₂_subset j (h.trans hj)
    rw [mono.measure_iUnion]
    refine iSup_le fun n => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt N₀ (one_lt_two : (1 : ℝ) < 2)
    have : N₀ ≤ 2 ^ (max n k) := hk.le.trans (pow_le_pow_right₀ one_le_two (le_max_right _ _))
    exact (measure_mono (iInter₂_subset (max n k) (le_max_left _ _))).trans (one _ this)
  -- the Gaussian factor
  have law := H.law hK (show ψ ∈ (⊤ : Submodule ℝ (Test hWin)) from trivial)
  simp only [id] at law
  set v := pair (gKer R) ψ ψ with hv
  set F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (min 1 (C₁ / ε * Real.exp (-(1 + γ ^ 2 / 4) * s₀ + z))) with hFF
  have mF : Measurable F := by fun_prop
  have monoF : Monotone F := fun x y h => ENNReal.ofReal_le_ofReal (min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)))
  have eF : ∀ h : HField, ENNReal.ofReal (min 1 (Real.exp (a * X h) * M / ε)) = F (a * X h) := by
    intro h
    have e1 : Δ = Real.exp (-s₀) := es₀.symm
    have e2 : Real.exp (-(1 + γ ^ 2 / 4) * s₀ + a * X h) = Real.exp (-s₀) * Real.exp (-(γ ^ 2 / 4) * s₀) * Real.exp (a * X h) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [hFF, e2, ← e1, hM]
    congr 2
    ring
  have gs : ∫⁻ h, ENNReal.ofReal (min 1 (Real.exp (a * X h) * M / ε)) ∂fieldR R ≤
      2 * ∫⁻ z, F z ∂gaussianReal 0 (γ ^ 2 / 2 * u).toNNReal := by
    rw [lintegral_congr eF, ← lintegral_map (f := fun x => F (a * x)) (mF.comp (measurable_const_mul a)) mX]
    have l2 : (fieldR R).map X = gaussianReal 0 v.toNNReal := law.2
    rw [l2, ← lintegral_map mF (measurable_const_mul a), gaussianReal_map_const_mul, mul_zero]
    refine gauss_mono ?_ monoF
    have hRΔ : Real.log (R / Δ) = Real.log R + s₀ := by rw [Real.log_div hR.ne' hΔ.ne', hs₀]; ring
    have vu : v ≤ 2 * u := by
      rw [hv, hψ]; linarith [vψ.2]
    have h2 : a ^ 2 * v ≤ γ ^ 2 / 2 * u := by
      have := mul_le_mul_of_nonneg_left vu (sq_nonneg a)
      rw [haa] at this ⊢
      nlinarith
    have hu0 : 0 ≤ γ ^ 2 / 2 * u := le_trans (mul_nonneg (sq_nonneg a) law.1) h2
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ law.1, Real.coe_toNNReal _ hu0]
    exact h2
  refine lim.trans ((mul_le_mul_right gs _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (p := 1 + Real.exp (a * (a * (4 * B)))) (by positivity), ENNReal.ofReal_ofNat, mul_assoc]

end MoT.N14
