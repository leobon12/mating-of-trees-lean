import MoT.Num.N14_1
import MoT.Num.N14_2
import MoT.Num.N14_Aux
import MoT.S03F1
import MoT.S03F1C
import MoT.S03J1A
import MoT.S03S2H
import MoT.S03A2
import MoT.S04L5G
import MoT.S15A52E

/-!
# For 14.4: the shift of the pinned field along its kernel, and the Palm formula for the counts
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Convolution

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15 MoT.S03F1 MoT.S03A2

/-- The kernel of the half-plane field pinned on the unit semicircle. -/
abbrev K0 : ℂ → ℂ → ℝ := pinKer kerH semi

/-- Its law. -/
abbrev mu0 : Measure HField := gaussField hWin K0

theorem ker0 : Ker hWin K0 := MoT.S03J1.ker_pin (ker_kerH hWin) (good_of_pin Flat.half semi_isPin)

theorem gau0 : Gau ⊤ K0 mu0 (id : HField → HField) :=
  isGauss_iff_gau.1 (isGauss_id.2 (isGaussField_pin Flat.half semi_isPin))

/-! ## The kernel -/

theorem locInt_logd (x : ℂ) : LocallyIntegrable (fun z : ℂ => Real.log ‖z - x‖) := by
  refine locallyIntegrable_iff.2 fun k hk => ?_
  have h : IntegrableOn (fun z : ℂ => Real.log ‖z‖) ((fun z : ℂ => z - x) '' k) :=
    QuantumZipper.K3.locallyIntegrable_log_norm.integrableOn_isCompact
      (hk.image (continuous_id.sub continuous_const))
  exact ((measurePreserving_sub_right (volume : Measure ℂ) x).integrableOn_image
    (MeasurableEquiv.subRight x).measurableEmbedding).1 h

theorem cont_posLogN : Continuous fun z : ℂ => Real.posLog ‖z‖ := by
  have h := (good_of_pin (U := hWin) (K := kerH) Flat.half semi_isPin).cont
  have e : (fun z : ℂ => Real.posLog ‖z‖) = fun z => -(pot kerH semi z) / 2 := by
    funext z; rw [pot_kerH_semi]; ring
  rw [e]
  exact h.neg.div_const 2

theorem K0_eq (z w : ℂ) :
    K0 z w = -Real.log ‖z - w‖ - Real.log ‖z - star w‖ + 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖) :=
  semi_pin.2 z w

theorem norm_sub_star (z w : ℂ) : ‖z - star w‖ = ‖star z - w‖ := by
  have e : star z - w = star (z - star w) := by rw [star_sub, star_star]
  rw [e, norm_star]

theorem int_logd (z : ℂ) (ψ : HTest) : Integrable fun w : ℂ => Real.log ‖z - w‖ * ψ w := by
  have h := (locInt_logd z).integrable_smul_right_of_hasCompactSupport ψ.continuous ψ.hasCompactSupport
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul]
  rw [norm_sub_rev]

theorem cont_logPot (ψ : HTest) : Continuous fun z : ℂ => ∫ w, Real.log ‖z - w‖ * ψ w := by
  have h := ψ.hasCompactSupport.continuous_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    ψ.continuous (locInt_logd 0)
  refine h.congr fun z => ?_
  rw [convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [ContinuousLinearMap.mul_apply', sub_zero]
  exact mul_comm _ _

/-- The potential of a test function in `K0`. -/
def Kpsi (ψ : HTest) (z : ℂ) : ℝ := ∫ w, K0 z w * ψ w

theorem Kpsi_eq (ψ : HTest) (z : ℂ) :
    Kpsi ψ z = -(∫ w, Real.log ‖z - w‖ * ψ w) - (∫ w, Real.log ‖star z - w‖ * ψ w)
      + 2 * Real.posLog ‖z‖ * (∫ w, ψ w) + 2 * ∫ w, Real.posLog ‖w‖ * ψ w := by
  have i1 := (int_logd z ψ).neg
  have i2 := int_logd (star z) ψ
  have i3 : Integrable fun w : ℂ => 2 * Real.posLog ‖z‖ * ψ w := (integrable_test ψ).const_mul _
  have i4 : Integrable fun w : ℂ => 2 * (Real.posLog ‖w‖ * ψ w) :=
    ((cont_posLogN.mul ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left).const_mul 2
  have e : (fun w => K0 z w * ψ w) = fun w => -(Real.log ‖z - w‖ * ψ w) - Real.log ‖star z - w‖ * ψ w
      + 2 * Real.posLog ‖z‖ * ψ w + 2 * (Real.posLog ‖w‖ * ψ w) := by
    funext w
    rw [K0_eq, norm_sub_star]; ring
  have i12 : Integrable fun w : ℂ => -(Real.log ‖z - w‖ * ψ w) - Real.log ‖star z - w‖ * ψ w := i1.sub i2
  have i123 : Integrable fun w : ℂ => -(Real.log ‖z - w‖ * ψ w) - Real.log ‖star z - w‖ * ψ w
      + 2 * Real.posLog ‖z‖ * ψ w := i12.add i3
  unfold Kpsi
  rw [e, integral_add i123 i4, integral_add i12 i3, integral_sub (by exact i1) i2, integral_neg,
    integral_const_mul, integral_const_mul]

theorem cont_Kpsi (ψ : HTest) : Continuous (Kpsi ψ) := by
  rw [show Kpsi ψ = _ from funext (Kpsi_eq ψ)]
  refine Continuous.add (Continuous.add (Continuous.sub (cont_logPot ψ).neg ?_) ?_) continuous_const
  · exact (cont_logPot ψ).comp continuous_star
  · exact (continuous_const.mul cont_posLogN).mul continuous_const

theorem reg_Kpsi (ψ φ : HTest) : regular hWin (Kpsi ψ) φ = pair K0 φ ψ := by
  rw [Lib.N25_2.regular_apply ((cont_Kpsi ψ).locallyIntegrable.locallyIntegrableOn _) φ]
  unfold pair
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Kpsi]
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun w => by ring)

/-- The singular shift at the boundary point `x`. -/
def Sx (c x : ℝ) : HField := regular hWin fun z => c * K0 z (x : ℂ)

theorem locInt_Kx (c x : ℝ) : LocallyIntegrable (fun z : ℂ => c * K0 z (x : ℂ)) := by
  have h1 := (locInt_logd (x : ℂ)).add (locInt_logd (star (x : ℂ)))
  have h2 : Continuous fun z : ℂ => 2 * (Real.posLog ‖z‖ + Real.posLog ‖(x : ℂ)‖) :=
    continuous_const.mul (cont_posLogN.add continuous_const)
  have h3 := ((h2.locallyIntegrable (μ := volume)).sub h1).smul c
  have e : (fun z : ℂ => c * K0 z (x : ℂ)) =
      c • ((fun z : ℂ => 2 * (Real.posLog ‖z‖ + Real.posLog ‖(x : ℂ)‖)) -
        ((fun z : ℂ => Real.log ‖z - (x : ℂ)‖) + fun z : ℂ => Real.log ‖z - star (x : ℂ)‖)) := by
    funext z
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, K0_eq]
    ring
  rw [e]
  exact h3

theorem Sx_apply (c x : ℝ) (φ : HTest) : Sx c x φ = c * Kpsi φ x := by
  unfold Sx Kpsi
  rw [Lib.N25_2.regular_apply ((locInt_Kx c x).locallyIntegrableOn _) φ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show c * K0 z x * φ z = c * (K0 x z * φ z)
  rw [ker0.symm z x]; ring

/-! ## Shifts -/

theorem meas_add (v : HField) : Measurable fun G : HField => G + v :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ => (measurable_eval φ).add_const (v φ)

/-- Adding a fixed distribution, as a measurable equivalence. -/
def shiftEq (v : HField) : HField ≃ᵐ HField where
  toFun G := G + v
  invFun G := G - v
  left_inv G := add_sub_cancel_right G v
  right_inv G := sub_add_cancel G v
  measurable_toFun := meas_add v
  measurable_invFun := Lib.N2_3R.measurable_fld_iff.2 fun φ => (measurable_eval φ).sub_const (v φ)

theorem meas_addS (c : ℝ) : Measurable fun p : ℝ × HField => p.2 + Sx c p.1 := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun p : ℝ × HField => (p.2 + Sx c p.1) φ) = fun p => p.2 φ + c * Kpsi φ p.1 := by
    funext p
    show p.2 φ + Sx c p.1 φ = _
    rw [Sx_apply]
  rw [e]
  exact ((measurable_eval φ).comp measurable_snd).add
    ((((cont_Kpsi φ).comp Complex.continuous_ofReal).measurable.comp measurable_fst).const_mul c)

/-- **Cameron–Martin** for the pinned field. -/
theorem cm_shift (ψ : HTest) : mu0.map (fun G => G + regular hWin (Kpsi ψ)) =
    mu0.withDensity fun G => ENNReal.ofReal (Real.exp (G ψ - pair K0 ψ ψ / 2)) := by
  have H := gau0
  have hK := ker0
  obtain ⟨v, hv⟩ : ∃ v, v = pair K0 ψ ψ := ⟨_, rfl⟩
  rw [← hv]
  obtain ⟨hv0, hlaw⟩ := H.law hK (φ := ψ) Submodule.mem_top
  simp only [id_eq] at hlaw
  rw [← hv] at hv0 hlaw
  have hexp : Integrable (fun G : HField => Real.exp (1 * G ψ)) mu0 := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) 1
    rw [← hlaw] at h
    exact (integrable_map_measure h.aestronglyMeasurable (measurable_eval ψ).aemeasurable).1 h
  have hm : Measurable fun G : HField => ENNReal.ofReal (Real.exp (G ψ - v / 2)) :=
    (Real.measurable_exp.comp ((measurable_eval ψ).sub_const _)).ennreal_ofReal
  have hint : Integrable (fun G : HField => Real.exp (G ψ - v / 2)) mu0 := by
    refine (hexp.div_const (Real.exp (v / 2))).congr (Eventually.of_forall fun G => ?_)
    simp only [one_mul]
    rw [Real.exp_sub]
  have : IsFiniteMeasure (mu0.withDensity fun G => ENNReal.ofReal (Real.exp (G ψ - v / 2))) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  refine fld_law_ext fun φ => ?_
  have hcis : Measurable fun G : HField => cis (G φ) := continuous_cis.measurable.comp (measurable_eval φ)
  rw [integral_map (meas_add _).aemeasurable hcis.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e1 : ∀ G : HField, cis ((G + regular hWin (Kpsi ψ)) φ) = cis (G φ) * cis (pair K0 φ ψ) := by
    intro G
    have : (G + regular hWin (Kpsi ψ)) φ = G φ + pair K0 φ ψ := by
      show G φ + regular hWin (Kpsi ψ) φ = _
      rw [reg_Kpsi]
    rw [this]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  obtain ⟨a, hav⟩ : ∃ a, a * v = pair K0 φ ψ := by
    refine ⟨pair K0 φ ψ / v, ?_⟩
    by_cases h0 : v = 0
    · have hz : (fun G : HField => G ψ ^ 2) =ᵐ[mu0] 0 := by
        refine (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
          (H.memLp hK (φ := ψ) Submodule.mem_top).integrable_sq).1 ?_
        have := H.sq hK (φ := ψ) Submodule.mem_top
        simp only [id_eq] at this ⊢
        rw [this, ← hv, h0]
      have hm' := H.mul hK (φ := φ) (ψ := ψ) Submodule.mem_top Submodule.mem_top
      simp only [id_eq] at hm'
      have : ∫ G : HField, G φ * G ψ ∂mu0 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hz] with G hG
        have : G ψ = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hG
        simp [this]
      rw [← hm', this, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ h0
  obtain ⟨χ, hχd⟩ : ∃ χ : HTest, χ = φ - a • ψ := ⟨_, rfl⟩
  have hχ : ∀ G : HField, G χ = G φ - a * G ψ := fun G => by
    rw [hχd, map_sub, map_smul, smul_eq_mul]
  have hχψ : pair K0 χ ψ = 0 := by
    have : form hK χ ψ = form hK φ ψ - a * form hK ψ ψ := by
      rw [hχd, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [form_apply] at this
    rw [this, ← hv, hav, sub_self]
  have hχχ : pair K0 χ χ = pair K0 φ φ - a ^ 2 * v := by
    have : form hK χ χ = form hK φ φ - a * form hK φ ψ - a * form hK ψ φ + a * a * form hK ψ ψ := by
      rw [hχd]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    simp only [form_apply] at this
    rw [this, pair_symm hK ψ φ, ← hv, ← hav]; ring
  have hind : IndepFun (fun G : HField => G χ) (fun G : HField => G ψ) mu0 := by
    have hp := (H.gaussian hK).hasGaussianLaw_prodMk (s := ⟨χ, Submodule.mem_top⟩) (t := ⟨ψ, Submodule.mem_top⟩)
    refine hp.indepFun_of_covariance_eq_zero ?_
    have := H.cov hK (φ := χ) (ψ := ψ) Submodule.mem_top Submodule.mem_top
    simp only [id_eq] at this ⊢
    rw [this, hχψ]
  have e2 : ∀ G : HField, (ENNReal.ofReal (Real.exp (G ψ - v / 2))).toReal • cis (G φ) =
      Complex.exp (-(v : ℂ) / 2) * (cis (G χ) * Complex.exp ((1 + (a : ℂ) * Complex.I) * (G ψ : ℂ))) := by
    intro G
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp, hχ]
    unfold cis
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have h1 : ∫ G : HField, cis (G χ) * Complex.exp ((1 + (a : ℂ) * Complex.I) * (G ψ : ℂ)) ∂mu0 =
      (∫ G : HField, cis (G χ) ∂mu0) * ∫ G : HField, Complex.exp ((1 + (a : ℂ) * Complex.I) * (G ψ : ℂ)) ∂mu0 :=
    hind.integral_fun_comp_mul_comp (f := fun t : ℝ => cis t)
      (g := fun t : ℝ => Complex.exp ((1 + (a : ℂ) * Complex.I) * (t : ℂ)))
      (measurable_eval χ).aemeasurable (measurable_eval ψ).aemeasurable
      continuous_cis.aestronglyMeasurable
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have h2 : ∫ G : HField, Complex.exp ((1 + (a : ℂ) * Complex.I) * (G ψ : ℂ)) ∂mu0 =
      Complex.exp ((v : ℂ) * (1 + (a : ℂ) * Complex.I) ^ 2 / 2) := by
    have := complexMGF_gaussianReal ⟨(measurable_eval ψ).aemeasurable, hlaw⟩ (1 + (a : ℂ) * Complex.I)
    unfold complexMGF at this
    rw [this, Real.coe_toNNReal v hv0]
    simp
  have h3 := H.char χ Submodule.mem_top
  have h4 := H.char φ Submodule.mem_top
  simp only [id_eq] at h3 h4
  simp only [e1, e2]
  rw [integral_mul_const, integral_const_mul, h1, h2, h3, h4, hχχ, ← hav]
  unfold charGaussian cis
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem ae_shift (ψ : HTest) {p : HField → Prop} (h : ∀ᵐ G ∂mu0, p G) :
    ∀ᵐ G ∂mu0, p (G + regular hWin (Kpsi ψ)) := by
  refine ae_of_ae_map (μ := mu0) (f := fun G => G + regular hWin (Kpsi ψ)) (p := p) (meas_add _).aemeasurable ?_
  rw [cm_shift ψ]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

theorem cm_lint (ψ : HTest) (f : HField → ℝ≥0∞) (hf : AEMeasurable f mu0) :
    ∫⁻ G, f G * ENNReal.ofReal (Real.exp (G ψ)) ∂mu0 =
      ENNReal.ofReal (Real.exp (pair K0 ψ ψ / 2)) * ∫⁻ G, f (G + regular hWin (Kpsi ψ)) ∂mu0 := by
  have hd : Measurable fun G : HField => ENNReal.ofReal (Real.exp (G ψ - pair K0 ψ ψ / 2)) :=
    (Real.measurable_exp.comp ((measurable_eval ψ).sub_const _)).ennreal_ofReal
  have e : ∫⁻ G, f (G + regular hWin (Kpsi ψ)) ∂mu0 =
      ∫⁻ G, ENNReal.ofReal (Real.exp (G ψ - pair K0 ψ ψ / 2)) * f G ∂mu0 := by
    have h1 := lintegral_map_equiv (μ := mu0) f (shiftEq (regular hWin (Kpsi ψ)))
    have h2 : mu0.map (shiftEq (regular hWin (Kpsi ψ))) = mu0.map (fun G => G + regular hWin (Kpsi ψ)) := rfl
    rw [h2, cm_shift ψ, lintegral_withDensity_eq_lintegral_mul₀ hd.aemeasurable hf] at h1
    exact h1.symm
  rw [e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun G => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm]
  congr 3
  ring

/-- Finite measures on fields with the same finite exponential moments are equal. -/
theorem fld_ext_exp (ν1 ν2 : Measure HField) [IsFiniteMeasure ν1] [IsFiniteMeasure ν2]
    (h : ∀ ψ : HTest, ∫⁻ G, ENNReal.ofReal (Real.exp (G ψ)) ∂ν1 = ∫⁻ G, ENNReal.ofReal (Real.exp (G ψ)) ∂ν2)
    (hfin : ∀ ψ : HTest, ∫⁻ G, ENNReal.ofReal (Real.exp (G ψ)) ∂ν1 < ⊤) : ν1 = ν2 := by
  refine fld_law_ext fun φ => ?_
  have hX : mgf (fun G : HField => G φ) ν1 = mgf (fun G : HField => G φ) ν2 := by
    funext t
    have e : ∀ G : HField, t * G φ = G (t • φ) := fun G => by rw [map_smul, smul_eq_mul]
    have hm : Measurable fun G : HField => Real.exp (t * G φ) :=
      Real.measurable_exp.comp ((measurable_eval φ).const_mul t)
    unfold mgf
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hm.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hm.aestronglyMeasurable]
    simp only [e]
    rw [h]
  have h0 : ν1 univ = ν2 univ := by
    have := h 0
    simpa only [map_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one] using this
  have hμμ : ν1 = 0 ↔ ν2 = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero, h0]
  have hset : integrableExpSet (fun G : HField => G φ) ν1 = univ := by
    refine eq_univ_of_forall fun t => ?_
    have e : ∀ G : HField, t * G φ = G (t • φ) := fun G => by rw [map_smul, smul_eq_mul]
    have hm : Measurable fun G : HField => Real.exp (t * G φ) :=
      Real.measurable_exp.comp ((measurable_eval φ).const_mul t)
    refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).1 ?_
    simp only [e]
    exact (hfin _).ne
  have hI : Complex.I ∈ {z : ℂ | z.re ∈ interior (integrableExpSet (fun G : HField => G φ) ν1)} := by
    rw [mem_setOf_eq, hset, interior_univ]
    exact mem_univ _
  have := eqOn_complexMGF_of_mgf' hX hμμ hI
  unfold complexMGF at this
  have e : ∀ G : HField, Complex.exp (Complex.I * (G φ : ℂ)) = cis (G φ) := fun G => by
    unfold cis; rw [mul_comm]
  simpa only [e] using this

/-! ## The Palm formula -/

/-- Compact intervals which exhaust `(0,1)`. -/
def In (n : ℕ) : Set ℝ := Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))

theorem In_bounds (n : ℕ) : 0 < 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) ∧
    1 - 1 / ((n : ℝ) + 3) < 1 := by
  have h3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have h0 : 0 < 1 / ((n : ℝ) + 3) := one_div_pos.2 h3
  have h1 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨h0, by linarith, by linarith⟩

theorem In_mono : Monotone In := by
  intro a b hab
  have h : 1 / ((b : ℝ) + 3) ≤ 1 / ((a : ℝ) + 3) :=
    one_div_le_one_div_of_le (by positivity) (by have := (Nat.cast_le (α := ℝ)).2 hab; linarith)
  exact Icc_subset_Icc h (by linarith)

theorem In_union : ⋃ n, In n = Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset fun n x hx => ?_) fun x hx => ?_
  · obtain ⟨h0, _, h1⟩ := In_bounds n
    exact ⟨lt_of_lt_of_le h0 hx.1, lt_of_le_of_lt hx.2 h1⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (lt_min hx.1 (sub_pos.2 hx.2))
    have h : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h1 := min_le_left x (1 - x)
    have h2 := min_le_right x (1 - x)
    exact mem_iUnion.2 ⟨n, by constructor <;> linarith⟩

/-- The Weyl rule for a shift of the field by a function continuous up to the punctured line. -/
theorem weyl_shift {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Set ℝ) (G : HField)
    (hG : IsCountLimit γ w (Ioi 0) E G (mLim γ w (Ioi 0) E G)) (hE : EdgeWeyl γ {0}ᶜ G) (u : ℂ → ℝ)
    (hu : ContinuousOn u (points hWin ∪ onLine {0}ᶜ)) :
    mLim γ w (Ioi 0) E (G + regular hWin u) =
      (mLim γ w (Ioi 0) E G).withDensity fun x => ENNReal.ofReal (Real.exp (cExp γ w * u x)) := by
  have h1 : (qLen γ (G + regular hWin u)).restrict (Ioi 0) =
      ((qLen γ G).restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
    rw [MoT.S04L5.qLen_eq, MoT.S04L5.qLen_eq, hE.weyl u hu, restrict_withDensity measurableSet_Ioi]
  have h2 := (n14_1 hγ hw hw').2.2 E G _ (fun x : ℝ => u x) _
    (hu.comp Complex.continuous_ofReal.continuousOn
      (fun x (hx : 0 < x) => Or.inr ⟨x, ne_of_gt hx, rfl⟩)) h1 hG
  exact h2.mLim_eq isOpen_Ioi ⟨0, by simp⟩

/-- The Palm formula on one compact interval, with the measurability which the limit needs. -/
theorem palm_In {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Set ℝ)
    (hm : AEMeasurable (mLim γ w (Ioi 0) E) mu0)
    (hgood : ∀ᵐ G ∂mu0, IsCountLimit γ w (Ioi 0) E G (mLim γ w (Ioi 0) E G) ∧ EdgeWeyl γ {0}ᶜ G)
    (n : ℕ) (hfin : ∫⁻ G, mLim γ w (Ioi 0) E G (In n) ∂mu0 < ⊤)
    (H : HField × ℝ → ℝ≥0∞) (hH : Measurable H) :
    AEMeasurable (fun G => ∫⁻ x in In n, H (G, x) ∂mLim γ w (Ioi 0) E G) mu0 ∧
    ∫⁻ G, ∫⁻ x in In n, H (G, x) ∂mLim γ w (Ioi 0) E G ∂mu0 =
      ∫⁻ G, ∫⁻ x in In n, (∫⁻ G', H (G' + Sx (cExp γ w) x, x) ∂mu0) ∂mLim γ w (Ioi 0) E G ∂mu0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = cExp γ w := ⟨_, rfl⟩
  rw [← hc]
  have hIn : MeasurableSet (In n) := measurableSet_Icc
  obtain ⟨mm, hmm, hae⟩ : ∃ mm : HField → Measure ℝ, Measurable mm ∧ mLim γ w (Ioi 0) E =ᵐ[mu0] mm :=
    ⟨hm.mk _, hm.measurable_mk, hm.ae_eq_mk⟩
  have hmI : Measurable fun G => mm G (In n) := (Measure.measurable_coe hIn).comp hmm
  have hfinm : ∫⁻ G, mm G (In n) ∂mu0 < ⊤ := by
    rw [lintegral_congr_ae (g := fun G => mLim γ w (Ioi 0) E G (In n))]
    · exact hfin
    · filter_upwards [hae] with G hG
      rw [hG]
  -- the kernel
  let A : ℕ → Set HField := fun k => {G | mm G (In n) < ⊤ ∧ ⌊(mm G (In n)).toReal⌋₊ = k}
  have hA : ∀ k, MeasurableSet (A k) := fun k =>
    (measurableSet_lt hmI measurable_const).inter
      ((Nat.measurable_floor.comp hmI.ennreal_toReal) (measurableSet_singleton k))
  have hmk : ∀ k, Measurable fun G => if G ∈ A k then (mm G).restrict (In n) else 0 := by
    intro k
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have e : (fun G => (if G ∈ A k then (mm G).restrict (In n) else 0) t) =
        fun G => if G ∈ A k then mm G (t ∩ In n) else 0 := by
      funext G
      split_ifs <;> simp [Measure.restrict_apply ht]
    rw [e]
    exact Measurable.ite (hA k) ((Measure.measurable_coe (ht.inter hIn)).comp hmm) measurable_const
  let κk : ℕ → Kernel HField ℝ := fun k => ⟨fun G => if G ∈ A k then (mm G).restrict (In n) else 0, hmk k⟩
  have hfk : ∀ k, IsFiniteKernel (κk k) := by
    intro k
    refine ⟨⟨ENNReal.ofReal ((k : ℝ) + 1), ENNReal.ofReal_lt_top, fun G => ?_⟩⟩
    show (if G ∈ A k then (mm G).restrict (In n) else 0) univ ≤ _
    split_ifs with h
    · rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal h.1.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← h.2]
      exact (Nat.lt_floor_add_one _).le
    · simp
  obtain ⟨κ, hκd⟩ : ∃ κ : Kernel HField ℝ, κ = Kernel.sum κk := ⟨_, rfl⟩
  have hsf : IsSFiniteKernel κ := by
    rw [hκd]
    have : ∀ k, IsSFiniteKernel (κk k) := fun k => by
      have := hfk k
      infer_instance
    exact Kernel.isSFiniteKernel_sum
  have hκ : ∀ G, mm G (In n) < ⊤ → κ G = (mm G).restrict (In n) := by
    intro G hG
    ext t ht
    rw [hκd, Kernel.sum_apply' _ _ ht, tsum_eq_single ⌊(mm G (In n)).toReal⌋₊]
    · show (if G ∈ A _ then (mm G).restrict (In n) else 0) t = _
      rw [if_pos (show G ∈ A _ from ⟨hG, rfl⟩)]
    · intro k hk
      show (if G ∈ A k then (mm G).restrict (In n) else 0) t = 0
      rw [if_neg (fun h : G ∈ A k => hk h.2.symm)]
      simp
  have hκ0 : ∀ G, κ G ≤ (mm G).restrict (In n) := by
    intro G
    by_cases hG : mm G (In n) < ⊤
    · exact (hκ G hG).le
    · refine Measure.le_intro fun t ht _ => ?_
      rw [hκd, Kernel.sum_apply' _ _ ht]
      have : ∀ k, κk k G t = 0 := fun k => by
        show (if G ∈ A k then (mm G).restrict (In n) else 0) t = 0
        rw [if_neg (fun h : G ∈ A k => hG h.1)]
        simp
      simp [this]
  have hae_lt : ∀ᵐ G ∂mu0, mm G (In n) < ⊤ := ae_lt_top hmI hfinm.ne
  have hκae : ∀ᵐ G ∂mu0, κ G = (mLim γ w (Ioi 0) E G).restrict (In n) := by
    filter_upwards [hae, hae_lt] with G h1 h2
    rw [hκ G h2, h1]
  have hint : ∀ f : HField × ℝ → ℝ≥0∞,
      (fun G => ∫⁻ x in In n, f (G, x) ∂mLim γ w (Ioi 0) E G) =ᵐ[mu0] fun G => ∫⁻ x, f (G, x) ∂κ G := by
    intro f
    filter_upwards [hκae] with G hG
    rw [hG]
  -- the two measures
  obtain ⟨l1, hl1⟩ : ∃ l1 : Measure (HField × ℝ), l1 = mu0 ⊗ₘ κ := ⟨_, rfl⟩
  have hκs : ∀ s : Set ℝ, ∫⁻ G, κ G s ∂mu0 < ⊤ := by
    intro s
    refine lt_of_le_of_lt (lintegral_mono fun G => ?_) hfinm
    calc κ G s ≤ (mm G).restrict (In n) s := hκ0 G s
      _ ≤ (mm G).restrict (In n) univ := measure_mono (subset_univ _)
      _ = mm G (In n) := Measure.restrict_apply_univ _
  have hfin1 : IsFiniteMeasure l1 := by
    refine ⟨?_⟩
    rw [hl1, Measure.compProd_apply MeasurableSet.univ]
    simpa only [preimage_univ] using hκs univ
  obtain ⟨ρ, hρd⟩ : ∃ ρ : Measure ℝ, ρ = l1.snd := ⟨_, rfl⟩
  have hfinρ : IsFiniteMeasure ρ := by rw [hρd]; infer_instance
  have hρ : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂ρ = ∫⁻ G, ∫⁻ x, f x ∂κ G ∂mu0 := by
    intro f hf
    rw [hρd, Measure.snd, lintegral_map hf measurable_snd, hl1, Measure.lintegral_compProd]
    exact hf.comp measurable_snd
  have hτm : Measurable fun x : ℝ => mu0.map (fun G => G + Sx c x) := by
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have e : (fun x : ℝ => mu0.map (fun G => G + Sx c x) t) =
        fun x => mu0 (Prod.mk x ⁻¹' ((fun p : ℝ × HField => p.2 + Sx c p.1) ⁻¹' t)) := by
      funext x
      rw [Measure.map_apply (meas_add _) ht]
      rfl
    rw [e]
    exact measurable_measure_prodMk_left (meas_addS c ht)
  let τ : Kernel ℝ HField := ⟨fun x => mu0.map (fun G => G + Sx c x), hτm⟩
  have hτp : ∀ x, IsProbabilityMeasure (τ x) := fun x => ⟨by
    show mu0.map (fun G => G + Sx c x) univ = 1
    rw [Measure.map_apply (meas_add (Sx c x)) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hτ : IsMarkovKernel τ := ⟨hτp⟩
  have hρI : ρ (In n)ᶜ = 0 := by
    rw [← lintegral_indicator_one hIn.compl, hρ _ (measurable_one.indicator hIn.compl)]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun G => ?_)
    simp only [Pi.zero_apply]
    rw [lintegral_indicator_one hIn.compl]
    refine le_antisymm (le_trans (hκ0 G _) ?_) zero_le
    rw [Measure.restrict_apply hIn.compl, compl_inter_self, measure_empty]
  -- the rectangles
  have hrect : ∀ s : Set ℝ, MeasurableSet s →
      mu0.withDensity (fun G => κ G s) = (ρ.restrict s).bind τ := by
    intro s hs
    have hκm : Measurable fun G => κ G s := Kernel.measurable_coe κ hs
    have h1f : IsFiniteMeasure (mu0.withDensity fun G => κ G s) :=
      isFiniteMeasure_withDensity (hκs s).ne
    have h2f : IsFiniteMeasure ((ρ.restrict s).bind τ) := by
      refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ τ.measurable.aemeasurable]
      simp only [measure_univ, lintegral_one]
      exact measure_lt_top _ _
    have key : ∀ ψ : HTest,
        ∫⁻ G, ENNReal.ofReal (Real.exp (G ψ)) ∂(mu0.withDensity fun G => κ G s) =
          ENNReal.ofReal (Real.exp (pair K0 ψ ψ / 2)) * ∫⁻ x in s, ENNReal.ofReal (Real.exp (c * Kpsi ψ x)) ∂ρ ∧
        ∫⁻ G, ENNReal.ofReal (Real.exp (G ψ)) ∂((ρ.restrict s).bind τ) =
          ENNReal.ofReal (Real.exp (pair K0 ψ ψ / 2)) * ∫⁻ x in s, ENNReal.ofReal (Real.exp (c * Kpsi ψ x)) ∂ρ := by
      intro ψ
      have he : Measurable fun G : HField => ENNReal.ofReal (Real.exp (G ψ)) :=
        (Real.measurable_exp.comp (measurable_eval ψ)).ennreal_ofReal
      have hg : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (c * Kpsi ψ x)) :=
        (Real.measurable_exp.comp (((cont_Kpsi ψ).comp Complex.continuous_ofReal).measurable.const_mul c)).ennreal_ofReal
      constructor
      · rw [lintegral_withDensity_eq_lintegral_mul₀ hκm.aemeasurable he.aemeasurable]
        simp only [Pi.mul_apply]
        rw [cm_lint ψ _ hκm.aemeasurable]
        congr 1
        have P : ∀ᵐ G ∂mu0, mLim γ w (Ioi 0) E G = mm G ∧ mm G (In n) < ⊤ ∧
            (IsCountLimit γ w (Ioi 0) E G (mLim γ w (Ioi 0) E G) ∧ EdgeWeyl γ {0}ᶜ G) := by
          filter_upwards [hae, hae_lt, hgood] with G a b d using ⟨a, b, d⟩
        have e : ∀ᵐ G ∂mu0, κ (G + regular hWin (Kpsi ψ)) s =
            ∫⁻ x in s, ENNReal.ofReal (Real.exp (c * Kpsi ψ x)) ∂κ G := by
          filter_upwards [P, ae_shift ψ P] with G h1 h2
          have hW := weyl_shift hγ hw hw' E G h1.2.2.1 h1.2.2.2 (Kpsi ψ) (cont_Kpsi ψ).continuousOn
          rw [← hc] at hW
          have e3 : κ (G + regular hWin (Kpsi ψ)) =
              (κ G).withDensity fun x => ENNReal.ofReal (Real.exp (c * Kpsi ψ x)) := by
            rw [hκ _ h2.2.1, hκ _ h1.2.1, ← h2.1, ← h1.1, hW, restrict_withDensity hIn]
          rw [e3, withDensity_apply _ hs]
        rw [lintegral_congr_ae e, ← lintegral_indicator hs, hρ _ (hg.indicator hs)]
        refine lintegral_congr fun G => ?_
        rw [lintegral_indicator hs]
      · rw [Measure.lintegral_bind τ.measurable.aemeasurable he.aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        show ∫⁻ G, ENNReal.ofReal (Real.exp (G ψ)) ∂(mu0.map (fun G => G + Sx c x)) = _
        rw [lintegral_map he (meas_add _)]
        have e4 : ∀ G : HField, ENNReal.ofReal (Real.exp ((G + Sx c x) ψ)) =
            ENNReal.ofReal (Real.exp (c * Kpsi ψ x)) * ENNReal.ofReal (Real.exp (G ψ)) := by
          intro G
          have : (G + Sx c x) ψ = c * Kpsi ψ x + G ψ := by
            show G ψ + Sx c x ψ = _
            rw [Sx_apply, add_comm]
          rw [this, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        have e5 : ∫⁻ G : HField, ENNReal.ofReal (Real.exp (G ψ)) ∂mu0 =
            ENNReal.ofReal (Real.exp (pair K0 ψ ψ / 2)) := by
          have := cm_lint ψ (fun _ => 1) aemeasurable_const
          simpa only [one_mul, lintegral_one, measure_univ, mul_one] using this
        simp only [e4]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e5, mul_comm]
    refine fld_ext_exp _ _ (fun ψ => (key ψ).1.trans (key ψ).2.symm) fun ψ => ?_
    rw [(key ψ).1]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hcont : Continuous fun x : ℝ => Real.exp (c * Kpsi ψ x) :=
      Real.continuous_exp.comp (continuous_const.mul ((cont_Kpsi ψ).comp Complex.continuous_ofReal))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := 1 / ((n : ℝ) + 3)) (b := 1 - 1 / ((n : ℝ) + 3))).bddAbove_image
      hcont.continuousOn
    have hb : ∀ᵐ x : ℝ ∂ρ.restrict s, ENNReal.ofReal (Real.exp (c * Kpsi ψ (x : ℂ))) ≤ ENNReal.ofReal M := by
      refine ae_restrict_of_ae ?_
      filter_upwards [show ∀ᵐ x ∂ρ, x ∈ In n from mem_ae_iff.2 hρI] with x hx
      exact ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ hx))
    refine lt_of_le_of_lt (lintegral_mono_ae hb) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hswap : l1.map Prod.swap = ρ ⊗ₘ τ := by
    have : IsFiniteMeasure (l1.map Prod.swap) := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_prod fun {s t} hs ht => ?_
    have e1 : (l1.map Prod.swap) (s ×ˢ t) = ∫⁻ G in t, κ G s ∂mu0 := by
      rw [Measure.map_apply measurable_swap (hs.prod ht), preimage_swap_prod, hl1,
        Measure.compProd_apply_prod ht hs]
    have e2 : (ρ ⊗ₘ τ) (s ×ˢ t) = ((ρ.restrict s).bind τ) t := by
      rw [Measure.compProd_apply_prod hs ht, Measure.bind_apply ht τ.measurable.aemeasurable]
    rw [e1, e2, ← hrect s hs, withDensity_apply _ ht]
  -- conclusion
  obtain ⟨K, hKd⟩ : ∃ K : ℝ → ℝ≥0∞, K = fun x => ∫⁻ G', H (G' + Sx c x, x) ∂mu0 := ⟨_, rfl⟩
  have hKm : Measurable K := by
    rw [hKd]
    have : Measurable fun p : HField × ℝ => H (p.1 + Sx c p.2, p.2) :=
      hH.comp (((meas_addS c).comp measurable_swap).prodMk measurable_snd)
    exact this.lintegral_prod_left'
  have hK' : Measurable fun p : HField × ℝ => K p.2 := hKm.comp measurable_snd
  refine ⟨?_, ?_⟩
  · exact (hH.lintegral_kernel_prod_right' (κ := κ)).aemeasurable.congr (hint H).symm
  have e1 : ∫⁻ p, H p ∂l1 = ∫⁻ G, ∫⁻ x, H (G, x) ∂κ G ∂mu0 := by
    rw [hl1, Measure.lintegral_compProd hH]
  have e2 : ∫⁻ p, H p ∂l1 = ∫⁻ x, K x ∂ρ := by
    have h1 : ∫⁻ p, H p ∂l1 = ∫⁻ q, H q.swap ∂(l1.map Prod.swap) := by
      rw [lintegral_map (f := fun q : ℝ × HField => H q.swap) (hH.comp measurable_swap) measurable_swap]
      simp only [Prod.swap_swap]
    have h2 : ∫⁻ q, H q.swap ∂(ρ ⊗ₘ τ) = ∫⁻ x, ∫⁻ G, H (G, x) ∂τ x ∂ρ := by
      rw [Measure.lintegral_compProd]
      · rfl
      · exact hH.comp measurable_swap
    rw [h1, hswap, h2, hKd]
    refine lintegral_congr fun x => ?_
    show ∫⁻ G, H (G, x) ∂(mu0.map (fun G => G + Sx c x)) = _
    have hHx : Measurable fun G : HField => H (G, x) := hH.comp measurable_prodMk_right
    exact lintegral_map hHx (meas_add (Sx c x))
  rw [lintegral_congr_ae (hint H), ← e1, e2, hρ K hKm]
  have e6 := hint fun p => K p.2
  simp only at e6
  refine (lintegral_congr_ae e6).symm.trans ?_
  rw [hKd]

/-- **The Palm formula** on `(0,1)`. -/
theorem palm {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Set ℝ)
    (hm : AEMeasurable (mLim γ w (Ioi 0) E) mu0)
    (hgood : ∀ᵐ G ∂mu0, IsCountLimit γ w (Ioi 0) E G (mLim γ w (Ioi 0) E G) ∧ EdgeWeyl γ {0}ᶜ G)
    (hfin : ∀ n, ∫⁻ G, mLim γ w (Ioi 0) E G (In n) ∂mu0 < ⊤)
    (H : HField × ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ G, ∫⁻ x in Ioo 0 1, H (G, x) ∂mLim γ w (Ioi 0) E G ∂mu0 =
      ∫⁻ G, ∫⁻ x in Ioo 0 1, (∫⁻ G', H (G' + Sx (cExp γ w) x, x) ∂mu0) ∂mLim γ w (Ioi 0) E G ∂mu0 := by
  have hK : Measurable fun x => ∫⁻ G', H (G' + Sx (cExp γ w) x, x) ∂mu0 := by
    have : Measurable fun p : HField × ℝ => H (p.1 + Sx (cExp γ w) p.2, p.2) :=
      hH.comp (((meas_addS (cExp γ w)).comp measurable_swap).prodMk measurable_snd)
    exact this.lintegral_prod_left'
  have mono : ∀ f : HField × ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ G, ∫⁻ x in Ioo 0 1, f (G, x) ∂mLim γ w (Ioi 0) E G ∂mu0 =
        ⨆ n, ∫⁻ G, ∫⁻ x in In n, f (G, x) ∂mLim γ w (Ioi 0) E G ∂mu0 := by
    intro f hf
    have e : ∀ G : HField, ∫⁻ x in Ioo 0 1, f (G, x) ∂mLim γ w (Ioi 0) E G =
        ⨆ n, ∫⁻ x in In n, f (G, x) ∂mLim γ w (Ioi 0) E G := fun G => by
      rw [← In_union, setLIntegral_iUnion_of_directed _ In_mono.directed_le]
    simp only [e]
    refine lintegral_iSup' (fun n => (palm_In hγ hw hw' E hm hgood n (hfin n) f hf).1)
      (Eventually.of_forall fun G a b hab => ?_)
    exact lintegral_mono_set (In_mono hab)
  rw [mono H hH, mono (fun p => ∫⁻ G', H (G' + Sx (cExp γ w) p.2, p.2) ∂mu0) (hK.comp measurable_snd)]
  exact iSup_congr fun n => (palm_In hγ hw hw' E hm hgood n (hfin n) H hH).2

end MoT.N14
