import MoT.Pf.S24_N7

/-! # 24.N8, the radial identity: the rooted paths at the scale `s` have the mass `e^{-b(b-a)s}` times those at the scale `0` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N8

open MoT.Pf.S24_N7

/-- The radial path of the rooted field, seen from the scale `e^s`. -/
def radR (γ a s : ℝ) (p : ℝ × C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => p.1 + √2 * p.2 (x + s) - a * |x + s| + γ * max (x + s) 0, by fun_prop⟩

/-- The value at the root, with its weight, and the two-sided motion. -/
def radBase (γ a : ℝ) : Measure (ℝ × C(ℝ, ℝ)) :=
  (volume.withDensity fun u => ENNReal.ofReal (Real.exp ((γ / 2 - a) * u))).prod muW

instance (γ a : ℝ) : SFinite (radBase γ a) := by unfold radBase; infer_instance

theorem meas_radR (γ a s : ℝ) : Measurable (radR γ a s) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  exact ((measurable_fst.add (((continuous_eval_const (x + s)).measurable.comp measurable_snd).const_mul _)).sub_const
    _).add_const _

theorem radR_shift (γ a s : ℝ) (p : ℝ × C(ℝ, ℝ)) : radR γ a s p = shiftC s (radR γ a 0 p) := by
  ext x
  change _ = p.1 + √2 * p.2 (x + s + 0) - a * |x + s + 0| + γ * max (x + s + 0) 0
  rw [add_zero]
  rfl

/-- The paths at the scale `0` from the lifted measure, for a function of the path on `[-T, T]`. -/
theorem rad_zero (γ a T : ℝ) (ha : 0 < a) (hT : 0 ≤ T) {K : C(ℝ, ℝ) → ℝ≥0∞} (hK : Measurable K)
    (hloc : ∀ X Y : C(ℝ, ℝ), EqOn X Y (Icc (-T) T) → K X = K Y) :
    ∫⁻ Z, K Z * ENNReal.ofReal (Real.exp (γ / 2 * Z T)) ∂liftLaw a =
      ENNReal.ofReal (a⁻¹ * Real.exp (γ / 2 * (γ / 2 - a) * T)) * ∫⁻ p, K (radR γ a 0 p) ∂radBase γ a := by
  set b : ℝ := γ / 2 with hb
  set θ : ℝ := b * √2 with hθ
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hθ2 : θ ^ 2 = 2 * b ^ 2 := by rw [hθ, mul_pow, sq (√2), hr]; ring
  have me : Measurable fun Z : C(ℝ, ℝ) => K Z * ENNReal.ofReal (Real.exp (b * Z T)) :=
    hK.mul ((continuous_eval_const T).measurable.const_mul b).exp.ennreal_ofReal
  have mK0 : Measurable fun p : ℝ × C(ℝ, ℝ) => K (radR γ a 0 p) := hK.comp (meas_radR γ a 0)
  have inner : ∀ u : ℝ, ∫⁻ w, K (chi (tri a) (u, w)) * ENNReal.ofReal (Real.exp (b * chi (tri a) (u, w) T)) ∂muW =
      ENNReal.ofReal (Real.exp (b * u + b * (b - a) * T)) * ∫⁻ w, K (radR γ a 0 (u, w)) ∂muW := by
    intro u
    have mchi : Measurable fun w : C(ℝ, ℝ) => K (chi (tri a) (u, w)) :=
      hK.comp ((meas_chi _).comp measurable_prodMk_left)
    have md : Measurable fun w : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (θ * w T - θ ^ 2 * T / 2)) :=
      (((continuous_eval_const T).measurable.const_mul θ).sub_const _).exp.ennreal_ofReal
    have split : ∀ w : C(ℝ, ℝ), K (chi (tri a) (u, w)) * ENNReal.ofReal (Real.exp (b * chi (tri a) (u, w) T)) =
        ENNReal.ofReal (Real.exp (b * u + b * (b - a) * T)) *
          (ENNReal.ofReal (Real.exp (θ * w T - θ ^ 2 * T / 2)) * K (chi (tri a) (u, w))) := by
      intro w
      have hv : chi (tri a) (u, w) T = u + √2 * w T + -(a * |T|) := rfl
      have he : b * chi (tri a) (u, w) T = (b * u + b * (b - a) * T) + (θ * w T - θ ^ 2 * T / 2) := by
        rw [hv, abs_of_nonneg hT, hθ2, hθ]
        ring
      rw [he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      ring
    rw [lintegral_congr split, lintegral_const_mul _ (md.fun_mul mchi)]
    congr 1
    have key : ∫⁻ w, ENNReal.ofReal (Real.exp (θ * w T - θ ^ 2 * T / 2)) * K (chi (tri a) (u, w)) ∂muW =
        ∫⁻ w, K (chi (tri a) (u, driftPos θ T w)) ∂muW := by
      rw [← lintegral_map mchi (meas_driftPos θ T), ← muW_driftPos θ T hT, lintegral_withDensity_eq_lintegral_mul _ md mchi]
      rfl
    rw [key]
    refine lintegral_congr fun w => hloc _ _ fun x hx => ?_
    change u + √2 * (w x + θ * min (max x 0) T) + -(a * |x|) = u + √2 * w (x + 0) - a * |x + 0| + γ * max (x + 0) 0
    rw [add_zero, min_eq_left (max_le hx.2 hT)]
    have : √2 * θ = γ := by rw [hθ, hb]; linear_combination (γ / 2) * hr
    linear_combination (max x 0) * this
  have mchi2 : Measurable fun p : ℝ × C(ℝ, ℝ) =>
      K (chi (tri a) p) * ENNReal.ofReal (Real.exp (b * chi (tri a) p T)) := me.comp (meas_chi _)
  have md : Measurable fun u : ℝ => ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) :=
    ((measurable_id.const_mul a).neg.exp.const_mul _).ennreal_ofReal
  have md2 : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp ((b - a) * u)) :=
    (measurable_id.const_mul _).exp.ennreal_ofReal
  have mI : Measurable fun u : ℝ => ∫⁻ w, K (radR γ a 0 (u, w)) ∂muW := mK0.lintegral_prod_right'
  rw [liftLaw_eq, lintegral_map me (meas_chi _), lintegral_prod _ mchi2.aemeasurable]
  unfold expLift radBase
  rw [lintegral_withDensity_eq_lintegral_mul _ md mchi2.lintegral_prod_right', lintegral_prod _ mK0.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ md2 mI, ← lintegral_const_mul _ (md2.mul mI)]
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply]
  rw [inner u, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_assoc a⁻¹, ← Real.exp_add, mul_assoc a⁻¹, ← Real.exp_add]
  congr 2
  ring

/-- The identity for functions of the path on a finite interval. -/
theorem rad_local (γ a s R : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hR : 0 ≤ R) {K : C(ℝ, ℝ) → ℝ≥0∞} (hK : Measurable K)
    (hloc : ∀ X Y : C(ℝ, ℝ), EqOn X Y (Icc (-R) R) → K X = K Y) :
    ∫⁻ p, K (radR γ a s p) ∂radBase γ a =
      ENNReal.ofReal (Real.exp (-(γ / 2 * (γ / 2 - a) * s))) * ∫⁻ p, K (radR γ a 0 p) ∂radBase γ a := by
  set c : ℝ := γ / 2 * (γ / 2 - a) with hc
  have hT : 0 ≤ R + s := add_nonneg hR hs
  have hsub : Icc (-R) R ⊆ Icc (-(R + s)) (R + s) := Icc_subset_Icc (by linarith) (by linarith)
  -- the shifted function, at the time `R + s`
  have h1 := rad_zero γ a (R + s) ha hT (K := fun X => K (shiftC s X)) (hK.comp (meas_shiftC s)) fun X Y h =>
    hloc _ _ fun x hx => h ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the function itself, at the time `R`
  have h2 := rad_zero γ a R ha hR hK hloc
  have me : Measurable fun Z : C(ℝ, ℝ) => K Z * ENNReal.ofReal (Real.exp (γ / 2 * Z R)) :=
    hK.mul ((continuous_eval_const R).measurable.const_mul _).exp.ennreal_ofReal
  have h3 : ∫⁻ Z, K (shiftC s Z) * ENNReal.ofReal (Real.exp (γ / 2 * Z (R + s))) ∂liftLaw a =
      ∫⁻ Z, K Z * ENNReal.ofReal (Real.exp (γ / 2 * Z R)) ∂liftLaw a := by
    conv_rhs => rw [← shift_pos a s hs]
    rw [lintegral_map me (meas_shiftC s)]
    rfl
  rw [h3, h2, ← hc] at h1
  have e : ∫⁻ p, K (radR γ a s p) ∂radBase γ a = ∫⁻ p, K (shiftC s (radR γ a 0 p)) ∂radBase γ a :=
    lintegral_congr fun p => by rw [radR_shift]
  rw [e]
  have hk : ENNReal.ofReal (a⁻¹ * Real.exp (c * (R + s))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 ha) (Real.exp_pos _))).ne'
  refine (ENNReal.mul_right_inj hk ENNReal.ofReal_ne_top).1 ?_
  rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_assoc a⁻¹, ← Real.exp_add]
  congr 2
  ring

/-- **The radial identity.** -/
theorem rad_identity (γ a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) {K : C(ℝ, ℝ) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p, K (radR γ a s p) ∂radBase γ a =
      ENNReal.ofReal (Real.exp (-(γ / 2 * (γ / 2 - a) * s))) * ∫⁻ p, K (radR γ a 0 p) ∂radBase γ a := by
  set κ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ / 2 * (γ / 2 - a) * s))) with hκ
  set μ : ℝ → Measure C(ℝ, ℝ) := fun t => (radBase γ a).map (radR γ a t) with hμ
  have app : ∀ (t : ℝ) (F : C(ℝ, ℝ) → ℝ≥0∞), Measurable F → ∫⁻ X, F X ∂μ t = ∫⁻ p, F (radR γ a t p) ∂radBase γ a :=
    fun t F hF => lintegral_map hF (meas_radR γ a t)
  suffices H : μ s = κ • μ 0 by
    rw [← app s K hK, ← app 0 K hK, H, lintegral_smul_measure, smul_eq_mul]
  have hco : Measurable fun f : C(ℝ, ℝ) => ⇑f := measurable_pi_iff.mpr fun x => (continuous_eval_const x).measurable
  refine ext_coe ?_
  rw [Measure.map_smul]
  case hf => exact hco.aemeasurable
  -- agreement on cylinders
  have cyl : ∀ S ∈ measurableCylinders fun _ : ℝ => ℝ,
      (μ s).map (fun f : C(ℝ, ℝ) => ⇑f) S = (κ • (μ 0).map (fun f : C(ℝ, ℝ) => ⇑f)) S := by
    intro S hS
    obtain ⟨I, S0, hS0, rfl⟩ := (mem_measurableCylinders _).1 hS
    have hm : MeasurableSet (cylinder (α := fun _ : ℝ => ℝ) I S0) := hS0.cylinder I
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ i ∈ I, i ∈ Icc (-R) R := by
      refine ⟨∑ i ∈ I, |i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i hi => abs_le.1 ?_⟩
      exact Finset.single_le_sum (f := fun j => |j|) (fun _ _ => abs_nonneg _) hi
    set A : Set C(ℝ, ℝ) := (fun f : C(ℝ, ℝ) => ⇑f) ⁻¹' cylinder I S0 with hA
    have mA : MeasurableSet A := hco hm
    have loc : ∀ X Y : C(ℝ, ℝ), EqOn X Y (Icc (-R) R) →
        A.indicator (1 : C(ℝ, ℝ) → ℝ≥0∞) X = A.indicator 1 Y := by
      intro X Y h
      have : X ∈ A ↔ Y ∈ A := by
        have e : I.restrict (⇑X) = I.restrict (⇑Y) := funext fun i => h (hR i.1 i.2)
        show I.restrict (⇑X) ∈ S0 ↔ I.restrict (⇑Y) ∈ S0
        rw [e]
      by_cases hX : X ∈ A
      · rw [indicator_of_mem hX, indicator_of_mem (this.1 hX)]
        rfl
      · rw [indicator_of_notMem hX, indicator_of_notMem (mt this.2 hX)]
    have mI : Measurable (A.indicator (1 : C(ℝ, ℝ) → ℝ≥0∞)) := measurable_one.indicator mA
    have := rad_local γ a s R ha hs hR0 mI loc
    rw [← app s _ mI, ← app 0 _ mI, lintegral_indicator_one mA, lintegral_indicator_one mA, ← hκ] at this
    rw [Measure.smul_apply, Measure.map_apply hco hm, Measure.map_apply hco hm, smul_eq_mul]
    exact this
  -- the spanning sets
  set B : ℕ → Set (ℝ → ℝ) := fun n => {f | |f 0| ≤ n} with hB
  have Bcyl : ∀ n, B n ∈ measurableCylinders fun _ : ℝ => ℝ := by
    intro n
    refine (mem_measurableCylinders _).2 ⟨{0}, {g | |g ⟨0, Finset.mem_singleton_self 0⟩| ≤ n}, ?_, rfl⟩
    exact measurableSet_le (measurable_pi_apply _).abs measurable_const
  have mB : ∀ n, MeasurableSet (B n) := fun n => measurableSet_le (measurable_pi_apply _).abs measurable_const
  have fin0 : ∀ n, (μ 0).map (fun f : C(ℝ, ℝ) => ⇑f) (B n) < ⊤ := by
    intro n
    have mA : MeasurableSet ((fun f : C(ℝ, ℝ) => ⇑f) ⁻¹' B n) := hco (mB n)
    rw [Measure.map_apply hco (mB n), hμ]
    simp only
    rw [Measure.map_apply (meas_radR γ a 0) mA]
    have hsub : radR γ a 0 ⁻¹' ((fun f : C(ℝ, ℝ) => ⇑f) ⁻¹' B n) ≤ᵐ[radBase γ a]
        (Icc (-(n : ℝ)) n ×ˢ (univ : Set C(ℝ, ℝ)) : Set (ℝ × C(ℝ, ℝ))) := by
      have h0 : ∀ᵐ p ∂radBase γ a, p.2 0 = 0 := by
        unfold radBase
        exact Measure.quasiMeasurePreserving_snd.ae muW_zero
      filter_upwards [h0] with p hp hmem
      have e : radR γ a 0 p 0 = p.1 := by
        change p.1 + √2 * p.2 (0 + 0) - a * |0 + 0| + γ * max (0 + 0) 0 = p.1
        simp [hp]
      have : |radR γ a 0 p 0| ≤ n := hmem
      rw [e] at this
      exact ⟨abs_le.1 this, mem_univ _⟩
    refine (measure_mono_ae hsub).trans_lt ?_
    unfold radBase
    rw [Measure.prod_prod, measure_univ, mul_one, withDensity_apply _ measurableSet_Icc]
    have hcont : Continuous fun u : ℝ => Real.exp ((γ / 2 - a) * u) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).lintegral_lt_top
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders fun _ : ℝ => ℝ) B
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ Bcyl ?_ cyl
  · refine eq_univ_of_forall fun f => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |f 0|
    exact ⟨n, hn⟩
  · intro n
    rw [cyl _ (Bcyl n), Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin0 n).ne

end MoT.Pf.S24_N8
