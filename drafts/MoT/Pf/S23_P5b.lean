import MoT.Pf.S23_P4
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N9_5PullMeas

/-!
# Separated tests: the tests on disjoint disks are nearly independent
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open LQGMetric QuantumZipper IGBlueprint IGBlueprint.Lib.N21_3 MoT.Sfc
open MoT.Pf.S23_P4 MoT.Pf.S23_P5a InnerProductSpace
open QuantumZipper.K3 QuantumZipper.CameronMartin MarkovZB
open scoped ENNReal

namespace MoT.Pf.S23_P5b

/-! ## Hölder with the density of a Cameron-Martin shift -/

lemma shift_le (W : Window) (adm : ZBAdmissible W) (hne : (points W).Nonempty)
    (g : ℂ → ℝ) (hg : g ∈ QuantumZipper.zeroSpace (points W)) (ζ : ℝ) (ζ0 : 0 < ζ) (ζ1 : ζ < 1)
    (E : Set (Fld W)) (Em : MeasurableSet E) :
    (gffLaw W (fun _ => 0)).map (· + regular W g) E ≤
      ENNReal.ofReal (Real.exp (ζ / (2 * (1 - ζ)) * dirichletEnergyOn (points W) g)) *
        gffLaw W (fun _ => 0) E ^ ζ := by
  set gff := gffLaw W (fun _ => (0 : ℝ)) with hgff
  have gP : IsProbabilityMeasure gff :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw adm locallyIntegrableOn_zero
  set X : Test W → Fld W → ℝ := fun φ d => d φ with hXdef
  have hh := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero adm
  have hX : IsZBGFFProcess W X gff := hh.process
  set f : MarkovZB.zsSub (W : Set ℂ) := ⟨g, hg⟩ with hf
  have hloc : LocallyIntegrableOn g (points W) :=
    hg.1.continuous.locallyIntegrable.locallyIntegrableOn _
  set tl := tiltMeasure X gff (MQ.cmSigma f) with htl
  have tac : tl ≪ gff := withDensity_absolutelyContinuous _ _
  have hadd := IGBlueprint.Lib.N25_2.measurable_add_fld (regular W g)
  have law : (gff.map (· + regular W g)).map IGBlueprint.Lib.N25_2.ev =
      tl.map IGBlueprint.Lib.N25_2.ev := by
    have h1 := MQ.map_tiltMeasure_cmSigma adm hne hX f
    change tl.map IGBlueprint.Lib.N25_2.ev = gff.map (fun d j => X j d + ∫ x, g x * j x) at h1
    rw [h1, Measure.map_map IGBlueprint.Lib.N25_2.measurable_ev hadd]
    congr 1
    funext d j
    show (d + regular W g) j = d j + ∫ x, g x * j x
    rw [show (d + regular W g) j = d j + regular W g j from rfl,
      IGBlueprint.Lib.N25_2.regular_apply hloc]
  have same' : ∀ E : Set (Fld W), MeasurableSet E → (gff.map (· + regular W g)) E = tl E := by
    intro E Em
    obtain ⟨B, hB, e⟩ := Em
    rw [← e]
    have a := Measure.map_apply (μ := gff.map (· + regular W g))
      (IGBlueprint.Lib.N25_2.measurable_ev (W := W)) hB
    have b := Measure.map_apply (μ := tl) (IGBlueprint.Lib.N25_2.measurable_ev (W := W)) hB
    rw [law] at a
    exact a.symm.trans b
  have : IsProbabilityMeasure (gff.map (· + regular W g)) :=
    (Measure.isProbabilityMeasure_map_iff hadd.aemeasurable).2 inferInstance
  have : IsFiniteMeasure tl := ⟨by rw [← same' _ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  rw [same' E Em]
  set q : ℝ := (1 - ζ)⁻¹ with hq
  have z1 : 0 < 1 - ζ := by linarith
  have q0 : 0 < q := inv_pos.2 z1
  have pq : (ζ⁻¹).HolderConjugate q := by
    refine Real.holderConjugate_iff.2 ⟨(one_lt_inv₀ ζ0).2 ζ1, ?_⟩
    rw [hq, inv_inv, inv_inv]; ring
  have N := MQ.covNorm_cmSigma adm hX f
  have mom := MQ.lintegral_rnDeriv_tilt_rpow (P := gff) hX.gaussian hX.measurable hX.centered
    (MQ.cmSigma f) q
  rw [N] at mom
  change ∫⁻ d, (tl.rnDeriv gff d) ^ q ∂gff = ENNReal.ofReal (Real.exp
    (q * (q - 1) * dirichletEnergyOn (points W) g / 2)) at mom
  have e1 : tl E = ∫⁻ d, (E.indicator 1 d) * tl.rnDeriv gff d ∂gff := by
    rw [← Measure.setLIntegral_rnDeriv tac, ← lintegral_indicator Em]
    refine lintegral_congr fun d => ?_
    by_cases h : d ∈ E <;> simp [h]
  have hol := ENNReal.lintegral_mul_le_Lp_mul_Lq gff pq (f := E.indicator 1)
    (g := tl.rnDeriv gff) (measurable_one.indicator Em).aemeasurable
    (Measure.measurable_rnDeriv _ _).aemeasurable
  have ind : ∫⁻ d, (E.indicator (1 : Fld W → ℝ≥0∞) d) ^ ζ⁻¹ ∂gff = gff E := by
    rw [← lintegral_indicator_one Em]
    refine lintegral_congr fun d => ?_
    by_cases h : d ∈ E <;> simp [h, inv_pos.2 ζ0]
  rw [ind, mom] at hol
  rw [e1]
  refine hol.trans (le_of_eq ?_)
  rw [mul_comm, one_div, inv_inv, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 3
  rw [hq]
  field_simp
  ring
  exact (one_div _).trans (inv_inv _)

/-! ## The gradient of a harmonic function is bounded by its energy -/

set_option maxHeartbeats 1000000 in
lemma dir_bound : ∃ L : ℝ, 0 < L ∧ ∀ u : ℂ → ℝ, HarmonicOnNhd u (ball 0 6) →
    ∀ w : ℂ, ‖w‖ ≤ 22 / 5 → ‖fderiv ℝ u w‖ ≤ L * √(diskEnergy u) := by
  set I2 : ℝ := ∫ y, eta y ^ 2 with hI2
  have I20 : 0 ≤ I2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2 * √(2 * Real.pi * (I2 + 1)), by positivity, fun u hu w hw => ?_⟩
  have E0 : 0 ≤ diskEnergy u :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
  have contd : ContinuousOn (fderiv ℝ u) (closedBall 0 5) := fun x hx => by
    have h6 : x ∈ ball (0 : ℂ) 6 := closedBall_subset_ball (by norm_num) hx
    exact ((HarmonicAt.analyticAt (hu x h6)).fderiv.continuousAt).continuousWithinAt
  have int5 : IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) (ball (0 : ℂ) 5) :=
    ((contd.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have one : ∀ v : ℂ, (v = 1 ∨ v = Complex.I) →
      |fderiv ℝ u w v| ≤ √(2 * Real.pi * (I2 + 1)) * √(diskEnergy u) := by
    intro v hv
    have nv : ‖v‖ = 1 := by rcases hv with rfl | rfl <;> simp
    have sub : closedBall w (1 / 2) ⊆ closedBall 0 (49 / 10) := by
      refine closedBall_subset_closedBall' ?_
      rw [dist_zero_right]; linarith
    have h5 : closedBall (0 : ℂ) (49 / 10) ⊆ ball 0 5 := closedBall_subset_ball (by norm_num)
    set D : ℂ → ℝ := dir u v with hD
    have hDh : HarmonicOnNhd D (closedBall w (1 / 2)) := fun x hx =>
      harmonicOnNhd_dir hu hv x ((ball_subset_ball (by norm_num)) (h5 (sub hx)))
    have Dc : ContinuousOn D (closedBall w (1 / 2)) := fun x hx =>
      (hDh x hx).1.continuousAt.continuousWithinAt
    set f : ℂ → ℝ := (closedBall (0 : ℂ) (1 / 2)).indicator fun y => D (w + y) with hf
    have shift : ∀ y ∈ closedBall (0 : ℂ) (1 / 2), w + y ∈ closedBall w (1 / 2) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.1 hy
    have cf : ContinuousOn (fun y => D (w + y)) (closedBall (0 : ℂ) (1 / 2)) :=
      Dc.comp (continuousOn_const.add continuousOn_id) shift
    have i1 : Integrable (fun y => f y ^ 2) := by
      have : (fun y => f y ^ 2) =
          (closedBall (0 : ℂ) (1 / 2)).indicator fun y => D (w + y) ^ 2 := by
        funext y
        rw [hf]
        by_cases h : y ∈ closedBall (0 : ℂ) (1 / 2)
        · rw [indicator_of_mem h, indicator_of_mem h]
        · rw [indicator_of_notMem h, indicator_of_notMem h, zero_pow two_ne_zero]
      rw [this, integrable_indicator_iff measurableSet_closedBall]
      exact (cf.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    have etac : Continuous eta := contDiff_eta.continuous
    have i2 : Integrable (fun y => eta y ^ 2) := by
      refine (etac.pow 2).integrable_of_hasCompactSupport ?_
      exact hasCompactSupport_eta.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    have i3 : Integrable (fun y => f y * eta y) := by
      have : (fun y => f y * eta y) =
          (closedBall (0 : ℂ) (1 / 2)).indicator fun y => D (w + y) * eta y := by
        funext y
        rw [hf]
        by_cases h : y ∈ closedBall (0 : ℂ) (1 / 2)
        · rw [indicator_of_mem h, indicator_of_mem h]
        · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
      rw [this, integrable_indicator_iff measurableSet_closedBall]
      exact (cf.mul etac.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
    have J : ∫ y, f y * eta y = D w := by
      rw [← mean_eta hDh]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases h : y ∈ closedBall (0 : ℂ) (1 / 2)
      · simp only [hf, indicator_of_mem h]
      · have : eta y = 0 := eta_eq_zero (by
          rw [mem_closedBall_zero_iff, not_le] at h
          exact h.le)
        simp only [this, mul_zero]
    set I1 : ℝ := ∫ y, f y ^ 2 with hI1
    have I10 : 0 ≤ I1 := integral_nonneg fun _ => sq_nonneg _
    have I1le : I1 ≤ 2 * Real.pi * diskEnergy u := by
      have e : 2 * Real.pi * diskEnergy u = ∫ x in ball (0 : ℂ) 5, ‖fderiv ℝ u x‖ ^ 2 := by
        unfold diskEnergy
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [e, ← integral_indicator measurableSet_ball,
        ← integral_add_left_eq_self _ w]
      refine integral_mono i1 (((integrable_indicator_iff measurableSet_ball).2 int5).comp_add_left w)
        fun y => ?_
      by_cases h : y ∈ closedBall (0 : ℂ) (1 / 2)
      · have h' : w + y ∈ ball (0 : ℂ) 5 := h5 (sub (shift y h))
        simp only [hf, indicator_of_mem h, indicator_of_mem h']
        have : |D (w + y)| ≤ ‖fderiv ℝ u (w + y)‖ := by
          have := (fderiv ℝ u (w + y)).le_opNorm v
          rwa [nv, mul_one, Real.norm_eq_abs] at this
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      · simp only [hf, indicator_of_notMem h]
        rw [zero_pow two_ne_zero]
        exact indicator_nonneg (fun _ _ => sq_nonneg _) _
    have CS : (D w) ^ 2 ≤ (I2 + 1) * I1 := by
      set t : ℝ := D w / (I2 + 1) with ht
      have h0 : 0 ≤ ∫ y, (f y - t * eta y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have h1 : ∫ y, (f y - t * eta y) ^ 2 = I1 - 2 * t * D w + t ^ 2 * I2 := by
        have e : (fun y => (f y - t * eta y) ^ 2) =
            fun y => f y ^ 2 - 2 * t * (f y * eta y) + t ^ 2 * eta y ^ 2 := by
          funext y; ring
        rw [e, integral_add (by exact i1.sub (i3.const_mul _)) (i2.const_mul _),
          integral_sub i1 (i3.const_mul _), integral_const_mul, integral_const_mul, J, ← hI1,
          ← hI2]
      have e : D w = t * (I2 + 1) := by rw [ht]; field_simp
      rw [h1, e] at h0
      rw [e]
      nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (show (0 : ℝ) ≤ I2 + 1 by linarith)]
    have : (D w) ^ 2 ≤ 2 * Real.pi * (I2 + 1) * diskEnergy u := by
      refine CS.trans ?_
      have := mul_le_mul_of_nonneg_left I1le (show (0 : ℝ) ≤ I2 + 1 by linarith)
      linarith
    change |D w| ≤ _
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.abs_le_sqrt this
  have h1 := one 1 (Or.inl rfl)
  have h2 := one Complex.I (Or.inr rfl)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have e' : fderiv ℝ u w z = z.re * fderiv ℝ u w 1 + z.im * fderiv ℝ u w Complex.I := by
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e', Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a := mul_le_mul (Complex.abs_re_le_norm z) h1 (abs_nonneg _) (norm_nonneg z)
  have b := mul_le_mul (Complex.abs_im_le_norm z) h2 (abs_nonneg _) (norm_nonneg z)
  linarith

/-! ## Pulling back by an affine map commutes with restriction -/

lemma aff_rule (V : Window) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    ∃ Pf : Test V → Test ⊤,
      (∀ (h : Fld ⊤) (φ : Test V),
        pullAdd V (fun w => z + (s : ℂ) * w) (fun _ => 0) h φ = h (Pf φ)) ∧
      (∀ φ, tsupport (Pf φ : ℂ → ℝ) ⊆ (fun w => z + (s : ℂ) * w) '' points V) ∧
      (∀ φ : Test V, ∀ w ∈ points V, Pf φ (z + (s : ℂ) * w) * s ^ 2 = φ w) ∧
      ∀ h : Fld ⊤, PullAdd (fun w => z + (s : ℂ) * w) (fun _ => 0) h
        (pullAdd V (fun w => z + (s : ℂ) * w) (fun _ => 0) h) := by
  have sne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have dv : ∀ w : ℂ, deriv (fun w => z + (s : ℂ) * w) w = s := by
    intro w
    rw [deriv_const_add, deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
  have nrm : ∀ w : ℂ, ‖deriv (fun w => z + (s : ℂ) * w) w‖ ^ 2 = s ^ 2 := by
    intro w
    rw [dv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨Pf, hs', hP, -, hj⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := ⊤) (V := V)
    (f := fun w => z + (s : ℂ) * w) (b := fun _ => 0)
    (by fun_prop : Differentiable ℂ (fun w => z + (s : ℂ) * w)).differentiableOn
    (fun a _ b _ h => mul_left_cancel₀ sne (add_left_cancel h))
    (fun _ _ => mem_univ _) continuousOn_const
  have hP' : ∀ (h : Fld ⊤) (φ : Test V),
      pullAdd V (fun w => z + (s : ℂ) * w) (fun _ => 0) h φ = h (Pf φ) := by
    intro h φ
    rw [hP]
    simp
  refine ⟨Pf, hP', hs', fun φ w hw => ?_, fun h φ => ?_⟩
  · have := hj φ w hw
    rwa [nrm] at this
  · refine ⟨Pf φ, hs' φ, hj φ, ?_⟩
    rw [hP']
    simp

lemma restrict_pull {V V' : Window} (hV : V ≤ V') (z : ℂ) {s : ℝ} (hs : 0 < s) (h : Fld ⊤) :
    restrictField V (pullAdd V' (fun w => z + (s : ℂ) * w) (fun _ => 0) h) =
      pullAdd V (fun w => z + (s : ℂ) * w) (fun _ => 0) h := by
  have sne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have inj : Function.Injective fun w : ℂ => z + (s : ℂ) * w := fun a b h =>
    mul_left_cancel₀ sne (add_left_cancel h)
  obtain ⟨P1, a1, s1, j1, -⟩ := aff_rule V z hs
  obtain ⟨P2, a2, s2, j2, -⟩ := aff_rule V' z hs
  refine DFunLike.ext _ _ fun φ => ?_
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hV, a2, a1]
  congr 1
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨w, rfl⟩ : ∃ w, x = z + (s : ℂ) * w := ⟨(x - z) / s, by
    rw [mul_div_cancel₀ _ sne, add_sub_cancel]⟩
  have s20 : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
  refine mul_right_cancel₀ s20 ?_
  have zero : ∀ (Q : Window) (t : Test ⊤), tsupport (t : ℂ → ℝ) ⊆ (fun w => z + (s : ℂ) * w) ''
      points Q → w ∉ points Q → t (z + (s : ℂ) * w) = 0 := by
    intro Q t ht hw
    refine image_eq_zero_of_notMem_tsupport fun hx => hw ?_
    obtain ⟨y, hy, e⟩ := ht hx
    rwa [← inj e]
  by_cases hw' : w ∈ points V'
  · rw [j2 _ w hw', asTest_val hV]
    by_cases hw : w ∈ points V
    · rw [j1 φ w hw]
    · rw [zero V _ (s1 φ) hw, zero_mul]
      refine image_eq_zero_of_notMem_tsupport fun h => hw ?_
      exact φ.tsupport_subset h
  · rw [zero V' _ (s2 _) hw', zero V _ (s1 φ) (fun h => hw' (hV h))]

lemma restrict_rep {V : Window} (hV : V ≤ (⊤ : Window)) {r : ℝ} (r0 : 0 < r) (g : Fld ⊤) :
    reduceField r (restrictField V (reduceField r g).rep) = reduceField r (restrictField V g) := by
  have e : reduceField r (reduceField r g).rep = reduceField r g :=
    IGBlueprint.Lib.N21_2.reduce_rep r0 (reduceField r g)
  obtain ⟨j, hj⟩ : fieldCongr r (reduceField r g).rep g :=
    ((IGBlueprint.Lib.N21_2.fieldCongr_equivalence_window r).eqvGen_iff).1 (Quot.eqvGen_exact e)
  refine Quot.sound ⟨j, DFunLike.ext _ _ fun φ => ?_⟩
  have h1 : LocallyIntegrableOn (fun _ : ℂ => (j : ℝ) * r) (points (⊤ : Window)) :=
    locallyIntegrableOn_const _
  have h4 : LocallyIntegrableOn (fun _ : ℂ => (j : ℝ) * r) (points V) :=
    locallyIntegrableOn_const _
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hV]
  refine (DFunLike.congr_fun hj (asTest ⊤ φ)).trans ?_
  show (reduceField r g).rep (asTest ⊤ φ) + regular ⊤ (fun _ => (j : ℝ) * r) (asTest ⊤ φ) =
    restrictField V (reduceField r g).rep φ + regular V (fun _ => (j : ℝ) * r) φ
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hV,
    IGBlueprint.Lib.N25_2.regular_apply h1, IGBlueprint.Lib.N25_2.regular_apply h4]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [asTest_val hV]

/-! ## The theorem -/

set_option maxHeartbeats 800000 in
theorem P5b_separated (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ C₁ ζ : ℝ, 0 < C₁ ∧ 0 < ζ ∧ ζ < 1 ∧ ∀ (m : ℕ) (z : Fin m → ℂ) (s : ℝ), 0 < s →
      Pairwise (fun i j => Disjoint (Metric.ball (z i) (6 * s)) (Metric.ball (z j) (6 * s))) →
      ∀ S : Set (ModField (ballWin 0 4) (IGBlueprint.period (γ ^ 2))), MeasurableSet S →
        wpField (IGBlueprint.period (γ ^ 2))
            {H | ∀ j, (H.inChart ⊤ (fun w => z j + (s : ℂ) * w) (fun _ => 0)).part
              (ballWin 0 4) ∈ S} ≤
          (ENNReal.ofReal C₁ * gffLaw (ballWin 0 6) (fun _ => 0)
            {D | reduceField (IGBlueprint.period (γ ^ 2)) (restrictField (ballWin 0 4) D) ∈ S} ^ ζ)
              ^ m := by
  have flow : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have r0 : 0 < IGBlueprint.period (γ ^ 2) := IGBlueprint.Lib.N27_1.period_pos' flow
  obtain ⟨C, C0, hE⟩ := P5a_energy
  obtain ⟨L, L0, hL⟩ := dir_bound
  -- the cut-off
  let χ : ContDiffBump (0 : ℂ) := ⟨4, 22 / 5, by norm_num, by norm_num⟩
  obtain ⟨M0, hM0⟩ := (χ.contDiff.continuous_fderiv (n := 1) one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  set M := max M0 0 with hM
  have M0' : 0 ≤ M := le_max_right _ _
  have hMb : ∀ x, ‖fderiv ℝ χ x‖ ≤ M := fun x => (hM0 x).trans (le_max_left _ _)
  set a : ℝ := M * IGBlueprint.period (γ ^ 2) with ha
  set b : ℝ := (1 + 22 / 5 * M) * L with hb
  have b0 : 0 < b := by positivity
  set B : ℝ := 36 * b ^ 2 with hB
  have B0 : 0 < B := by positivity
  set ζ : ℝ := (2 * B + 1)⁻¹ with hζ
  have ζ0 : 0 < ζ := by positivity
  have ζ1 : ζ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set κ : ℝ := ζ / (2 * (1 - ζ)) with hκ
  have κB : κ * B = 1 / 4 := by
    have h1 : (2 * B + 1) ≠ 0 := by positivity
    have h2 : (2 * B + 1) - 1 ≠ 0 := by
      have : (2 * B + 1) - 1 = 2 * B := by ring
      rw [this]; positivity
    have e : κ = (4 * B)⁻¹ := by
      rw [hκ, hζ]
      field_simp
      ring
    rw [e]
    field_simp
  have κ0 : 0 ≤ κ := div_nonneg ζ0.le (by linarith)
  refine ⟨Real.exp (κ * (36 * a ^ 2) + C / 2), ζ, Real.exp_pos _, ζ0, ζ1,
    fun m z s hs hd S Sm => ?_⟩
  obtain ⟨Ω, mΩ, P, H, D, u, hP, hH, hD, hDi, hind, hum, hae, hexp⟩ := hE γ hγ m z s hs hd
  clear hE
  generalize IGBlueprint.period (γ ^ 2) = r at *
  set gff := gffLaw B6 (fun _ => (0 : ℝ)) with hgff
  have adm : ZBAdmissible B6 := zbAdmissible_of_isBounded (by
    change Bornology.IsBounded ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
    rw [pts]; exact isBounded_ball)
  have gP : IsProbabilityMeasure gff :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw adm locallyIntegrableOn_zero
  have gne : (points B6).Nonempty := ⟨0, by
    change (0 : ℂ) ∈ ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
    rw [pts]; exact mem_ball_self (by norm_num)⟩
  set E : Set (Fld B6) := {d | reduceField r (restrictField B4 d) ∈ S} with hEdef
  have Em : MeasurableSet E :=
    ((IGBlueprint.Lib.N22_1Fin.measurable_reduceField r).comp
      (IGBlueprint.Lib.N2_3R.measurable_restrictField le46)) Sm
  set p := gff E with hp
  -- the event on the plane
  set F : Set (WPField r) := {H | ∀ j,
    (H.inChart ⊤ (fun w => z j + (s : ℂ) * w) (fun _ => 0)).part (ballWin 0 4) ∈ S} with hF
  have part : ∀ (h : WPField r) (j : Fin m),
      (h.inChart ⊤ (fun w => z j + (s : ℂ) * w) (fun _ => 0)).part (ballWin 0 4) =
        reduceField r (pullAdd B4 (fun w => z j + (s : ℂ) * w) (fun _ => 0) h.rep) := by
    intro h j
    rw [← restrict_pull (V := B4) (V' := ⊤) le_top (z j) hs]
    exact restrict_rep le_top r0 _
  have pm : ∀ j : Fin m,
      Measurable (pullAdd B4 (fun w => z j + (s : ℂ) * w) (fun _ => 0) : Fld ⊤ → Fld B4) := by
    intro j
    have sne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    refine IGBlueprint.Lib.N9_5.measurable_pullAdd (fun w _ => ?_) fun h => ?_
    · rw [deriv_const_add, deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
      exact sne
    · obtain ⟨-, -, -, -, ex⟩ := aff_rule B4 (z j) hs
      exact ⟨_, ex h⟩
  have Fm : MeasurableSet F := by
    have e : F = ⋂ j, (fun h : WPField r => reduceField r
        (pullAdd B4 (fun w => z j + (s : ℂ) * w) (fun _ => 0) h.rep)) ⁻¹' S := by
      ext h
      simp only [hF, mem_ofPred_eq, mem_iInter, mem_preimage, part]
    rw [e]
    exact MeasurableSet.iInter fun j =>
      (IGBlueprint.Lib.N22_1Fin.measurable_reduceField r).comp
        ((pm j).comp (IGBlueprint.Lib.N21_2.measurable_rep r0)) Sm
  -- the harmonic parts as fields
  set V : Fin m → Ω → Fld B6 := fun j ω => harmField (u j ω) with hV
  have um : ∀ j, Measurable fun ω => u j ω := fun j => measurable_pi_iff.2 fun w => hum j w
  have Vm : Measurable fun ω j => V j ω :=
    measurable_pi_iff.2 fun j => measurable_harmField.comp (um j)
  have Dm : AEMeasurable (fun ω j => D j ω) P := aemeasurable_pi_iff.2 fun j => (hD j).aemeasurable
  have DV : IndepFun (fun ω j => D j ω) (fun ω j => V j ω) P :=
    hind.comp (φ := id) (ψ := fun y : Fin m → ℂ → ℝ => fun j => harmField (y j)) measurable_id
      (measurable_pi_iff.2 fun j => measurable_harmField.comp (measurable_pi_apply j))
  have Dlaw : P.map (fun ω j => D j ω) = Measure.pi fun _ : Fin m => gff := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j => (hD j).aemeasurable).1 hDi]
    exact congrArg _ (funext fun j => (hD j).map_eq)
  set ν := P.map (fun ω j => V j ω) with hν
  have νP : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff Vm.aemeasurable).2 inferInstance
  have joint : P.map (fun ω => ((fun j => D j ω), fun j => V j ω)) =
      (Measure.pi fun _ : Fin m => gff).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map Dm Vm.aemeasurable).1 DV, Dlaw]
  set A : Set ((Fin m → Fld B6) × (Fin m → Fld B6)) := {q | ∀ j, q.1 j + q.2 j ∈ E} with hA
  have Am : MeasurableSet A := by
    have e : A = ⋂ j, (fun q : (Fin m → Fld B6) × (Fin m → Fld B6) => (q.1 j, q.2 j)) ⁻¹'
        ((fun p : Fld B6 × Fld B6 => p.1 + p.2) ⁻¹' E) := by
      ext q
      simp only [hA, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [e]
    exact MeasurableSet.iInter fun j =>
      (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)) (measurable_addFld Em)
  have slice : ∀ v : Fin m → Fld B6, (Measure.pi fun _ : Fin m => gff)
      ((fun d => (d, v)) ⁻¹' A) = ∏ j, gff {d | d + v j ∈ E} := by
    intro v
    have e : (fun d => (d, v)) ⁻¹' A = Set.pi univ fun j => {d | d + v j ∈ E} := by
      ext d
      simp only [hA, mem_preimage, mem_ofPred_eq, mem_univ_pi]
    rw [e, Measure.pi_pi]
  have gm : Measurable fun v : Fin m → Fld B6 => ∏ j, gff {d | d + v j ∈ E} := by
    have e : (fun v : Fin m → Fld B6 => ∏ j, gff {d | d + v j ∈ E}) =
        fun v => (Measure.pi fun _ : Fin m => gff) ((fun d => (d, v)) ⁻¹' A) :=
      funext fun v => (slice v).symm
    rw [e]
    exact measurable_measure_prodMk_right Am
  have prob : P {ω | ∀ j, D j ω + V j ω ∈ E} = ∫⁻ ω, ∏ j, gff {d | d + V j ω ∈ E} ∂P := by
    have h1 : P {ω | ∀ j, D j ω + V j ω ∈ E} =
        (P.map (fun ω => ((fun j => D j ω), fun j => V j ω))) A :=
      (Measure.map_apply_of_aemeasurable (Dm.prodMk Vm.aemeasurable) Am).symm
    rw [h1, joint, Measure.prod_apply_symm Am]
    simp only [slice]
    rw [hν, lintegral_map gm Vm]
  -- the event is the same
  have same : ∀ᵐ ω ∂P, (H ω ∈ F ↔ ∀ j, D j ω + V j ω ∈ E) ∧
      ∀ j, gff {d | d + V j ω ∈ E} ≤
        ENNReal.ofReal (Real.exp (κ * (36 * a ^ 2))) * p ^ ζ *
          ENNReal.ofReal (Real.exp (1 / 4 * diskEnergy (u j ω))) := by
    filter_upwards [hae] with ω h
    have cont : ∀ j, ContinuousOn (u j ω) (ball 0 6) := fun j x hx =>
      ((h j).1 x hx).1.continuousAt.continuousWithinAt
    have ul : ∀ j, LocallyIntegrableOn (u j ω) (points B6) := fun j => by
      change LocallyIntegrableOn (u j ω) ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
      rw [pts]
      exact (cont j).locallyIntegrableOn measurableSet_ball
    have Veq : ∀ j, V j ω = regular B6 (u j ω) := fun j => harmField_eq (cont j)
    have part6 : ∀ j, (H ω ∈ F → True) ∧
        (((H ω).inChart ⊤ (fun w => z j + (s : ℂ) * w) (fun _ => 0)).part (ballWin 0 4) =
          reduceField r (restrictField B4 (D j ω + V j ω))) := by
      intro j
      refine ⟨fun _ => trivial, ?_⟩
      have e6 := (h j).2
      set X : Fld B6 := regular B6 (u j ω) + D j ω with hX
      change reduceField r (pullAdd B6 (fun w => z j + (s : ℂ) * w) (fun _ => 0) (H ω).rep) =
        reduceField r X at e6
      have X' : D j ω + V j ω = X := by rw [Veq, hX, add_comm]
      rw [part, X', ← restrict_pull le46 (z j) hs]
      obtain ⟨k, hk⟩ : fieldCongr r
          (pullAdd B6 (fun w => z j + (s : ℂ) * w) (fun _ => 0) (H ω).rep) X :=
        ((IGBlueprint.Lib.N21_2.fieldCongr_equivalence_window r).eqvGen_iff).1
          (Quot.eqvGen_exact e6)
      refine Quot.sound ⟨k, DFunLike.ext _ _ fun φ => ?_⟩
      have h6 : LocallyIntegrableOn (fun _ : ℂ => (k : ℝ) * r) (points B6) :=
        locallyIntegrableOn_const _
      have h4 : LocallyIntegrableOn (fun _ : ℂ => (k : ℝ) * r) (points B4) :=
        locallyIntegrableOn_const _
      rw [IGBlueprint.Lib.N2_3R.restrictField_apply le46, hk]
      show (pullAdd B6 (fun w => z j + (s : ℂ) * w) (fun _ => 0) (H ω).rep) (asTest B6 φ) +
          regular B6 (fun _ => (k : ℝ) * r) (asTest B6 φ) =
        restrictField B4 (pullAdd B6 (fun w => z j + (s : ℂ) * w) (fun _ => 0) (H ω).rep) φ +
          regular B4 (fun _ => (k : ℝ) * r) φ
      rw [IGBlueprint.Lib.N2_3R.restrictField_apply le46,
        IGBlueprint.Lib.N25_2.regular_apply h6, IGBlueprint.Lib.N25_2.regular_apply h4]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [asTest_val le46]
    refine ⟨?_, fun j => ?_⟩
    · change (∀ j, _) ↔ _
      refine forall_congr' fun j => ?_
      rw [(part6 j).2]
      rfl
    -- cut off the harmonic part
    have harm := (h j).1
    set U := u j ω with hU
    have hharm : HarmonicOnNhd U (ball 0 6) := harm
    set c : ℝ := ⌊U 0 / r⌋ * r with hc
    set g : ℂ → ℝ := fun x => χ x * (U x - c) with hg
    set e := diskEnergy U with he
    have e0 : 0 ≤ e :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
    have gsupp : tsupport g ⊆ closedBall (0 : ℂ) (22 / 5) := by
      have : tsupport g ⊆ tsupport χ := tsupport_mul_subset_left
      rwa [χ.tsupport_eq] at this
    have g6 : closedBall (0 : ℂ) (22 / 5) ⊆ ball 0 6 := closedBall_subset_ball (by norm_num)
    have gsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
      refine contDiff_iff_contDiffAt.2 fun x => ?_
      by_cases hx : x ∈ ball (0 : ℂ) 6
      · exact χ.contDiffAt.mul
          (((HarmonicAt.analyticAt (hharm x hx)).contDiffAt).sub contDiffAt_const)
      · have : x ∉ tsupport g := fun h => hx (g6 (gsupp h))
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 this)
    have gc : HasCompactSupport g :=
      (isCompact_closedBall (0 : ℂ) (22 / 5)).of_isClosed_subset (isClosed_tsupport _) gsupp
    have gz : g ∈ QuantumZipper.zeroSpace (points B6) := by
      refine ⟨gsm, gc, ?_⟩
      change tsupport g ⊆ ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
      rw [pts]; exact gsupp.trans g6
    have gl : LocallyIntegrableOn g (points B6) :=
      gsm.continuous.locallyIntegrable.locallyIntegrableOn _
    have bd : ∀ x, ‖fderiv ℝ g x‖ ≤ a + b * √e := by
      intro x
      by_cases hx : x ∈ closedBall (0 : ℂ) (22 / 5)
      swap
      · have : x ∉ tsupport g := fun h => hx (gsupp h)
        rw [fderiv_of_notMem_tsupport ℝ this, norm_zero]
        have : 0 ≤ a := by rw [ha]; exact mul_nonneg M0' r0.le
        positivity
      have hx' := mem_closedBall_zero_iff.1 hx
      have diff : ∀ y ∈ closedBall (0 : ℂ) (22 / 5), DifferentiableAt ℝ U y := fun y hy =>
        ((HarmonicAt.analyticAt (hharm y (g6 hy))).differentiableAt)
      have dU : ‖fderiv ℝ U x‖ ≤ L * √e := hL U hharm x hx'
      have osc : ‖U x - U 0‖ ≤ L * √e * ‖x - 0‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le diff
          (fun y hy => hL U hharm y (mem_closedBall_zero_iff.1 hy)) (convex_closedBall _ _)
          (mem_closedBall_self (by norm_num)) hx
      have c0 : |U 0 - c| ≤ r := by
        have r0' : 0 < r := r0
        have e1 : U 0 - c = Int.fract (U 0 / r) * r := by
          rw [hc, Int.fract]; field_simp
        rw [e1, abs_of_nonneg (mul_nonneg (Int.fract_nonneg _) r0'.le)]
        exact mul_le_of_le_one_left r0'.le (Int.fract_lt_one _).le
      have val : |U x - c| ≤ r + L * √e * (22 / 5) := by
        rw [sub_zero] at osc
        have h1 : |U x - U 0| ≤ L * √e * (22 / 5) := by
          rw [← Real.norm_eq_abs]
          exact osc.trans (mul_le_mul_of_nonneg_left hx' (by positivity))
        have h2 := abs_sub_le (U x) (U 0) c
        linarith
      have dg : fderiv ℝ g x = χ x • fderiv ℝ U x + (U x - c) • fderiv ℝ χ x := by
        have h1 : HasFDerivAt χ (fderiv ℝ χ x) x :=
          ((χ.contDiffAt (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
        have h2 : HasFDerivAt (fun y => U y - c) (fderiv ℝ U x) x :=
          (diff x hx).hasFDerivAt.sub_const c
        exact (h1.mul h2).fderiv
      have n1 : ‖χ x • fderiv ℝ U x‖ ≤ L * √e := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans dU
      have n2 : ‖(U x - c) • fderiv ℝ χ x‖ ≤ (r + L * √e * (22 / 5)) * M := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul val (hMb x) (norm_nonneg _) (le_trans (abs_nonneg _) val)
      have : (r + L * √e * (22 / 5)) * M + L * √e = a + b * √e := by
        rw [ha, hb]; ring
      rw [dg, ← this, add_comm ((r + L * √e * (22 / 5)) * M)]
      exact (norm_add_le _ _).trans (add_le_add n1 n2)
    have energy : dirichletEnergyOn (points B6) g ≤ 36 * a ^ 2 + B * e := by
      have sq : ∀ x, ‖fderiv ℝ g x‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 * e := by
        intro x
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (bd x) 2
        have h2 : (b * √e) ^ 2 = b ^ 2 * e := by rw [mul_pow, Real.sq_sqrt e0]
        nlinarith [sq_nonneg (a - b * √e)]
      have vol : (volume : Measure ℂ).real (ball (0 : ℂ) 6) = 36 * Real.pi := by
        rw [measureReal_def, Complex.volume_ball]
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      have hi : ∫ x in ball (0 : ℂ) 6, ‖fderiv ℝ g x‖ ^ 2 ≤
          (2 * a ^ 2 + 2 * b ^ 2 * e) * (36 * Real.pi) := by
        have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ball (0 : ℂ) 6)
          (f := fun x => ‖fderiv ℝ g x‖ ^ 2) (C := 2 * a ^ 2 + 2 * b ^ 2 * e)
          measure_ball_lt_top (fun x _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq x)
        rw [vol] at h1
        exact (le_abs_self _).trans h1
      unfold dirichletEnergyOn
      have e1 : (points B6) = ball (0 : ℂ) 6 := pts 6
      rw [e1]
      refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans (le_of_eq ?_)
      rw [hB]
      field_simp
    have restr : ∀ d : Fld B6, restrictField B4 (d + regular B6 g) =
        restrictField B4 (d + regular B6 U + regular B6 (fun _ => -c)) := by
      intro d
      have cl : LocallyIntegrableOn (fun _ : ℂ => -c) (points B6) := locallyIntegrableOn_const _
      refine DFunLike.ext _ _ fun φ => ?_
      rw [IGBlueprint.Lib.N2_3R.restrictField_apply le46,
        IGBlueprint.Lib.N2_3R.restrictField_apply le46]
      show d (asTest B6 φ) + regular B6 g (asTest B6 φ) =
        d (asTest B6 φ) + regular B6 U (asTest B6 φ) + regular B6 (fun _ => -c) (asTest B6 φ)
      rw [IGBlueprint.Lib.N25_2.regular_apply gl, IGBlueprint.Lib.N25_2.regular_apply (ul j),
        IGBlueprint.Lib.N25_2.regular_apply cl, add_assoc]
      congr 1
      have iU : Integrable (fun x => U x * asTest B6 φ x) := by
        have hk : IsCompact (tsupport (asTest B6 φ : ℂ → ℝ)) := (asTest B6 φ).hasCompactSupport
        have h1 : IntegrableOn (fun x => U x * asTest B6 φ x)
            (tsupport (asTest B6 φ : ℂ → ℝ)) :=
          ((ul j).integrableOn_compact_subset (asTest B6 φ).tsupport_subset hk).mul_continuousOn
            (asTest B6 φ).continuous.continuousOn hk
        refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
        exact subset_tsupport _ (right_ne_zero_of_mul hx)
      have ic : Integrable (fun x => -c * asTest B6 φ x) :=
        ((asTest B6 φ).continuous.integrable_of_hasCompactSupport
          (asTest B6 φ).hasCompactSupport).const_mul _
      rw [← integral_add iU ic]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [asTest_val le46]
      by_cases hx : x ∈ ball (0 : ℂ) 4
      · have : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
        simp only [hg, this, one_mul]
        ring
      · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (by
          have := φ.tsupport_subset h
          rwa [pts] at this)
        simp only [this, mul_zero, add_zero]
    have cls : ∀ d : Fld B6, (d + regular B6 g ∈ E ↔ d + V j ω ∈ E) := by
      intro d
      have : reduceField r (restrictField B4 (d + regular B6 g)) =
          reduceField r (restrictField B4 (d + V j ω)) := by
        rw [restr, Veq]
        refine (Quot.sound ⟨⌊U 0 / r⌋, DFunLike.ext _ _ fun φ => ?_⟩)
        have cl : LocallyIntegrableOn (fun _ : ℂ => -c) (points B6) := locallyIntegrableOn_const _
        have cl4 : LocallyIntegrableOn (fun _ : ℂ => (⌊U 0 / r⌋ : ℝ) * r) (points B4) :=
          locallyIntegrableOn_const _
        show restrictField B4 (d + regular B6 U) φ = restrictField B4 (d + regular B6 U +
          regular B6 (fun _ => -c)) φ + regular B4 (fun _ => (⌊U 0 / r⌋ : ℝ) * r) φ
        rw [IGBlueprint.Lib.N2_3R.restrictField_apply le46,
          IGBlueprint.Lib.N2_3R.restrictField_apply le46]
        show (d + regular B6 U) (asTest B6 φ) = (d + regular B6 U) (asTest B6 φ) +
          regular B6 (fun _ => -c) (asTest B6 φ) + regular B4 (fun _ => (⌊U 0 / r⌋ : ℝ) * r) φ
        rw [IGBlueprint.Lib.N25_2.regular_apply cl, IGBlueprint.Lib.N25_2.regular_apply cl4]
        have : ∫ x, -c * asTest B6 φ x = -∫ x, (⌊U 0 / r⌋ : ℝ) * r * φ x := by
          rw [← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [asTest_val le46, hc, neg_mul]
        rw [this]
        ring
      change reduceField r (restrictField B4 (d + regular B6 g)) ∈ S ↔
        reduceField r (restrictField B4 (d + V j ω)) ∈ S
      rw [this]
    have e1 : gff {d | d + V j ω ∈ E} = (gff.map (· + regular B6 g)) E := by
      rw [Measure.map_apply (IGBlueprint.Lib.N25_2.measurable_add_fld _) Em]
      exact congrArg _ (Set.ext fun d => (cls d).symm)
    rw [e1]
    refine (shift_le B6 adm gne g gz ζ ζ0 ζ1 E Em).trans ?_
    rw [← hκ, ← hgff, ← hp, mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    gcongr
    refine (mul_le_mul_of_nonneg_left energy κ0).trans (le_of_eq ?_)
    rw [mul_add, ← mul_assoc κ B, κB]
  -- put the disks together
  have c0 : wpField r F = P {ω | ∀ j, D j ω + V j ω ∈ E} := by
    rw [← hH.map_eq, Measure.map_apply_of_aemeasurable hH.aemeasurable Fm]
    exact measure_congr (same.mono fun ω h => propext h.1)
  set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (κ * (36 * a ^ 2))) * p ^ ζ with hk
  have ktop : k ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ζ0.le (measure_ne_top _ _))
  change wpField r F ≤ (ENNReal.ofReal (Real.exp (κ * (36 * a ^ 2) + C / 2)) * p ^ ζ) ^ m
  rw [c0, prob]
  calc ∫⁻ ω, ∏ j, gff {d | d + V j ω ∈ E} ∂P
      ≤ ∫⁻ ω, k ^ m * ENNReal.ofReal (Real.exp (1 / 4 * ∑ j, diskEnergy (u j ω))) ∂P := by
        refine lintegral_mono_ae (same.mono fun ω h => ?_)
        refine (Finset.prod_le_prod' fun j _ => h.2 j).trans (le_of_eq ?_)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
          ← Finset.mul_sum]
    _ = k ^ m * ∫⁻ ω, ENNReal.ofReal (Real.exp (1 / 4 * ∑ j, diskEnergy (u j ω))) ∂P :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top ktop)
    _ ≤ k ^ m * ENNReal.ofReal (Real.exp (2 * C * (1 / 4) * (m : ℝ))) := by
        gcongr
        exact hexp (1 / 4) ⟨by norm_num, le_rfl⟩
    _ = (ENNReal.ofReal (Real.exp (κ * (36 * a ^ 2) + C / 2)) * p ^ ζ) ^ m := by
        have e : ENNReal.ofReal (Real.exp (2 * C * (1 / 4) * (m : ℝ))) =
            ENNReal.ofReal (Real.exp (C / 2)) ^ m := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          congr 2
          ring
        rw [e, ← mul_pow, hk, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_right_comm]

end MoT.Pf.S23_P5b
