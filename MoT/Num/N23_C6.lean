import MoT.Num.N23_C9
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.N6_5Dilate
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Second moments on squares, and no atoms

The input is `PairStep`, for pairs in one square of side one only; the two-point bound is not used.
By scaling, a square of side `s = 2^{-n}` becomes one of side one with
`Im z ≥ 1`. There the scaled area at `r = 0` is at most one, the steps from `r = 0` on are summed in `L²`, and the lemma of Fatou
gives a bound for the limit; scaling back gives `C s^{2d}`. A compact `K` in the open half-plane holds at most `C_K s^{-2}` squares of
side `s`, so the sum of their second moments is at most `C_K s^{2d-2}`. As `d > 1`, this is summable over the levels. The factor
`s^d ∫_S G` does not come out of this argument; for it see `N23_C6Stop`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Pointwise
open IGBlueprint

namespace MoT.N23

/-! ## The law of the chord -/

private theorem bare_ordered : Word.bare.ordered := by
  rw [IGBlueprint.Lib.N7_1K.ordered_iff]
  simp [Word.bare]

private theorem sq_pos_of {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 0 < γ ^ 2 := pow_pos hγ.1 2

theorem isProbabilityMeasure_adjLaw {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := by
  rw [IGBlueprint.Lib.N14_2.zero_pair (sq_pos_of hγ)]
  exact IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal (sq_pos_of hγ) bare_ordered

private theorem measurable_dil {a : ℝ} (ha : 0 < a) : Measurable fun A : Curve => A.map (dilation a) :=
  IGBlueprint.Lib.N61_1.measurable_cmap (IGBlueprint.Lib.N61_1.continuous_dilation ha.ne')

/-- The law of the chord is invariant under dilations. -/
theorem adjLaw_dilation {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a : ℝ} (ha : 0 < a) :
    (adjLaw (γ ^ 2) 0 0).map (fun A => A.map (dilation a)) = adjLaw (γ ^ 2) 0 0 := by
  rw [IGBlueprint.Lib.N14_2.zero_pair (sq_pos_of hγ),
    ← IGBlueprint.Lib.N61_1.chordal_wdil' (sq_pos_of hγ) bare_ordered ha]
  rfl

theorem finiteTrace_dilation (A : Curve) {a : ℝ} (ha : 0 < a) :
    (A.map (dilation a)).finiteTrace = a • A.finiteTrace := by
  ext z
  change pt z ∈ (A.map (dilation a)).trace ↔ _
  rw [IGBlueprint.Lib.N6_5.trace_map_dilation A ha, mem_smul_set]
  constructor
  · rintro ⟨p, hp, he⟩
    induction p using OnePoint.rec with
    | infty => exact absurd he (OnePoint.infty_ne_coe z)
    | coe w =>
      refine ⟨w, hp, ?_⟩
      have h := OnePoint.coe_injective he
      rw [← h]
      exact Complex.real_smul
  · rintro ⟨w, hw, rfl⟩
    refine ⟨pt w, hw, ?_⟩
    rw [IGBlueprint.Lib.N6_5.dilation_pt, Complex.real_smul]

theorem dim_mem {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : dim γ ∈ Ioo 1 (3 / 2) := by
  obtain ⟨h0, h2⟩ := hγ
  constructor <;> unfold dim <;> nlinarith

/-! ## Squares and scaled areas -/

theorem measurableSet_dyadicSquare (n j : ℤ) (k : ℕ) : MeasurableSet (dyadicSquare n j k) :=
  (Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ico)

theorem dyadicSquare_smul (n j : ℤ) (k : ℕ) :
    dyadicSquare n j k = ((2 : ℝ) ^ (-n)) • dyadicSquare 0 j k := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne']
  simp only [dyadicSquare, mem_ofPred_eq, mem_Ico, Complex.smul_re, Complex.smul_im, smul_eq_mul, neg_zero, zpow_zero, mul_one]
  rw [le_inv_mul_iff₀ ha, inv_mul_lt_iff₀ ha, le_inv_mul_iff₀ ha, inv_mul_lt_iff₀ ha]
  simp only [mul_comm]

theorem volume_dyadicSquare_zero (j : ℤ) (k : ℕ) : volume (dyadicSquare 0 j k) = 1 := by
  have e : dyadicSquare 0 j k = Complex.measurableEquivRealProd ⁻¹' (Ico (j : ℝ) (j + 1) ×ˢ Ico (k : ℝ) (k + 1)) := by
    ext z
    simp [dyadicSquare, Complex.measurableEquivRealProd_apply]
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  simp

theorem measurable_boxApprox (d : ℝ) {S : Set ℂ} (hS : MeasurableSet S) (r : ℝ) :
    Measurable fun A : Curve => boxApprox d A S r := by
  have h : MeasurableSet {p : Curve × ℂ | p.2 ∈ S ∧ Metric.infDist p.2 p.1.finiteTrace ≤ Real.exp (-r)} :=
    (measurable_snd hS).inter (measurableSet_le measurable_infDist_trace measurable_const)
  exact (measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) h).mul_const _

/-- The scaled area after a dilation. -/
theorem boxApprox_dilation (d : ℝ) (A : Curve) (S : Set ℂ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    boxApprox d (A.map (dilation a)) (a • S) r = ENNReal.ofReal (a ^ d) * boxApprox d A S (r + Real.log a) := by
  have hset : (a • S) ∩ {z | Metric.infDist z (A.map (dilation a)).finiteTrace ≤ Real.exp (-r)} =
      a • (S ∩ {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-(r + Real.log a))}) := by
    rw [finiteTrace_dilation A ha]
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne', mem_inter_iff, mem_inter_iff, mem_smul_set_iff_inv_smul_mem₀ ha.ne']
    refine and_congr_right fun _ => ?_
    have h1 : Metric.infDist z (a • A.finiteTrace) = a * Metric.infDist (a⁻¹ • z) A.finiteTrace := by
      conv_lhs => rw [← smul_inv_smul₀ ha.ne' z]
      rw [infDist_smul₀ ha.ne', Real.norm_of_nonneg ha.le]
    have h2 : Real.exp (-(r + Real.log a)) = a⁻¹ * Real.exp (-r) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log a), Real.exp_log ha, mul_comm]
    change Metric.infDist z (a • A.finiteTrace) ≤ Real.exp (-r) ↔
      Metric.infDist (a⁻¹ • z) A.finiteTrace ≤ Real.exp (-(r + Real.log a))
    rw [h1, h2, le_inv_mul_iff₀ ha]
  have h3 : a ^ d * a ^ (2 - d) = a ^ 2 := by
    rw [← Real.rpow_add ha, show d + (2 - d) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h4 : a ^ 2 * Real.exp ((2 - d) * r) = a ^ d * Real.exp ((2 - d) * (r + Real.log a)) := by
    rw [show (2 - d) * (r + Real.log a) = (2 - d) * r + Real.log a * (2 - d) by ring, Real.exp_add,
      ← Real.rpow_def_of_pos ha, ← h3]
    ring
  unfold boxApprox
  rw [hset, Measure.addHaar_smul, Complex.finrank_real_complex, abs_of_pos (pow_pos ha 2)]
  generalize volume (S ∩ {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-(r + Real.log a))}) = V
  calc ENNReal.ofReal (a ^ 2) * V * ENNReal.ofReal (Real.exp ((2 - d) * r))
      = ENNReal.ofReal (a ^ 2 * Real.exp ((2 - d) * r)) * V := by
        rw [ENNReal.ofReal_mul (pow_pos ha 2).le]
        ring
    _ = ENNReal.ofReal (a ^ d) * (V * ENNReal.ofReal (Real.exp ((2 - d) * (r + Real.log a)))) := by
        rw [h4, ENNReal.ofReal_mul (Real.rpow_nonneg ha.le d)]
        ring

theorem boxApprox_ne_top (d : ℝ) (A : Curve) {S : Set ℂ} (hS : volume S ≠ ∞) (r : ℝ) : boxApprox d A S r ≠ ∞ :=
  ENNReal.mul_ne_top (measure_ne_top_of_subset inter_subset_left hS) ENNReal.ofReal_ne_top

/-- The limit after a dilation. -/
theorem boxLim_dilation (d : ℝ) (A : Curve) (S : Set ℂ) {a : ℝ} (ha : 0 < a) :
    boxLim d (A.map (dilation a)) (a • S) = ENNReal.ofReal (a ^ d) * boxLim d A S := by
  change limsup (fun r => boxApprox d (A.map (dilation a)) (a • S) r) atTop = _
  simp only [boxApprox_dilation d A S ha]
  rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  congr 1
  change limsup (boxApprox d A S ∘ fun r => r + Real.log a) atTop = limsup (boxApprox d A S) atTop
  rw [limsup_comp, map_add_atTop_eq]

private theorem pow_scale (d : ℝ) (n : ℤ) :
    ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ d) ^ 2 = ENNReal.ofReal ((2 : ℝ) ^ (-(2 * d) * (n : ℝ))) := by
  rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 2
  push_cast
  ring

/-! ## Pairs of points -/

private theorem measurable_pointStep (d δ r : ℝ) : Measurable fun p : Curve × ℂ => pointStep d p.1 δ r p.2 := by
  unfold pointStep
  exact (Measurable.ite (measurableSet_le measurable_infDist_trace measurable_const) measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_le measurable_infDist_trace measurable_const) measurable_const measurable_const)

private theorem abs_pointStep_le (d δ r : ℝ) (A : Curve) (z : ℂ) :
    |pointStep d A δ r z| ≤ Real.exp ((2 - d) * r) + Real.exp ((2 - d) * (r + δ)) := by
  have h1 := Real.exp_pos ((2 - d) * r)
  have h2 := Real.exp_pos ((2 - d) * (r + δ))
  unfold pointStep
  rw [abs_le]
  constructor <;> split_ifs <;> linarith

/-- The scaled area is the integral of the scaled indicator. -/
private theorem integral_indic (d : ℝ) (A : Curve) {S : Set ℂ} (r : ℝ) :
    ∫ z in S, (if Metric.infDist z A.finiteTrace ≤ Real.exp (-r) then Real.exp ((2 - d) * r) else 0) =
      (boxApprox d A S r).toReal := by
  have hT : MeasurableSet {z : ℂ | Metric.infDist z A.finiteTrace ≤ Real.exp (-r)} :=
    measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const
  have e : (fun z : ℂ => if Metric.infDist z A.finiteTrace ≤ Real.exp (-r) then Real.exp ((2 - d) * r) else 0) =
      {z : ℂ | Metric.infDist z A.finiteTrace ≤ Real.exp (-r)}.indicator fun _ => Real.exp ((2 - d) * r) := by
    funext z
    simp [indicator_apply]
  rw [e, setIntegral_indicator hT, setIntegral_const, smul_eq_mul, boxApprox, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

private theorem integral_pointStep (d δ r : ℝ) (A : Curve) {S : Set ℂ} (hS : volume S ≠ ∞) :
    ∫ z in S, pointStep d A δ r z = (boxApprox d A S r).toReal - (boxApprox d A S (r + δ)).toReal := by
  have hi : ∀ t : ℝ, Integrable (fun z : ℂ =>
      if Metric.infDist z A.finiteTrace ≤ Real.exp (-t) then Real.exp ((2 - d) * t) else 0) (volume.restrict S) := by
    intro t
    have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS.lt_top⟩
    refine Integrable.of_bound (C := Real.exp ((2 - d) * t)) (Measurable.ite
      (measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const) measurable_const
      measurable_const).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have := Real.exp_pos ((2 - d) * t)
    split_ifs
    · rw [Real.norm_of_nonneg this.le]
    · simpa using this.le
  unfold pointStep
  rw [integral_sub (hi r) (hi (r + δ)), integral_indic, integral_indic]

private theorem ofReal_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ} (hf : Integrable f ν) :
    ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le

/-- The kernel of the pair bound has a finite integral on the disc of radius two. -/
private theorem kernel_finite {β : ℝ} (hβ : 0 < β) :
    ∫⁻ u in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (max 1 (‖u‖ ^ (β - 2))) ≠ ∞ := by
  have hm : Measurable fun u : ℂ => ‖u‖ ^ (β - 2) := measurable_norm.pow_const _
  have h1 : IntegrableOn (fun u : ℂ => ‖u‖ ^ (β - 2)) (Metric.ball 0 2) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2 - β) (by rw [Complex.finrank_real_complex]; norm_num)
      (by rw [Complex.finrank_real_complex]; push_cast; linarith) (ae_of_all _ fun u => ?_) hm.aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity), one_mul, neg_sub]
  have h2 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (Metric.ball 0 2) := integrableOn_const measure_ball_lt_top.ne
  have h3 := (h2.sup h1).lintegral_lt_top
  exact h3.ne

private theorem norm_sub_lt_two {j : ℤ} {k : ℕ} {z w : ℂ} (hz : z ∈ dyadicSquare 0 j k) (hw : w ∈ dyadicSquare 0 j k) :
    ‖z - w‖ < 2 := by
  simp only [dyadicSquare, mem_ofPred_eq, mem_Ico, neg_zero, zpow_zero, mul_one] at hz hw
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hw
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h1 : |(z - w).re| < 1 := by rw [Complex.sub_re, abs_lt]; constructor <;> linarith
  have h2 : |(z - w).im| < 1 := by rw [Complex.sub_im, abs_lt]; constructor <;> linarith
  linarith

/-- Almost all pairs of points of a set of the plane are pairs of different points of this set. -/
private theorem ae_pairs {S : Set ℂ} (hS : MeasurableSet S) :
    ∀ᵐ p ∂((volume : Measure ℂ).restrict S).prod ((volume : Measure ℂ).restrict S), p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S := by
  have hmem : ∀ᵐ p ∂((volume : Measure ℂ).restrict S).prod ((volume : Measure ℂ).restrict S), p ∈ S ×ˢ S := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hS.prod hS)
  have hdiag : ∀ᵐ p ∂((volume : Measure ℂ).restrict S).prod ((volume : Measure ℂ).restrict S), p.1 ≠ p.2 := by
    rw [ae_iff]
    have e : {p : ℂ × ℂ | ¬p.1 ≠ p.2} = diagonal ℂ := by
      ext p
      simp [mem_diagonal_iff]
    rw [e, Measure.measure_prod_null measurableSet_diagonal]
    refine ae_of_all _ fun x => ?_
    have e2 : Prod.mk x ⁻¹' diagonal ℂ = {x} := by
      ext y
      simp [mem_diagonal_iff, eq_comm]
    change (volume : Measure ℂ).restrict S (Prod.mk x ⁻¹' diagonal ℂ) = 0
    rw [e2]
    exact measure_singleton x
  filter_upwards [hdiag, hmem] with p hp hpS
  exact ⟨hp, hpS.1, hpS.2⟩

/-- The kernel of the pair bound, integrated over the pairs of points of a unit square. -/
private theorem kernel_square (β : ℝ) (j : ℤ) (k : ℕ) :
    ∫⁻ p, ENNReal.ofReal (max 1 (‖p.1 - p.2‖ ^ (β - 2)))
        ∂((volume : Measure ℂ).restrict (dyadicSquare 0 j k)).prod ((volume : Measure ℂ).restrict (dyadicSquare 0 j k)) ≤
      ∫⁻ u in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (max 1 (‖u‖ ^ (β - 2))) := by
  have hS : MeasurableSet (dyadicSquare 0 j k) := measurableSet_dyadicSquare 0 j k
  have hker : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (max 1 (‖p.1 - p.2‖ ^ (β - 2))) :=
    (measurable_const.max ((measurable_fst.sub measurable_snd).norm.pow_const _)).ennreal_ofReal
  rw [lintegral_prod (fun p : ℂ × ℂ => ENNReal.ofReal (max 1 (‖p.1 - p.2‖ ^ (β - 2)))) hker.aemeasurable]
  calc ∫⁻ z in dyadicSquare 0 j k, ∫⁻ w in dyadicSquare 0 j k, ENNReal.ofReal (max 1 (‖z - w‖ ^ (β - 2)))
      ≤ ∫⁻ _ in dyadicSquare 0 j k, ∫⁻ u in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (max 1 (‖u‖ ^ (β - 2))) := by
        refine lintegral_mono_ae ((ae_restrict_mem hS).mono fun z hz => ?_)
        calc ∫⁻ w in dyadicSquare 0 j k, ENNReal.ofReal (max 1 (‖z - w‖ ^ (β - 2)))
            ≤ ∫⁻ w in dyadicSquare 0 j k,
                (Metric.ball (0 : ℂ) 2).indicator (fun u => ENNReal.ofReal (max 1 (‖u‖ ^ (β - 2)))) (z - w) := by
              refine lintegral_mono_ae ((ae_restrict_mem hS).mono fun w hw => ?_)
              rw [indicator_of_mem (by rw [mem_ball_zero_iff]; exact norm_sub_lt_two hz hw)]
          _ ≤ ∫⁻ w, (Metric.ball (0 : ℂ) 2).indicator (fun u => ENNReal.ofReal (max 1 (‖u‖ ^ (β - 2)))) (z - w) :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ u in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (max 1 (‖u‖ ^ (β - 2))) := by
              rw [lintegral_sub_left_eq_self (μ := (volume : Measure ℂ))
                ((Metric.ball (0 : ℂ) 2).indicator fun u => ENNReal.ofReal (max 1 (‖u‖ ^ (β - 2)))) z,
                lintegral_indicator measurableSet_ball]
    _ = ∫⁻ u in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (max 1 (‖u‖ ^ (β - 2))) := by
        rw [lintegral_const, Measure.restrict_apply_univ, volume_dyadicSquare_zero, mul_one]

/-- A bounded measurable function of the curve and a point gives an integrable product over pairs of points. -/
private theorem integrable_pair {f : Curve × ℂ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (μ : Measure Curve)
    [IsProbabilityMeasure μ] (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    Integrable (fun x : Curve × ℂ × ℂ => f (x.1, x.2.1) * f (x.1, x.2.2)) (μ.prod (ν.prod ν)) := by
  have h1 : Measurable fun x : Curve × ℂ × ℂ => f (x.1, x.2.1) :=
    hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun x : Curve × ℂ × ℂ => f (x.1, x.2.2) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  refine Integrable.of_bound (C := M * M) (h1.mul h2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hM (x.1, x.2.1)))

/-- The product of the steps at the two points of a pair. -/
private def pairFun (d δ r : ℝ) (x : Curve × ℂ × ℂ) : ℝ := pointStep d x.1 δ r x.2.1 * pointStep d x.1 δ r x.2.2

private theorem integrable_pairFun (d δ r : ℝ) (μ : Measure Curve) [IsProbabilityMeasure μ] (ν : Measure ℂ)
    [IsProbabilityMeasure ν] : Integrable (pairFun d δ r) (μ.prod (ν.prod ν)) := by
  have h := integrable_pair (measurable_pointStep d δ r) (fun x => abs_pointStep_le d δ r x.1 x.2) μ ν
  change Integrable (fun x : Curve × ℂ × ℂ => pointStep d x.1 δ r x.2.1 * pointStep d x.1 δ r x.2.2) (μ.prod (ν.prod ν))
  exact h

/-- The square of the step is an integral over pairs. -/
private theorem sq_step (d δ r : ℝ) (A : Curve) {S : Set ℂ} (hS : volume S ≠ ∞) :
    ((boxApprox d A S (r + δ)).toReal - (boxApprox d A S r).toReal) ^ 2 =
      ∫ p, pairFun d δ r (A, p) ∂((volume : Measure ℂ).restrict S).prod ((volume : Measure ℂ).restrict S) := by
  have h' : ∫ p, pairFun d δ r (A, p) ∂((volume : Measure ℂ).restrict S).prod ((volume : Measure ℂ).restrict S) =
      (∫ z in S, pointStep d A δ r z) * ∫ w in S, pointStep d A δ r w :=
    integral_prod_mul (fun z => pointStep d A δ r z) fun w => pointStep d A δ r w
  rw [h', integral_pointStep d δ r A hS]
  ring

/-- The mean square step is an integral over pairs (Fubini). -/
private theorem stepSq_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (δ r : ℝ) {S : Set ℂ} (hS : volume S = 1) :
    stepSq γ S δ r = ENNReal.ofReal (∫ p, ∫ A, pairFun (dim γ) δ r (A, p) ∂adjLaw (γ ^ 2) 0 0
      ∂((volume : Measure ℂ).restrict S).prod ((volume : Measure ℂ).restrict S)) := by
  have := isProbabilityMeasure_adjLaw hγ
  have : IsProbabilityMeasure ((volume : Measure ℂ).restrict S) := ⟨by rw [Measure.restrict_apply_univ, hS]⟩
  have hSt : volume S ≠ ∞ := by rw [hS]; exact ENNReal.one_ne_top
  have hi := integrable_pairFun (dim γ) δ r (adjLaw (γ ^ 2) 0 0) ((volume : Measure ℂ).restrict S)
  have hsw := integral_integral_swap (f := fun A p => pairFun (dim γ) δ r (A, p)) hi
  unfold stepSq
  rw [← hsw, ofReal_integral_eq_lintegral_ofReal hi.integral_prod_left (ae_of_all _ fun A => ?_)]
  · exact lintegral_congr fun A => by rw [sq_step (dim γ) δ r A hSt]
  · change (0 : ℝ) ≤ ∫ p, pairFun (dim γ) δ r (A, p) ∂((volume : Measure ℂ).restrict S).prod ((volume : Measure ℂ).restrict S)
    rw [← sq_step (dim γ) δ r A hSt]
    positivity

/-- **From pairs of points to unit squares.** The mean square step is the integral over pairs in the square of the mean of the
product (Fubini; the diagonal has area zero). On the square `max(1, |z-w|^{β-2}) ≤ 1 + |z-w|^{β-2}` with `|z-w| ≤ √2`, and this has a
finite integral because `β > 0`, the same for all unit squares. -/
theorem squareStep_of_pairStep {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h4 : PairStep γ) : SquareStep γ := by
  have := isProbabilityMeasure_adjLaw hγ
  obtain ⟨C, β, hβ, hC⟩ := h4
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, K = ∫⁻ u in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (max 1 (‖u‖ ^ (β - 2))) := ⟨_, rfl⟩
  have hKt : K ≠ ∞ := by rw [hK]; exact kernel_finite hβ
  refine ⟨|C| * K.toReal, β, hβ, fun j k hk δ hδ r hr => ?_⟩
  have hS1 := volume_dyadicSquare_zero j k
  have : IsProbabilityMeasure ((volume : Measure ℂ).restrict (dyadicSquare 0 j k)) :=
    ⟨by rw [Measure.restrict_apply_univ, hS1]⟩
  have hi := integrable_pairFun (dim γ) δ r (adjLaw (γ ^ 2) 0 0) ((volume : Measure ℂ).restrict (dyadicSquare 0 j k))
  have him : ∀ z ∈ dyadicSquare 0 j k, 1 ≤ z.im := fun z hz => by
    have h := hz.2.1
    simp only [neg_zero, zpow_zero, mul_one] at h
    exact (Nat.one_le_cast.2 hk).trans h
  have hker : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (max 1 (‖p.1 - p.2‖ ^ (β - 2))) :=
    (measurable_const.max ((measurable_fst.sub measurable_snd).norm.pow_const _)).ennreal_ofReal
  have hD : (0 : ℝ) ≤ |C| * Real.exp (-β * r) := by positivity
  rw [stepSq_eq hγ δ r hS1]
  refine (ofReal_integral_le hi.integral_prod_right).trans ?_
  have h1 : ∀ᵐ p ∂((volume : Measure ℂ).restrict (dyadicSquare 0 j k)).prod
      ((volume : Measure ℂ).restrict (dyadicSquare 0 j k)),
      ENNReal.ofReal (∫ A, pairFun (dim γ) δ r (A, p) ∂adjLaw (γ ^ 2) 0 0) ≤
        ENNReal.ofReal (|C| * Real.exp (-β * r)) * ENNReal.ofReal (max 1 (‖p.1 - p.2‖ ^ (β - 2))) := by
    filter_upwards [ae_pairs (measurableSet_dyadicSquare 0 j k)] with p hp
    rw [← ENNReal.ofReal_mul hD]
    refine ENNReal.ofReal_le_ofReal ((hC δ hδ r hr p.1 p.2 (him _ hp.2.1) (him _ hp.2.2) hp.1).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
      (zero_le_one.trans (le_max_left _ _))
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul _ hker, mul_right_comm |C|, ENNReal.ofReal_mul hD, ENNReal.ofReal_toReal hKt]
  refine mul_le_mul' le_rfl ?_
  rw [hK]
  exact kernel_square β j k

/-- **Scaling of the mean square step** by a power of two. -/
theorem stepSq_scale {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (n j : ℤ) (k : ℕ) (hk : 0 < k) (δ r : ℝ) :
    stepSq γ (dyadicSquare n j k) δ r = ENNReal.ofReal ((2 : ℝ) ^ (-(2 * dim γ) * (n : ℝ))) *
      stepSq γ (dyadicSquare 0 j k) δ (r - n * Real.log 2) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
  have hlog : Real.log ((2 : ℝ) ^ (-n)) = -(n * Real.log 2) := by
    rw [Real.log_zpow]
    push_cast
    ring
  have hm : Measurable fun A : Curve => ENNReal.ofReal (((boxApprox (dim γ) A (dyadicSquare n j k) (r + δ)).toReal -
      (boxApprox (dim γ) A (dyadicSquare n j k) r).toReal) ^ 2) :=
    (((measurable_boxApprox _ (measurableSet_dyadicSquare n j k) _).ennreal_toReal.sub
      (measurable_boxApprox _ (measurableSet_dyadicSquare n j k) _).ennreal_toReal).pow_const 2).ennreal_ofReal
  have hm0 : Measurable fun A : Curve =>
      ENNReal.ofReal (((boxApprox (dim γ) A (dyadicSquare 0 j k) (r - n * Real.log 2 + δ)).toReal -
      (boxApprox (dim γ) A (dyadicSquare 0 j k) (r - n * Real.log 2)).toReal) ^ 2) :=
    (((measurable_boxApprox _ (measurableSet_dyadicSquare 0 j k) _).ennreal_toReal.sub
      (measurable_boxApprox _ (measurableSet_dyadicSquare 0 j k) _).ennreal_toReal).pow_const 2).ennreal_ofReal
  unfold stepSq
  conv_lhs => rw [← adjLaw_dilation hγ ha]
  rw [lintegral_map hm (measurable_dil ha), ← lintegral_const_mul _ hm0]
  refine lintegral_congr fun A => ?_
  have e : ∀ t : ℝ, boxApprox (dim γ) (A.map (dilation ((2 : ℝ) ^ (-n)))) (dyadicSquare n j k) t =
      ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ dim γ) * boxApprox (dim γ) A (dyadicSquare 0 j k) (t - n * Real.log 2) := by
    intro t
    rw [dyadicSquare_smul n j k, boxApprox_dilation _ _ _ ha, hlog, ← sub_eq_add_neg]
  rw [e, e, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_sub, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), pow_scale,
    show r + δ - n * Real.log 2 = r - n * Real.log 2 + δ by ring]

/-- The second moments on the squares of side one, with one constant. -/
private theorem unitMoment {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h4 : SquareStep γ)
    (h5 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, BoxLimits (dim γ) A) : ∃ C : ℝ≥0, ∀ (j : ℤ) (k : ℕ), 0 < k →
      ∫⁻ A, boxLim (dim γ) A (dyadicSquare 0 j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤ C := by
  have := isProbabilityMeasure_adjLaw hγ
  obtain ⟨C, β, hβ, hC⟩ := h4
  set μ := adjLaw (γ ^ 2) 0 0 with hμ
  let ρ : ℝ := Real.exp (-β / 40)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  let B : ℝ≥0∞ := 1 + ENNReal.ofReal √|C| * (1 - ENNReal.ofReal ρ)⁻¹
  have hB : B ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 ?_)⟩
    exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 hρ1)).ne'
  have hBsq : ((B ^ 2).toNNReal : ℝ≥0∞) = B ^ 2 := ENNReal.coe_toNNReal (ENNReal.pow_ne_top hB)
  refine ⟨(B ^ 2).toNNReal, fun j k hk => ?_⟩
  rw [hBsq]
  set S := dyadicSquare 0 j k with hSdef
  have hS : MeasurableSet S := measurableSet_dyadicSquare 0 j k
  have hS1 : volume S = 1 := volume_dyadicSquare_zero j k
  have hSt : volume S ≠ ∞ := by rw [hS1]; exact ENNReal.one_ne_top
  let X : ℕ → Curve → ℝ := fun m A => (boxApprox (dim γ) A S (m * (1 / 20))).toReal
  have hXm : ∀ m, Measurable (X m) := fun m => (measurable_boxApprox _ hS _).ennreal_toReal
  have hN : ∀ f : Curve → ℝ, eLpNorm f 2 μ = (∫⁻ A, ENNReal.ofReal (f A ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
    intro f
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    norm_num only [ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun A => ?_
    rw [Real.enorm_eq_ofReal_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    exact_mod_cast ENNReal.rpow_natCast _ 2
  have h0 : eLpNorm (X 0) 2 μ ≤ 1 := by
    rw [hN]
    refine ENNReal.rpow_le_one ?_ (by norm_num)
    calc ∫⁻ A, ENNReal.ofReal (X 0 A ^ 2) ∂μ ≤ ∫⁻ _, 1 ∂μ := by
          refine lintegral_mono fun A => ENNReal.ofReal_le_one.2 (pow_le_one₀ ENNReal.toReal_nonneg ?_)
          refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
          simp only [boxApprox, Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
          exact (measure_mono inter_subset_left).trans hS1.le
      _ = 1 := by simp
  have hstep : ∀ m : ℕ, eLpNorm (X (m + 1) - X m) 2 μ ≤ ENNReal.ofReal √|C| * ENNReal.ofReal ρ ^ m := by
    intro m
    rw [hN]
    have h := hC j k hk (1 / 20) ⟨by norm_num, by norm_num⟩ (m * (1 / 20)) (by positivity)
    have e : ∫⁻ A, ENNReal.ofReal ((X (m + 1) - X m) A ^ 2) ∂μ = stepSq γ S (1 / 20) (m * (1 / 20)) := by
      unfold stepSq
      refine lintegral_congr fun A => ?_
      simp only [X, Pi.sub_apply]
      rw [show ((m + 1 : ℕ) : ℝ) * (1 / 20) = m * (1 / 20) + 1 / 20 by push_cast; ring]
    have hexp : Real.exp (-β * (m * (1 / 20))) = (ρ ^ m) ^ 2 := by
      simp only [ρ]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [e]
    calc stepSq γ S (1 / 20) (m * (1 / 20)) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal ((√|C| * ρ ^ m) ^ 2) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow (h.trans (ENNReal.ofReal_le_ofReal ?_)) (by norm_num)
          rw [mul_pow, Real.sq_sqrt (abs_nonneg C), hexp]
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = ENNReal.ofReal √|C| * ENNReal.ofReal ρ ^ m := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ0.le]
  have hsum : ∀ m : ℕ, eLpNorm (X m) 2 μ ≤ 1 + ∑ i ∈ Finset.range m, ENNReal.ofReal √|C| * ENNReal.ofReal ρ ^ i := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      have e : X (m + 1) = X m + (X (m + 1) - X m) := by abel
      rw [e, Finset.sum_range_succ, ← add_assoc]
      exact (eLpNorm_add_le (hXm m).aestronglyMeasurable ((hXm (m + 1)).sub (hXm m)).aestronglyMeasurable
        one_le_two).trans (add_le_add ih (hstep m))
  have hbound : ∀ m : ℕ, eLpNorm (X m) 2 μ ≤ B := fun m => by
    refine (hsum m).trans (add_le_add le_rfl ((ENNReal.sum_le_tsum _).trans ?_))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsecond : ∀ m : ℕ, ∫⁻ A, boxApprox (dim γ) A S (m * (1 / 20)) ^ 2 ∂μ ≤ B ^ 2 := fun m => by
    have h := hbound m
    rw [hN] at h
    have e : ∫⁻ A, boxApprox (dim γ) A S (m * (1 / 20)) ^ 2 ∂μ = ∫⁻ A, ENNReal.ofReal (X m A ^ 2) ∂μ := by
      refine lintegral_congr fun A => ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (boxApprox_ne_top _ _ hSt _)]
    rw [e]
    calc ∫⁻ A, ENNReal.ofReal (X m A ^ 2) ∂μ = ((∫⁻ A, ENNReal.ofReal (X m A ^ 2) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
      _ ≤ B ^ 2 := by gcongr
  have ht : Tendsto (fun m : ℕ => (m : ℝ) * (1 / 20)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)
  calc ∫⁻ A, boxLim (dim γ) A S ^ 2 ∂μ
      = ∫⁻ A, liminf (fun m : ℕ => boxApprox (dim γ) A S (m * (1 / 20)) ^ 2) atTop ∂μ := by
        refine lintegral_congr_ae (h5.mono fun A hA => ?_)
        exact (((ENNReal.continuous_pow 2).tendsto _).comp ((hA.conv 0 j k hk).comp ht)).liminf_eq.symm
    _ ≤ liminf (fun m : ℕ => ∫⁻ A, boxApprox (dim γ) A S (m * (1 / 20)) ^ 2 ∂μ) atTop :=
        lintegral_liminf_le fun m => (measurable_boxApprox _ hS _).pow_const 2
    _ ≤ B ^ 2 := liminf_le_of_frequently_le' (Eventually.of_forall hsecond).frequently

/-- **Second moments on squares**, without the factor `G`. -/
theorem squareMoment {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h4 : SquareStep γ)
    (h5 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, BoxLimits (dim γ) A) : SquareMoment γ := by
  obtain ⟨C, hC⟩ := unitMoment hγ h4 h5
  refine ⟨C, fun n j k hk => ?_⟩
  have ha : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
  calc ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0
      = ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ^ 2
          ∂(adjLaw (γ ^ 2) 0 0).map fun A => A.map (dilation ((2 : ℝ) ^ (-n))) := by rw [adjLaw_dilation hγ ha]
    _ ≤ ∫⁻ A, boxLim (dim γ) (A.map (dilation ((2 : ℝ) ^ (-n)))) (dyadicSquare n j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0 :=
        lintegral_map_le _ (measurable_dil ha).aemeasurable
    _ = ∫⁻ A, ENNReal.ofReal ((2 : ℝ) ^ (-(2 * dim γ) * (n : ℝ))) * boxLim (dim γ) A (dyadicSquare 0 j k) ^ 2
          ∂adjLaw (γ ^ 2) 0 0 := by
        refine lintegral_congr fun A => ?_
        rw [dyadicSquare_smul n j k, boxLim_dilation _ _ _ ha, mul_pow, pow_scale]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-(2 * dim γ) * (n : ℝ))) *
          ∫⁻ A, boxLim (dim γ) A (dyadicSquare 0 j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (-(2 * dim γ) * (n : ℝ))) := by
        rw [mul_comm]
        gcongr
        exact hC j k hk

/-! ## No atoms -/

/-- The upper limit along the integers; it is measurable, and `boxLim` is at most a constant times it. -/
private def natLim (d : ℝ) (A : Curve) (S : Set ℂ) : ℝ≥0∞ := limsup (fun m : ℕ => boxApprox d A S m) atTop

private theorem measurable_natLim (d : ℝ) {S : Set ℂ} (hS : MeasurableSet S) : Measurable fun A => natLim d A S :=
  Measurable.limsup fun m : ℕ => measurable_boxApprox d hS m

private theorem natLim_le (d : ℝ) (A : Curve) (S : Set ℂ) : natLim d A S ≤ boxLim d A S := by
  unfold natLim boxLim
  change limsup (boxApprox d A S ∘ fun m : ℕ => (m : ℝ)) atTop ≤ _
  rw [limsup_comp]
  exact limsup_le_limsup_of_le tendsto_natCast_atTop_atTop

private theorem boxLim_le {d : ℝ} (hd : d ≤ 2) (A : Curve) (S : Set ℂ) :
    boxLim d A S ≤ ENNReal.ofReal (Real.exp (2 - d)) * natLim d A S := by
  unfold natLim boxLim
  rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  calc limsup (boxApprox d A S) atTop
      ≤ limsup ((fun m : ℕ => ENNReal.ofReal (Real.exp (2 - d)) * boxApprox d A S m) ∘ fun r : ℝ => ⌊r⌋₊) atTop := by
        refine limsup_le_limsup ((eventually_ge_atTop (0 : ℝ)).mono fun r hr => ?_)
        have h1 : ((⌊r⌋₊ : ℕ) : ℝ) ≤ r := Nat.floor_le hr
        have h2 : r < (⌊r⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one r
        simp only [Function.comp_apply, boxApprox]
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine mul_le_mul' (measure_mono (inter_subset_inter_right _ fun z hz => ?_)) (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 ?_))
        · exact le_trans (show Metric.infDist z A.finiteTrace ≤ Real.exp (-r) from hz) (Real.exp_le_exp.2 (neg_le_neg h1))
        · nlinarith
    _ ≤ limsup (fun m : ℕ => ENNReal.ofReal (Real.exp (2 - d)) * boxApprox d A S m) atTop := by
        rw [limsup_comp]
        exact limsup_le_limsup_of_le tendsto_nat_floor_atTop

/-- The indices of the squares of level `n` which can meet the box `[-N,N] × (0,N]`. -/
private def idx (N n : ℕ) : Finset (ℤ × ℕ) :=
  Finset.Icc (-((N * 2 ^ n : ℕ) : ℤ)) ((N * 2 ^ n : ℕ) : ℤ) ×ˢ Finset.Icc 1 (N * 2 ^ n)

private theorem card_idx (N n : ℕ) : (idx N n).card ≤ 3 * N ^ 2 * 4 ^ n := by
  have h4 : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [idx, Finset.card_product, Int.card_Icc, Nat.card_Icc, h4]
  rw [show 3 * N ^ 2 * (2 ^ n * 2 ^ n) = 3 * (N * 2 ^ n) ^ 2 by ring]
  generalize N * 2 ^ n = L
  have e : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
  rw [e, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos L with h | h
  · simp [h]
  · nlinarith

/-- The sum of the squared limits along the integers over the squares of level `n` of the box. -/
private def levelSum (d : ℝ) (N n : ℕ) (A : Curve) : ℝ≥0∞ := ∑ p ∈ idx N n, natLim d A (dyadicSquare n p.1 p.2) ^ 2

private theorem measurable_levelSum (d : ℝ) (N n : ℕ) : Measurable (levelSum d N n) :=
  Finset.measurable_fun_sum _ fun _ _ => (measurable_natLim d (measurableSet_dyadicSquare _ _ _)).pow_const 2

private theorem four_pow_mul (d : ℝ) (n : ℕ) :
    (4 : ℝ) ^ n * (2 : ℝ) ^ (-(2 * d) * ((n : ℤ) : ℝ)) = ((2 : ℝ) ^ (2 - 2 * d)) ^ n := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

/-- The mean of the level sum decays geometrically. -/
private theorem lintegral_levelSum {d : ℝ} {μ : Measure Curve} {C : ℝ≥0}
    (hC : ∀ (n j : ℤ) (k : ℕ), 0 < k → ∫⁻ A, boxLim d A (dyadicSquare n j k) ^ 2 ∂μ ≤
      C * ENNReal.ofReal ((2 : ℝ) ^ (-(2 * d) * (n : ℝ)))) (N n : ℕ) :
    ∫⁻ A, levelSum d N n A ∂μ ≤ ENNReal.ofReal (3 * (N : ℝ) ^ 2) * C * ENNReal.ofReal ((2 : ℝ) ^ (2 - 2 * d)) ^ n := by
  unfold levelSum
  rw [lintegral_finsetSum _ fun _ _ => (measurable_natLim d (measurableSet_dyadicSquare _ _ _)).pow_const 2]
  calc ∑ p ∈ idx N n, ∫⁻ A, natLim d A (dyadicSquare n p.1 p.2) ^ 2 ∂μ
      ≤ ∑ _p ∈ idx N n, C * ENNReal.ofReal ((2 : ℝ) ^ (-(2 * d) * ((n : ℤ) : ℝ))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : 0 < p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
        refine le_trans (lintegral_mono fun A => ?_) (hC n p.1 p.2 hp2)
        exact pow_le_pow_left' (natLim_le _ _ _) 2
    _ = ((idx N n).card : ℝ≥0∞) * (C * ENNReal.ofReal ((2 : ℝ) ^ (-(2 * d) * ((n : ℤ) : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (3 * (N : ℝ) ^ 2 * 4 ^ n) * (C * ENNReal.ofReal ((2 : ℝ) ^ (-(2 * d) * ((n : ℤ) : ℝ)))) := by
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast card_idx N n)
    _ = ENNReal.ofReal (3 * (N : ℝ) ^ 2) * C * ENNReal.ofReal ((2 : ℝ) ^ (2 - 2 * d)) ^ n := by
        rw [← ENNReal.ofReal_pow (by positivity), ← four_pow_mul, ENNReal.ofReal_mul (p := 3 * (N : ℝ) ^ 2) (by positivity),
          ENNReal.ofReal_mul (p := (4 : ℝ) ^ n) (by positivity)]
        ring

/-- As `d > 1`, almost surely the level sums tend to zero. -/
private theorem ae_levelSum {d : ℝ} (hd : 1 < d) {μ : Measure Curve} {C : ℝ≥0}
    (hC : ∀ (n j : ℤ) (k : ℕ), 0 < k → ∫⁻ A, boxLim d A (dyadicSquare n j k) ^ 2 ∂μ ≤
      C * ENNReal.ofReal ((2 : ℝ) ^ (-(2 * d) * (n : ℝ)))) (N : ℕ) :
    ∀ᵐ A ∂μ, Tendsto (fun n => levelSum d N n A) atTop (𝓝 0) := by
  have hq1 : (2 : ℝ) ^ (2 - 2 * d) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hfin : ∫⁻ A, ∑' n, levelSum d N n A ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurable_levelSum d N n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (lintegral_levelSum hC N))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) (ENNReal.inv_ne_top.2 ?_)
    exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 hq1)).ne'
  have hm : AEMeasurable (fun A => ∑' n, levelSum d N n A) μ :=
    AEMeasurable.tsum fun n => (measurable_levelSum d N n).aemeasurable
  filter_upwards [ae_lt_top' hm hfin] with A hA
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hA.ne

private theorem le_sum_of_mem {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) {a : ι} (h : a ∈ s) : g a ≤ ∑ p ∈ s, g p :=
  Finset.single_le_sum (fun _ _ => by simp) h

/-- One square of the box is bounded by the level sum. -/
private theorem boxLim_le_levelSum {d : ℝ} (hd : d ≤ 2) (A : Curve) {N n : ℕ} {j : ℤ} {k : ℕ} (hj : (j, k) ∈ idx N n) :
    boxLim d A (dyadicSquare n j k) ≤ ENNReal.ofReal (Real.exp (2 - d)) * levelSum d N n A ^ (1 / 2 : ℝ) := by
  refine (boxLim_le hd A _).trans (mul_le_mul' le_rfl ?_)
  have h1 : natLim d A (dyadicSquare n j k) ^ 2 ≤ levelSum d N n A := by
    unfold levelSum
    have h := le_sum_of_mem (a := (j, k)) (idx N n) (fun p : ℤ × ℕ => natLim d A (dyadicSquare n p.1 p.2) ^ 2) hj
    exact h
  calc natLim d A (dyadicSquare n j k) = (natLim d A (dyadicSquare n j k) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ levelSum d N n A ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)

/-- A square of level `n` above the axis which lies in the disc of radius `N` has its index in the list. -/
private theorem mem_idx {K : Set ℂ} {N n : ℕ} (hN : ∀ z ∈ K, ‖z‖ ≤ N) {j : ℤ} {k : ℕ} (hk : 0 < k)
    (hsub : dyadicSquare n j k ⊆ K) : (j, k) ∈ idx N n := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hz : (⟨(j : ℝ) * (2 : ℝ) ^ (-(n : ℤ)), (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))⟩ : ℂ) ∈ dyadicSquare n j k := by
    have h : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    refine ⟨⟨le_rfl, ?_⟩, le_rfl, ?_⟩ <;> dsimp only <;> nlinarith
  have hzR := hN _ (hsub hz)
  have hre := (Complex.abs_re_le_norm _).trans hzR
  have him := (Complex.abs_im_le_norm _).trans hzR
  simp only [zpow_neg, zpow_natCast, ← div_eq_mul_inv, abs_div, abs_of_pos h2n, div_le_iff₀ h2n, Nat.abs_cast] at hre him
  rw [idx, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  rw [abs_le] at hre
  refine ⟨⟨?_, ?_⟩, hk, by exact_mod_cast him⟩
  · exact_mod_cast hre.1
  · exact_mod_cast hre.2

/-- **No atoms**, from these second moments alone. -/
theorem ae_smallBoxes {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h2 : SquareMoment γ) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, SmallBoxes (dim γ) A := by
  obtain ⟨C, hC⟩ := h2
  obtain ⟨hd1, hd2⟩ := dim_mem hγ
  filter_upwards [ae_all_iff.2 fun N => ae_levelSum hd1 hC N] with A hA K hK _
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (2 - dim γ)) * levelSum (dim γ) N n A ^ (1 / 2 : ℝ)) atTop
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (2 - dim γ)))
      (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp (hA N)) (Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => by simp) fun n => ?_
  refine iSup_le fun j => iSup_le fun k => iSup_le fun hk => iSup_le fun hsub => ?_
  exact boxLim_le_levelSum (by linarith) A (mem_idx (fun z hz => (hR z hz).trans hN) hk hsub)

end MoT.N23
