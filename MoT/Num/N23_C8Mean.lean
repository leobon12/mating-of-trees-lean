import MoT.Num.N23_C9
import IGBlueprint.Lib.N3_2Joint

/-! # The mean of the limit on a square is positive

The mean of the scaled area at the scale `r` is bounded below by the lower one-point bound (Tonelli). By `StepBound`
the steps from `r` to `r + 1/20` have summable first moments. If the limit had mean zero, the scaled area at `r` would
be at most the sum of all later steps, whose mean tends to zero. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23.C8

theorem measurableSet_dyadicSquare (n j : ℤ) (k : ℕ) : MeasurableSet (dyadicSquare n j k) :=
  (Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ico)

private theorem two_zpow_pos (n : ℤ) : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos two_pos _

theorem volume_dyadicSquare_pos (n j : ℤ) (k : ℕ) : 0 < volume (dyadicSquare n j k) := by
  have h2 := two_zpow_pos n
  let U : Set ℂ := Complex.re ⁻¹' Ioo ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ∩
    Complex.im ⁻¹' Ioo ((k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n))
  have hU : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hne : U.Nonempty := ⟨⟨((j : ℝ) + 1 / 2) * (2 : ℝ) ^ (-n), ((k : ℝ) + 1 / 2) * (2 : ℝ) ^ (-n)⟩,
    ⟨by constructor <;> simp only <;> nlinarith, by constructor <;> simp only <;> nlinarith⟩⟩
  exact (hU.measure_pos volume hne).trans_le (measure_mono fun z hz =>
    ⟨Ioo_subset_Ico_self hz.1, Ioo_subset_Ico_self hz.2⟩)

theorem isBounded_dyadicSquare (n j : ℤ) (k : ℕ) : Bornology.IsBounded (dyadicSquare n j k) := by
  have h : dyadicSquare n j k ⊆ Icc ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ×ℂ
      Icc ((k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n)) := fun z hz =>
    ⟨Ico_subset_Icc_self hz.1, Ico_subset_Icc_self hz.2⟩
  exact (isCompact_Icc.reProdIm isCompact_Icc).isBounded.subset h

theorem boxApprox_ne_top (d : ℝ) (A : Curve) (n j : ℤ) (k : ℕ) (r : ℝ) : boxApprox d A (dyadicSquare n j k) r ≠ ∞ :=
  ENNReal.mul_ne_top ((measure_mono inter_subset_left).trans_lt (isBounded_dyadicSquare n j k).measure_lt_top).ne
    ENNReal.ofReal_ne_top

private theorem measurableSet_near (e : ℝ) : MeasurableSet {p : Curve × ℂ | Metric.infDist p.2 p.1.finiteTrace ≤ e} :=
  measurable_infDist_trace measurableSet_Iic

private theorem boxApprox_eq (d : ℝ) (A : Curve) (n j : ℤ) (k : ℕ) (r : ℝ) : boxApprox d A (dyadicSquare n j k) r =
    (volume.restrict (dyadicSquare n j k))
      (Prod.mk A ⁻¹' {p : Curve × ℂ | Metric.infDist p.2 p.1.finiteTrace ≤ Real.exp (-r)}) *
      ENNReal.ofReal (Real.exp ((2 - d) * r)) := by
  rw [Measure.restrict_apply' (measurableSet_dyadicSquare n j k), inter_comm]
  rfl

theorem measurable_boxApprox (d : ℝ) (n j : ℤ) (k : ℕ) (r : ℝ) :
    Measurable fun A : Curve => boxApprox d A (dyadicSquare n j k) r := by
  have := isBounded_dyadicSquare n j k
  have hf : IsFiniteMeasure (volume.restrict (dyadicSquare n j k)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact this.measure_lt_top⟩
  simp only [boxApprox_eq]
  exact (measurable_measure_prodMk_left (measurableSet_near _)).mul_const _

theorem green_pos {γ : ℝ} {z : ℂ} (hz : 0 < z.im) : 0 < green γ z := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 fun h => by simp [h] at hz
  unfold green
  positivity

theorem measurable_green (γ : ℝ) : Measurable (green γ) := by
  unfold green
  fun_prop

/-- The mean scaled area has a positive lower bound at all small scales. -/
private theorem mean_lower {γ : ℝ} (h1 : OnePoint γ) [IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0)] (n j : ℤ) (k : ℕ)
    (hk : 0 < k) : ∃ a : ℝ≥0∞, 0 < a ∧ ∃ R : ℝ, ∀ r, R ≤ r →
      a ≤ ∫⁻ A, boxApprox (dim γ) A (dyadicSquare n j k) r ∂adjLaw (γ ^ 2) 0 0 := by
  obtain ⟨c, C, hc, -, h⟩ := h1
  set S := dyadicSquare n j k with hS
  have hSm : MeasurableSet S := measurableSet_dyadicSquare n j k
  have hy : 0 < (k : ℝ) * (2 : ℝ) ^ (-n) := mul_pos (Nat.cast_pos.2 hk) (two_zpow_pos n)
  have him : ∀ z ∈ S, (k : ℝ) * (2 : ℝ) ^ (-n) ≤ z.im := fun z hz => hz.2.1
  refine ⟨∫⁻ z in S, ENNReal.ofReal (c * green γ z), ?_, ?_⟩
  · rw [setLIntegral_pos_iff ((measurable_green γ).const_mul c).ennreal_ofReal]
    have e : Function.support (fun z => ENNReal.ofReal (c * green γ z)) ∩ S = S := by
      refine inter_eq_right.2 fun z hz => ?_
      have : 0 < c * green γ z := mul_pos hc (green_pos (hy.trans_le (him z hz)))
      exact (ENNReal.ofReal_pos.2 this).ne'
    rw [e]
    exact volume_dyadicSquare_pos n j k
  · have ht : Tendsto (fun r : ℝ => Real.exp (-r)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hy)))
    refine ⟨R, fun r hr => ?_⟩
    simp only [hS, boxApprox_eq]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← Measure.prod_apply (measurableSet_near _), Measure.prod_apply_symm (measurableSet_near _), ← hS,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hSm fun z hz => ?_
    have hz0 := him z hz
    have hb := (h z (hy.trans_le hz0) (Real.exp (-r)) (Real.exp_pos _) ((hR r hr).trans_le (by linarith))).1
    refine le_trans (le_of_eq ?_) (mul_le_mul' hb le_rfl)
    have hg := (green_pos (γ := γ) (hy.trans_le hz0)).le
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc.le hg) (Real.rpow_nonneg (Real.exp_pos _).le _)),
      ← Real.exp_mul, mul_assoc (c * green γ z), ← Real.exp_add]
    rw [show -r * (2 - dim γ) + (2 - dim γ) * r = 0 by ring, Real.exp_zero, mul_one]

/-- The first moment of one step. -/
private theorem step_one {μ : Measure Curve} [IsProbabilityMeasure μ] {f : Curve → ℝ} {C b : ℝ}
    (h : ∫⁻ A, ENNReal.ofReal (f A ^ 2) ∂μ ≤ ENNReal.ofReal (C * Real.exp (-b))) :
    ∫⁻ A, ENNReal.ofReal |f A| ∂μ ≤ ENNReal.ofReal ((1 + |C|) * Real.exp (-(b / 2))) := by
  set η := Real.exp (-(b / 2)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hsq : η * η = Real.exp (-b) := by rw [hη, ← Real.exp_add]; congr 1; ring
  have hp : ∀ x : ℝ, |x| ≤ η + η⁻¹ * x ^ 2 := fun x => by
    have h1 : 0 ≤ (|x| - η) ^ 2 + |x| * η := by positivity
    have h2 : |x| * η ≤ η * η + x ^ 2 := by nlinarith [sq_abs x]
    have h3 : |x| = η⁻¹ * (|x| * η) := by field_simp
    rw [h3]
    calc η⁻¹ * (|x| * η) ≤ η⁻¹ * (η * η + x ^ 2) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hη0.le)
      _ = η + η⁻¹ * x ^ 2 := by field_simp
  calc ∫⁻ A, ENNReal.ofReal |f A| ∂μ
      ≤ ∫⁻ A, (ENNReal.ofReal η + ENNReal.ofReal η⁻¹ * ENNReal.ofReal (f A ^ 2)) ∂μ := lintegral_mono fun A => by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη0.le), ← ENNReal.ofReal_add hη0.le (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hp _)
    _ = ENNReal.ofReal η + ENNReal.ofReal η⁻¹ * ∫⁻ A, ENNReal.ofReal (f A ^ 2) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η⁻¹ * ENNReal.ofReal (|C| * Real.exp (-b)) := by
        gcongr
        exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))
    _ = ENNReal.ofReal ((1 + |C|) * η) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη0.le), ← ENNReal.ofReal_add hη0.le (by positivity), ← hsq]
        congr 1
        field_simp

/-- **The mean on every square is positive.** -/
theorem mean_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h1 : OnePoint γ) (h4 : StepBound γ)
    (h5 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, BoxLimits (dim γ) A) (n j : ℤ) (k : ℕ) (hk : 0 < k) :
    0 < ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ∂adjLaw (γ ^ 2) 0 0 := by
  have hP : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := Lib.N3_2.prob_adj (pow_pos hγ.1 2) _ _
  set μ := adjLaw (γ ^ 2) 0 0 with hμ
  set S := dyadicSquare n j k with hS
  obtain ⟨a, ha, R₁, hR₁⟩ := mean_lower h1 n j k hk
  obtain ⟨C, β, r₀, hβ, hstep⟩ := h4 n j k hk (1 / 20) (by norm_num)
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff (measurable_boxLim _ n j k)] at h0
  set R := max R₁ r₀ with hR
  let r : ℕ → ℝ := fun i => R + i * (1 / 20)
  have hrR : ∀ i, R ≤ r i := fun i => le_add_of_nonneg_right (by positivity)
  have hrs : ∀ i, r (i + 1) = r i + 1 / 20 := fun i => by simp only [r]; push_cast; ring
  have hrt : Tendsto r atTop atTop := tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num))
  let y : ℕ → Curve → ℝ := fun i A => (boxApprox (dim γ) A S (r i)).toReal
  have hym : ∀ i, Measurable (y i) := fun i => (measurable_boxApprox _ n j k _).ennreal_toReal
  let g : ℕ → ℝ := fun i => (1 + |C|) * Real.exp (-(β * r i / 2))
  have hg : Summable g := by
    have h2 : g = fun i : ℕ => ((1 + |C|) * Real.exp (-(β * R / 2))) * Real.exp (-(β / 40)) ^ i := by
      funext i
      simp only [g, r]
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [h2]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le (lt_of_lt_of_eq (Real.exp_lt_exp.2 (by linarith)) Real.exp_zero)).mul_left _
  have hs1 : ∀ i, ∫⁻ A, edist (y i A) (y (i + 1) A) ∂μ ≤ ENNReal.ofReal (g i) := fun i => by
    have h2 := hstep (r i) ((le_max_right _ _).trans (hrR i))
    unfold stepSq at h2
    rw [← hrs, neg_mul] at h2
    refine le_trans (le_of_eq (lintegral_congr fun A => ?_)) (step_one h2)
    rw [edist_comm, edist_dist, Real.dist_eq]
  have hlim : ∀ᵐ A ∂μ, Tendsto (fun i => y i A) atTop (𝓝 0) := by
    filter_upwards [h5, h0] with A hA hA0
    have h2 := (hA.conv n j k hk).comp hrt
    rw [show boxLim (dim γ) A (dyadicSquare n j k) = 0 from hA0] at h2
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  have hN : ∀ N, a ≤ ∑' i, ENNReal.ofReal (g (i + N)) := fun N => by
    calc a ≤ ∫⁻ A, boxApprox (dim γ) A S (r N) ∂μ := hR₁ _ ((le_max_left _ _).trans (hrR N))
      _ ≤ ∫⁻ A, ∑' i, edist (y (i + N) A) (y (i + N + 1) A) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hlim] with A hA
          have h2 := edist_le_tsum_of_edist_le_of_tendsto₀ (f := fun i => y (i + N) A)
            (fun i => edist (y (i + N) A) (y (i + N + 1) A))
            (fun i => by rw [show i.succ + N = i + N + 1 by omega]) ((tendsto_add_atTop_iff_nat N).2 hA)
          refine le_trans (le_of_eq ?_) h2
          simp only [zero_add, y]
          rw [edist_dist, Real.dist_0_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (boxApprox_ne_top _ _ _ _ _ _)]
      _ = ∑' i, ∫⁻ A, edist (y (i + N) A) (y (i + N + 1) A) ∂μ :=
          lintegral_tsum fun i => ((hym _).edist (hym _)).aemeasurable
      _ ≤ ∑' i, ENNReal.ofReal (g (i + N)) := ENNReal.tsum_le_tsum fun i => hs1 _
  have h3 : a ≤ 0 := ge_of_tendsto' (ENNReal.tendsto_sum_nat_add _ hg.tsum_ofReal_ne_top) hN
  exact absurd (ha.trans_le h3) (lt_irrefl _)

end MoT.N23.C8

#print axioms MoT.N23.C8.mean_pos
