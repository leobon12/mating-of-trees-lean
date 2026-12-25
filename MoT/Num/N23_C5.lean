import MoT.Num.N23_C9
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.StageLaw

/-! # The limits on the dyadic squares exist

Lawler and Rezaei, arXiv 1211.4146, Section 3.2. Along the multiples of `δ = 2^{-m}`, `m ≥ 4`, the steps of the scaled area are
summable in mean by `StepBound`, so the limit exists; the set near the curve is monotone in `r`, so between two multiples the
scaled area changes at most by the factor `e^{(2-d)δ}`; there are countably many squares and values of `m`. The areas add
exactly at every scale, which gives the children. The strips use the upper one-point bound on closed neighbourhoods of the
boundary of the square, the lemma of Fatou and monotonicity. For `off` the closure of the square is compact and the curve
without its point at infinity is closed in the plane. The integrals need `measurable_infDist_trace` (`N23_C9`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

namespace Squares

theorem mem_sq {n j : ℤ} {k : ℕ} {z : ℂ} : z ∈ dyadicSquare n j k ↔
    ((j : ℝ) * (2 : ℝ) ^ (-n) ≤ z.re ∧ z.re < ((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ∧
      ((k : ℝ) * (2 : ℝ) ^ (-n) ≤ z.im ∧ z.im < ((k : ℝ) + 1) * (2 : ℝ) ^ (-n)) := Iff.rfl

theorem measurableSet_sq (n j : ℤ) (k : ℕ) : MeasurableSet (dyadicSquare n j k) :=
  (Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ico)

theorem convex_sq (n j : ℤ) (k : ℕ) : Convex ℝ (dyadicSquare n j k) :=
  ((convex_Ico _ _).linear_preimage Complex.reLm).inter ((convex_Ico _ _).linear_preimage Complex.imLm)

theorem closure_sq {n j : ℤ} {k : ℕ} {z : ℂ} (hz : z ∈ closure (dyadicSquare n j k)) :
    ((j : ℝ) * (2 : ℝ) ^ (-n) ≤ z.re ∧ z.re ≤ ((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ∧
      ((k : ℝ) * (2 : ℝ) ^ (-n) ≤ z.im ∧ z.im ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-n)) := by
  have h : IsClosed (Complex.re ⁻¹' Icc ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ∩
      Complex.im ⁻¹' Icc ((k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n))) :=
    (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
  exact closure_minimal (t := Complex.re ⁻¹' Icc ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ∩
      Complex.im ⁻¹' Icc ((k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n)))
    (fun w hw => ⟨Ico_subset_Icc_self hw.1, Ico_subset_Icc_self hw.2⟩) h hz

theorem isBounded_sq (n j : ℤ) (k : ℕ) : Bornology.IsBounded (dyadicSquare n j k) := by
  have ht : 0 < (2 : ℝ) ^ (-n) := zpow_pos two_pos _
  refine isBounded_iff_forall_norm_le.2 ⟨(|(j : ℝ)| + 1) * (2 : ℝ) ^ (-n) + ((k : ℝ) + 1) * (2 : ℝ) ^ (-n), fun z hz => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_sq.1 hz
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, h4.le⟩))
  · nlinarith [neg_abs_le (j : ℝ), abs_nonneg (j : ℝ)]
  · nlinarith [le_abs_self (j : ℝ)]
  · have : 0 ≤ (k : ℝ) * (2 : ℝ) ^ (-n) := mul_nonneg (Nat.cast_nonneg _) ht.le
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem isCompact_closure_sq (n j : ℤ) (k : ℕ) : IsCompact (closure (dyadicSquare n j k)) :=
  (isBounded_sq n j k).isCompact_closure

theorem index_sq {n j : ℤ} {k : ℕ} {z : ℂ} (hz : z ∈ dyadicSquare n j k) :
    ⌊z.re / (2 : ℝ) ^ (-n)⌋ = j ∧ ⌊z.im / (2 : ℝ) ^ (-n)⌋₊ = k := by
  have ht : 0 < (2 : ℝ) ^ (-n) := zpow_pos two_pos _
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_sq.1 hz
  refine ⟨Int.floor_eq_iff.2 ⟨(le_div_iff₀ ht).2 h1, (div_lt_iff₀ ht).2 h2⟩, ?_⟩
  have h0 : 0 ≤ z.im / (2 : ℝ) ^ (-n) := div_nonneg ((mul_nonneg (Nat.cast_nonneg _) ht.le).trans h3) ht.le
  exact (Nat.floor_eq_iff h0).2 ⟨(le_div_iff₀ ht).2 h3, (div_lt_iff₀ ht).2 h4⟩

theorem disjoint_sq {m : ℤ} {p q : ℤ × ℕ} (h : p ≠ q) :
    Disjoint (dyadicSquare m p.1 p.2) (dyadicSquare m q.1 q.2) := by
  refine Set.disjoint_left.2 fun z hp hq => h (Prod.ext ?_ ?_)
  · exact (index_sq hp).1.symm.trans (index_sq hq).1
  · exact (index_sq hp).2.symm.trans (index_sq hq).2

theorem sq_eq_children (n j : ℤ) (k : ℕ) : dyadicSquare n j k =
    ⋃ p ∈ Finset.range 2 ×ˢ Finset.range 2, dyadicSquare (n + 1) (2 * j + (p.1 : ℕ)) (2 * k + p.2) := by
  have ht : (2 : ℝ) ^ (-n) = 2 * (2 : ℝ) ^ (-(n + 1)) := by
    rw [show -n = 1 + -(n + 1) by ring, zpow_add₀ (two_ne_zero' ℝ), zpow_one]
  have hs : 0 < (2 : ℝ) ^ (-(n + 1)) := zpow_pos two_pos _
  ext z
  simp only [mem_iUnion, Finset.mem_product, Finset.mem_range, exists_prop, Prod.exists]
  rw [mem_sq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rw [ht] at h1 h2 h3 h4
    have ha : ∃ a : ℕ, a < 2 ∧ (((2 * j + (a : ℕ) : ℤ)) : ℝ) * (2 : ℝ) ^ (-(n + 1)) ≤ z.re ∧
        z.re < ((((2 * j + (a : ℕ) : ℤ)) : ℝ) + 1) * (2 : ℝ) ^ (-(n + 1)) := by
      by_cases h : z.re < (2 * (j : ℝ) + 1) * (2 : ℝ) ^ (-(n + 1))
      · refine ⟨0, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
      · refine ⟨1, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
    have hb : ∃ b : ℕ, b < 2 ∧ ((2 * k + b : ℕ) : ℝ) * (2 : ℝ) ^ (-(n + 1)) ≤ z.im ∧
        z.im < (((2 * k + b : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (-(n + 1)) := by
      by_cases h : z.im < (2 * (k : ℝ) + 1) * (2 : ℝ) ^ (-(n + 1))
      · refine ⟨0, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
      · refine ⟨1, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
    obtain ⟨a, ha2, ha⟩ := ha
    obtain ⟨b, hb2, hb⟩ := hb
    exact ⟨a, b, ⟨ha2, hb2⟩, mem_sq.2 ⟨ha, hb⟩⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_sq.1 h
    push_cast at h1 h2 h3 h4
    have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ha
    have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hb
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    rw [ht]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-! ## The scaled area -/

theorem isClosed_trace (A : Curve) : IsClosed A.finiteTrace :=
  (Lib.N9_8.isClosed_trace A).preimage _root_.OnePoint.continuous_coe

theorem measurableSet_near (A : Curve) (c : ℝ) : MeasurableSet {z : ℂ | Metric.infDist z A.finiteTrace ≤ c} :=
  (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet

theorem measurable_boxApprox (d : ℝ) {S : Set ℂ} (hS : MeasurableSet S) (r : ℝ) :
    Measurable fun A : Curve => boxApprox d A S r := by
  have hE : MeasurableSet {p : Curve × ℂ | p.2 ∈ S ∧ Metric.infDist p.2 p.1.finiteTrace ≤ Real.exp (-r)} :=
    (measurable_snd hS).inter (measurableSet_le measurable_infDist_trace measurable_const)
  exact (measurable_measure_prodMk_left hE).mul_const _

theorem boxApprox_ne_top {d : ℝ} {A : Curve} {S : Set ℂ} {r : ℝ} (hS : Bornology.IsBounded S) :
    boxApprox d A S r ≠ ∞ :=
  ENNReal.mul_ne_top ((measure_mono inter_subset_left).trans_lt hS.measure_lt_top).ne ENNReal.ofReal_ne_top

theorem boxApprox_mono {d : ℝ} {A : Curve} {S T : Set ℂ} (h : S ⊆ T) (r : ℝ) :
    boxApprox d A S r ≤ boxApprox d A T r :=
  mul_le_mul' (measure_mono (inter_subset_inter_left _ h)) le_rfl

theorem boxApprox_step {d : ℝ} {A : Curve} {S : Set ℂ} {r t : ℝ} (h : r ≤ t) :
    boxApprox d A S t ≤ boxApprox d A S r * ENNReal.ofReal (Real.exp ((2 - d) * (t - r))) := by
  unfold boxApprox
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show (2 - d) * r + (2 - d) * (t - r) = (2 - d) * t by ring]
  refine mul_le_mul' (measure_mono (inter_subset_inter_right _ fun z hz => ?_)) le_rfl
  exact le_trans (show Metric.infDist z A.finiteTrace ≤ Real.exp (-t) from hz) (Real.exp_le_exp.2 (neg_le_neg h))

theorem boxApprox_biUnion {ι : Type*} (d : ℝ) (A : Curve) (I : Finset ι) (f : ι → Set ℂ)
    (hf : ∀ i, MeasurableSet (f i)) (hd : (I : Set ι).PairwiseDisjoint f) (r : ℝ) :
    boxApprox d A (⋃ i ∈ I, f i) r = ∑ i ∈ I, boxApprox d A (f i) r := by
  unfold boxApprox
  rw [iUnion₂_inter, measure_biUnion_finset (fun i hi j hj h => (hd hi hj h).mono inter_subset_left inter_subset_left)
    fun i _ => (hf i).inter (measurableSet_near A _), Finset.sum_mul]

/-- A function which grows at most exponentially and converges along the multiples of every `2^{-m}`, `m ≥ 4`, converges. -/
theorem tendsto_of_multiples {X : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ r t : ℝ, r ≤ t → X t ≤ X r * ENNReal.ofReal (Real.exp (c * (t - r))))
    (h : ∀ m : ℕ, ∃ l : ℝ≥0∞, l ≠ ∞ ∧ Tendsto (fun N : ℕ => X (N * (1 / 2) ^ (m + 4))) atTop (𝓝 l)) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ Tendsto X atTop (𝓝 L) := by
  have key : ∀ m : ℕ, limsup X atTop ≠ ∞ ∧
      limsup X atTop ≤ liminf X atTop * ENNReal.ofReal (Real.exp (2 * c * (1 / 2) ^ (m + 4))) := by
    intro m
    obtain ⟨l, hl, ht⟩ := h m
    set δ : ℝ := (1 / 2) ^ (m + 4) with hδ
    have hδ0 : 0 < δ := by positivity
    set E := ENNReal.ofReal (Real.exp (c * δ)) with hE
    have hE0 : E ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hEt : E ≠ ∞ := ENNReal.ofReal_ne_top
    have hfl : Tendsto (fun r : ℝ => ⌊r / δ⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hδ0)
    have hstep : ∀ᶠ r in atTop, X r ≤ X (⌊r / δ⌋₊ * δ) * E ∧ X ((⌊r / δ⌋₊ + 1 : ℕ) * δ) ≤ X r * E := by
      filter_upwards [eventually_ge_atTop 0] with r hr
      have h1 : (⌊r / δ⌋₊ : ℝ) * δ ≤ r := (le_div_iff₀ hδ0).1 (Nat.floor_le (div_nonneg hr hδ0.le))
      have h2 : r ≤ ((⌊r / δ⌋₊ + 1 : ℕ) : ℝ) * δ := by
        push_cast
        exact ((div_lt_iff₀ hδ0).1 (Nat.lt_floor_add_one _)).le
      have h3 : ((⌊r / δ⌋₊ + 1 : ℕ) : ℝ) * δ = ⌊r / δ⌋₊ * δ + δ := by
        push_cast
        ring
      constructor
      · refine (hX _ _ h1).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
        exact mul_le_mul_of_nonneg_left (by linarith) hc
      · refine (hX _ _ h2).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
        exact mul_le_mul_of_nonneg_left (by linarith) hc
    have hup : limsup X atTop ≤ l * E := by
      have h4 : Tendsto (fun r : ℝ => X (⌊r / δ⌋₊ * δ) * E) atTop (𝓝 (l * E)) :=
        ENNReal.Tendsto.mul_const (ht.comp hfl) (Or.inr hEt)
      exact (limsup_le_limsup (hstep.mono fun r h => h.1)).trans h4.limsup_eq.le
    have hlow : l ≤ liminf X atTop * E := by
      have h4 : Tendsto (fun r : ℝ => X ((⌊r / δ⌋₊ + 1 : ℕ) * δ) / E) atTop (𝓝 (l / E)) :=
        ENNReal.Tendsto.div_const (ht.comp ((tendsto_add_atTop_nat 1).comp hfl)) (Or.inr hE0)
      have h5 : l / E ≤ liminf X atTop := by
        rw [← h4.liminf_eq]
        exact liminf_le_liminf (hstep.mono fun r h => ENNReal.div_le_of_le_mul h.2)
      exact (ENNReal.div_le_iff hE0 hEt).1 h5
    refine ⟨(hup.trans_lt (ENNReal.mul_lt_top hl.lt_top hEt.lt_top)).ne, ?_⟩
    calc limsup X atTop ≤ l * E := hup
      _ ≤ liminf X atTop * E * E := mul_le_mul' hlow le_rfl
      _ = liminf X atTop * ENNReal.ofReal (Real.exp (2 * c * δ)) := by
        rw [mul_assoc, hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3
        ring
  refine ⟨limsup X atTop, (key 0).1, tendsto_of_le_liminf_of_limsup_le ?_ le_rfl⟩
  have hlim : Tendsto (fun m : ℕ => liminf X atTop * ENNReal.ofReal (Real.exp (2 * c * (1 / 2) ^ (m + 4)))) atTop
      (𝓝 (liminf X atTop)) := by
    have h0 : Tendsto (fun m : ℕ => 2 * c * (1 / 2 : ℝ) ^ (m + 4)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp
        (tendsto_add_atTop_nat 4)).const_mul (2 * c)
      rwa [mul_zero] at this
    have h1 := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto 0).comp h0)
    rw [Real.exp_zero, ENNReal.ofReal_one] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := liminf X atTop) h1 (Or.inl one_ne_zero)
    rwa [mul_one] at h2
  exact ge_of_tendsto' hlim fun m => (key m).2

/-! ## Convergence along the multiples -/

theorem ae_multiples {γ : ℝ} (h4 : StepBound γ) [IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0)] (n j : ℤ) (k : ℕ)
    (hk : 0 < k) (m : ℕ) : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ l : ℝ≥0∞, l ≠ ∞ ∧
      Tendsto (fun N : ℕ => boxApprox (dim γ) A (dyadicSquare n j k) (N * (1 / 2) ^ (m + 4))) atTop (𝓝 l) := by
  set δ : ℝ := (1 / 2) ^ (m + 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 10 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 4 m)) (by norm_num)
  obtain ⟨C, β, r₀, hβ, h⟩ := h4 n j k hk δ ⟨hδ0, hδ1⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (r₀ / δ)
  set Y : ℕ → Curve → ℝ := fun N A => (boxApprox (dim γ) A (dyadicSquare n j k) (((N + N₀ : ℕ) : ℝ) * δ)).toReal with hY
  have hYm : ∀ N, Measurable (Y N) := fun N =>
    (measurable_boxApprox _ (measurableSet_sq n j k) _).ennreal_toReal
  have hbound : ∀ N : ℕ, ∫⁻ A, ENNReal.ofReal |Y (N + 1) A - Y N A| ∂adjLaw (γ ^ 2) 0 0 ≤
      ENNReal.ofReal ((max C 0 + 1) * Real.exp ((N : ℝ) * -(β * δ / 2))) := by
    intro N
    set s : ℝ := Real.exp ((N : ℝ) * -(β * δ / 2)) with hs
    have hs0 : 0 < s := Real.exp_pos _
    set r : ℝ := ((N + N₀ : ℕ) : ℝ) * δ with hr
    have hr0 : r₀ ≤ r := by
      have h1 : r₀ ≤ (N₀ : ℝ) * δ := (div_le_iff₀ hδ0).1 hN₀
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ0.le)
      exact_mod_cast Nat.le_add_left N₀ N
    have hsq : Real.exp (-β * r) ≤ s * s := by
      rw [hs, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : (N : ℝ) * δ ≤ r := by
        refine mul_le_mul_of_nonneg_right ?_ hδ0.le
        exact_mod_cast Nat.le_add_right N N₀
      nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le]
    have hstep : ∫⁻ A, ENNReal.ofReal ((Y (N + 1) A - Y N A) ^ 2) ∂adjLaw (γ ^ 2) 0 0 ≤
        ENNReal.ofReal (max C 0 * (s * s)) := by
      have e : (((N + 1 + N₀ : ℕ) : ℝ)) * δ = r + δ := by
        rw [hr]
        push_cast
        ring
      have h1 := h r hr0
      unfold stepSq at h1
      simp only [hY, e]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul (le_max_left _ _) hsq (Real.exp_pos _).le (le_max_right _ _)
    have hpt : ∀ x : ℝ, |x| ≤ x ^ 2 * s⁻¹ + s := by
      intro x
      refine le_of_mul_le_mul_right ?_ hs0
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one, ← sq_abs x]
      nlinarith [sq_nonneg (|x| - s), abs_nonneg x]
    calc ∫⁻ A, ENNReal.ofReal |Y (N + 1) A - Y N A| ∂adjLaw (γ ^ 2) 0 0
        ≤ ∫⁻ A, (ENNReal.ofReal ((Y (N + 1) A - Y N A) ^ 2) * ENNReal.ofReal s⁻¹ + ENNReal.ofReal s)
            ∂adjLaw (γ ^ 2) 0 0 := by
          refine lintegral_mono fun A => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) hs0.le]
          exact ENNReal.ofReal_le_ofReal (hpt _)
      _ = (∫⁻ A, ENNReal.ofReal ((Y (N + 1) A - Y N A) ^ 2) ∂adjLaw (γ ^ 2) 0 0) * ENNReal.ofReal s⁻¹
            + ENNReal.ofReal s := by
          rw [lintegral_add_right _ measurable_const, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (max C 0 * (s * s)) * ENNReal.ofReal s⁻¹ + ENNReal.ofReal s :=
          add_le_add (mul_le_mul' hstep le_rfl) le_rfl
      _ = ENNReal.ofReal ((max C 0 + 1) * s) := by
          have h0 : 0 ≤ max C 0 := le_max_right _ _
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hs0.le]
          congr 1
          field_simp
  have hsum : Summable fun N : ℕ => (max C 0 + 1) * Real.exp ((N : ℝ) * -(β * δ / 2)) := by
    refine (Real.summable_exp_nat_mul_iff.2 ?_).mul_left _
    have := mul_pos hβ hδ0
    linarith
  have hZm : ∀ N : ℕ, Measurable fun A => ENNReal.ofReal |Y (N + 1) A - Y N A| := fun N =>
    ((hYm (N + 1)).sub (hYm N)).norm.ennreal_ofReal
  have hfin : ∫⁻ A, ∑' N : ℕ, ENNReal.ofReal |Y (N + 1) A - Y N A| ∂adjLaw (γ ^ 2) 0 0 ≠ ∞ := by
    rw [lintegral_tsum fun N => (hZm N).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  have hmeas : Measurable fun A => ∑' N : ℕ, ENNReal.ofReal |Y (N + 1) A - Y N A| :=
    Measurable.ennreal_tsum hZm
  filter_upwards [ae_lt_top hmeas hfin] with A hA
  have h1 : Summable fun N : ℕ => Y (N + 1) A - Y N A := by
    refine Summable.of_abs ((ENNReal.summable_toReal hA.ne).congr fun N => ?_)
    exact ENNReal.toReal_ofReal (abs_nonneg _)
  have h2 : Tendsto (fun N : ℕ => Y N A) atTop (𝓝 ((∑' N : ℕ, (Y (N + 1) A - Y N A)) + Y 0 A)) := by
    refine (h1.hasSum.tendsto_sum_nat.add_const (Y 0 A)).congr fun N => ?_
    rw [Finset.sum_range_sub (fun N => Y N A), sub_add_cancel]
  refine ⟨ENNReal.ofReal ((∑' N : ℕ, (Y (N + 1) A - Y N A)) + Y 0 A), ENNReal.ofReal_ne_top, ?_⟩
  refine (tendsto_add_atTop_iff_nat N₀).1 ((ENNReal.tendsto_ofReal h2).congr fun N => ?_)
  exact ENNReal.ofReal_toReal (boxApprox_ne_top (isBounded_sq n j k))

/-- The squares all have a finite limit. -/
def Conv (d : ℝ) (A : Curve) : Prop :=
  ∀ (n j : ℤ) (k : ℕ), 0 < k → ∃ L : ℝ≥0∞, L ≠ ∞ ∧ Tendsto (boxApprox d A (dyadicSquare n j k)) atTop (𝓝 L)

theorem ae_conv {γ : ℝ} (h4 : StepBound γ) (hd : dim γ ≤ 2) [IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0)] :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, Conv (dim γ) A := by
  have h : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ (n j : ℤ) (k : ℕ), 0 < k → ∀ m : ℕ, ∃ l : ℝ≥0∞, l ≠ ∞ ∧
      Tendsto (fun N : ℕ => boxApprox (dim γ) A (dyadicSquare n j k) (N * (1 / 2) ^ (m + 4))) atTop (𝓝 l) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
    by_cases hk : 0 < k
    · exact (ae_all_iff.2 fun m => ae_multiples h4 n j k hk m).mono fun A hA _ => hA
    · exact Eventually.of_forall fun A h => absurd h hk
  filter_upwards [h] with A hA n j k hk
  exact tendsto_of_multiples (c := 2 - dim γ) (by linarith) (fun r t hrt => boxApprox_step hrt) (hA n j k hk)

theorem Conv.tendsto {d : ℝ} {A : Curve} (h : Conv d A) {n j : ℤ} {k : ℕ} (hk : 0 < k) :
    Tendsto (boxApprox d A (dyadicSquare n j k)) atTop (𝓝 (boxLim d A (dyadicSquare n j k))) ∧
      boxLim d A (dyadicSquare n j k) ≠ ∞ := by
  obtain ⟨L, hL, ht⟩ := h n j k hk
  have e : boxLim d A (dyadicSquare n j k) = L := ht.limsup_eq
  rw [e]
  exact ⟨ht, hL⟩

/-- If all squares have finite limits then the curve has a finite point. -/
theorem Conv.nonempty {d : ℝ} {A : Curve} (h : Conv d A) (hd : d < 2) : A.finiteTrace.Nonempty := by
  by_contra he
  rw [not_nonempty_iff_eq_empty] at he
  obtain ⟨L, hL, ht⟩ := h 0 0 1 one_pos
  have hvol : volume (dyadicSquare 0 0 1) ≠ 0 := by
    have hb : Metric.ball (⟨1 / 2, 3 / 2⟩ : ℂ) (1 / 4) ⊆ dyadicSquare 0 0 1 := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hz)
      have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hz)
      simp only [Complex.sub_re, Complex.sub_im] at h1 h2
      rw [mem_sq]
      simp only [neg_zero, zpow_zero, mul_one, Int.cast_zero, Nat.cast_one, zero_add]
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
    exact ((Metric.measure_ball_pos volume _ (by norm_num)).trans_le (measure_mono hb)).ne'
  have e : boxApprox d A (dyadicSquare 0 0 1) =
      fun r => volume (dyadicSquare 0 0 1) * ENNReal.ofReal (Real.exp ((2 - d) * r)) := by
    funext r
    unfold boxApprox
    have : dyadicSquare 0 0 1 ∩ {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-r)} = dyadicSquare 0 0 1 := by
      refine inter_eq_left.2 fun z _ => ?_
      show Metric.infDist z A.finiteTrace ≤ Real.exp (-r)
      rw [he, Metric.infDist_empty]
      exact (Real.exp_pos _).le
    rw [this]
  have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.exp ((2 - d) * r))) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith)))
  have h2 := ENNReal.Tendsto.const_mul (a := volume (dyadicSquare 0 0 1)) h1 (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top hvol, ← e] at h2
  exact hL (tendsto_nhds_unique ht h2)

theorem Conv.children {d : ℝ} {A : Curve} (h : Conv d A) (n j : ℤ) (k : ℕ) (hk : 0 < k) :
    boxLim d A (dyadicSquare n j k) =
      ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, boxLim d A (dyadicSquare (n + 1) (2 * j + a) (2 * k + b)) := by
  rw [← Finset.sum_product']
  have hd : ((Finset.range 2 ×ˢ Finset.range 2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      fun p => dyadicSquare (n + 1) (2 * j + (p.1 : ℕ)) (2 * k + p.2) := by
    intro p _ q _ hpq
    refine disjoint_sq (p := (2 * j + (p.1 : ℕ), 2 * k + p.2)) (q := (2 * j + (q.1 : ℕ), 2 * k + q.2)) fun e => hpq ?_
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (by dsimp at e1; omega) (by dsimp at e2; omega)
  have e : boxApprox d A (dyadicSquare n j k) = fun r => ∑ p ∈ Finset.range 2 ×ˢ Finset.range 2,
      boxApprox d A (dyadicSquare (n + 1) (2 * j + (p.1 : ℕ)) (2 * k + p.2)) r := by
    funext r
    conv_lhs => rw [sq_eq_children n j k]
    exact boxApprox_biUnion d A _ _ (fun p => measurableSet_sq _ _ _) hd r
  refine tendsto_nhds_unique (h.tendsto hk).1 ?_
  rw [e]
  exact tendsto_finset_sum _ fun p _ => (h.tendsto (by omega)).1

theorem Conv.off {d : ℝ} {A : Curve} (h : Conv d A) (hd : d < 2) (n j : ℤ) (k : ℕ)
    (hdis : Disjoint (closure (dyadicSquare n j k)) A.finiteTrace) : boxLim d A (dyadicSquare n j k) = 0 := by
  have hne := h.nonempty hd
  obtain ⟨e, he, hle⟩ := (isCompact_closure_sq n j k).exists_forall_le' (a := (0 : ℝ))
    (Metric.continuous_infDist_pt A.finiteTrace).continuousOn
    fun z hz => ((isClosed_trace A).notMem_iff_infDist_pos hne).1 (Set.disjoint_left.1 hdis hz)
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  have h0 : Tendsto (fun r : ℝ => Real.exp (-r)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [h0.eventually_lt_const he] with r hr
  have : dyadicSquare n j k ∩ {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-r)} = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have h1 := hle z (subset_closure hz.1)
    have h2 : Metric.infDist z A.finiteTrace ≤ Real.exp (-r) := hz.2
    linarith
  unfold boxApprox
  rw [this, measure_empty, zero_mul]

/-! ## The strips -/

/-- The mean of the scaled area on a set which stays above height `a`. -/
theorem lintegral_boxApprox_le {γ C a r : ℝ} (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0)]
    (hC : 0 < C) (h1 : ∀ z : ℂ, 0 < z.im → ∀ e : ℝ, 0 < e → e < z.im / 2 →
      adjLaw (γ ^ 2) 0 0 {A | Metric.infDist z A.finiteTrace ≤ e} ≤ ENNReal.ofReal (C * green γ z * e ^ (2 - dim γ)))
    (ha : 0 < a) (hr : Real.exp (-r) < a / 2) {T : Set ℂ} (hT : MeasurableSet T) (hTa : ∀ z ∈ T, a ≤ z.im) :
    ∫⁻ A, boxApprox (dim γ) A T r ∂adjLaw (γ ^ 2) 0 0 ≤ ENNReal.ofReal (C * a ^ (dim γ - 2)) * volume T := by
  have hsq : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hsq0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hd : dim γ - 2 ≤ 0 := by
    unfold dim
    linarith
  have hp : 0 ≤ 8 / γ ^ 2 - 1 := by
    rw [sub_nonneg, le_div_iff₀ hsq0]
    linarith
  set E : Set (Curve × ℂ) := {p | p.2 ∈ T ∧ Metric.infDist p.2 p.1.finiteTrace ≤ Real.exp (-r)} with hE
  have hEm : MeasurableSet E :=
    (measurable_snd hT).inter (measurableSet_le measurable_infDist_trace measurable_const)
  set K : ℝ := C * a ^ (dim γ - 2) * Real.exp (-r) ^ (2 - dim γ) with hK
  have h2 : ∫⁻ A, volume (T ∩ {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-r)}) ∂adjLaw (γ ^ 2) 0 0 ≤
      ENNReal.ofReal K * volume T := by
    have e1 : ∫⁻ A, volume (T ∩ {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-r)}) ∂adjLaw (γ ^ 2) 0 0 =
        ∫⁻ z, adjLaw (γ ^ 2) 0 0 ((fun A => (A, z)) ⁻¹' E) := by
      rw [← Measure.prod_apply_symm hEm, Measure.prod_apply hEm]
      rfl
    rw [e1, ← lintegral_indicator_const hT]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
      have hza : a ≤ z.im := hTa z hz
      have hz0 : 0 < z.im := ha.trans_le hza
      refine (measure_mono fun A hA => (show (A, z) ∈ E from hA).2).trans
        ((h1 z hz0 _ (Real.exp_pos _) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (Real.rpow_nonneg (Real.exp_pos _).le _)
      have h3 : z.im / ‖z‖ ≤ 1 :=
        div_le_one_of_le₀ ((le_abs_self _).trans (Complex.abs_im_le_norm z)) (norm_nonneg _)
      have h4 : z.im ^ (dim γ - 2) ≤ a ^ (dim γ - 2) := Real.rpow_le_rpow_of_nonpos ha hza hd
      have h5 : (z.im / ‖z‖) ^ (8 / γ ^ 2 - 1) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hz0.le (norm_nonneg _)) h3 hp
      unfold green
      calc z.im ^ (dim γ - 2) * (z.im / ‖z‖) ^ (8 / γ ^ 2 - 1) ≤ a ^ (dim γ - 2) * 1 :=
            mul_le_mul h4 h5 (Real.rpow_nonneg (div_nonneg hz0.le (norm_nonneg _)) _) (Real.rpow_nonneg ha.le _)
        _ = a ^ (dim γ - 2) := mul_one _
    · have : (fun A : Curve => (A, z)) ⁻¹' E = ∅ := eq_empty_of_forall_notMem fun A hA => hz (show (A, z) ∈ E from hA).1
      rw [this, measure_empty]
      exact zero_le
  unfold boxApprox
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' h2 le_rfl).trans_eq ?_
  have e2 : K * Real.exp ((2 - dim γ) * r) = C * a ^ (dim γ - 2) := by
    have : Real.exp (-r) ^ (2 - dim γ) * Real.exp ((2 - dim γ) * r) = 1 := by
      rw [← Real.exp_mul, ← Real.exp_add, show -r * (2 - dim γ) + (2 - dim γ) * r = 0 by ring, Real.exp_zero]
    rw [hK, mul_assoc, this, mul_one]
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg ha.le _)) (Real.rpow_nonneg (Real.exp_pos _).le _)
  rw [mul_right_comm, ← ENNReal.ofReal_mul hK0, e2]

theorem ae_strips {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h1 : OnePoint γ) [IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0)]
    (n j : ℤ) (k : ℕ) (hk : 0 < k) : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, Conv (dim γ) A →
      Tendsto (fun m : ℕ => boxLim (dim γ) A (strip (dyadicSquare n j k) m)) atTop (𝓝 0) := by
  obtain ⟨c, C, -, hC, hb⟩ := h1
  set S := dyadicSquare n j k with hS
  set t : ℝ := (2 : ℝ) ^ (-n) with ht
  have ht0 : 0 < t := zpow_pos two_pos _
  set s : ℕ → ℝ := fun m => (2 : ℝ) ^ (-(m : ℤ)) with hsdef
  have hs0 : ∀ m, 0 < s m := fun m => zpow_pos two_pos _
  set M₀ : ℕ := (n + 2).toNat with hM
  have hsmall : ∀ m, M₀ ≤ m → 4 * s m ≤ t := by
    intro m hm
    have h2 : -(m : ℤ) ≤ -n + -2 := by omega
    have h3 := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) h2
    rw [zpow_add₀ (two_ne_zero' ℝ), ← ht] at h3
    have h4 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [h4] at h3
    simp only [hsdef]
    linarith
  have hfr : IsCompact (frontier S) :=
    (isCompact_closure_sq n j k).of_isClosed_subset isClosed_frontier frontier_subset_closure
  set T : ℕ → Set ℂ := fun m => Metric.cthickening (2 * s m) (frontier S) with hTdef
  have hTm : ∀ m, MeasurableSet (T m) := fun m => Metric.isClosed_cthickening.measurableSet
  have hsanti : Antitone s := fun a b hab => zpow_le_zpow_right₀ one_le_two (by omega)
  have hTanti : Antitone T := fun a b hab => Metric.cthickening_mono (by linarith [hsanti hab]) _
  set W : ℕ → Curve → ℝ≥0∞ := fun m A => liminf (fun N : ℕ => boxApprox (dim γ) A (T m) N) atTop with hWdef
  have hWm : ∀ m, Measurable (W m) := fun m =>
    Measurable.liminf fun N => measurable_boxApprox _ (hTm m) _
  have hWanti : ∀ A, Antitone fun i => W (i + M₀) A := by
    intro A a b hab
    exact liminf_le_liminf (Eventually.of_forall fun N => boxApprox_mono (hTanti (by omega)) _)
  have hheight : ∀ m, M₀ ≤ m → ∀ z ∈ T m, t / 2 ≤ z.im := by
    intro m hm z hz
    have h0 : 0 ≤ 2 * s m := by linarith [hs0 m]
    simp only [hTdef] at hz
    rw [hfr.cthickening_eq_biUnion_closedBall h0] at hz
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz
    have h2 := (closure_sq (frontier_subset_closure hw)).2.1
    have h3 : t ≤ w.im := by
      refine le_trans ?_ h2
      rw [← ht]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have h4 := abs_le.1 ((Complex.abs_im_le_norm (z - w)).trans ((dist_eq_norm z w) ▸ Metric.mem_closedBall.1 hzw))
    rw [Complex.sub_im] at h4
    linarith [h4.1, hsmall m hm]
  have hmean : ∀ m, M₀ ≤ m → ∫⁻ A, W m A ∂adjLaw (γ ^ 2) 0 0 ≤
      ENNReal.ofReal (C * (t / 2) ^ (dim γ - 2)) * volume (T m) := by
    intro m hm
    refine (lintegral_liminf_le fun N => measurable_boxApprox _ (hTm m) _).trans ?_
    have h0 : Tendsto (fun N : ℕ => Real.exp (-(N : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h2 : ∀ᶠ N : ℕ in atTop, ∫⁻ A, boxApprox (dim γ) A (T m) N ∂adjLaw (γ ^ 2) 0 0 ≤
        ENNReal.ofReal (C * (t / 2) ^ (dim γ - 2)) * volume (T m) := by
      filter_upwards [h0.eventually_lt_const (show (0 : ℝ) < t / 2 / 2 by linarith)] with N hN
      exact lintegral_boxApprox_le hγ hC (fun z hz e he he2 => (hb z hz e he he2).2) (by linarith) hN (hTm m)
        (hheight m hm)
    exact (liminf_le_liminf h2).trans_eq (liminf_const _)
  have hvol : Tendsto (fun i : ℕ => volume (T (i + M₀))) atTop (𝓝 0) := by
    have h0 : volume (frontier S) = 0 := (convex_sq n j k).addHaar_frontier volume
    have h2 : Tendsto (fun m : ℕ => 2 * s m) atTop (𝓝 0) := by
      have h3 : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 (2 * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul 2
      rw [mul_zero] at h3
      refine h3.congr fun m => ?_
      simp only [hsdef, zpow_neg, zpow_natCast, one_div, inv_pow]
    have h4 := (tendsto_measure_cthickening_of_isCompact (μ := volume) hfr).comp h2
    rw [h0] at h4
    exact h4.comp (tendsto_add_atTop_nat M₀)
  have hVm : Measurable fun A => ⨅ i : ℕ, W (i + M₀) A := Measurable.iInf fun i => hWm _
  have hV : ∫⁻ A, ⨅ i : ℕ, W (i + M₀) A ∂adjLaw (γ ^ 2) 0 0 = 0 := by
    have h2 : Tendsto (fun i : ℕ => ENNReal.ofReal (C * (t / 2) ^ (dim γ - 2)) * volume (T (i + M₀))) atTop (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C * (t / 2) ^ (dim γ - 2))) hvol
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at h3
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' h2 fun i => ?_)
    exact (lintegral_mono fun A => iInf_le (fun i => W (i + M₀) A) i).trans (hmean _ (by omega))
  filter_upwards [(lintegral_eq_zero_iff hVm).1 hV] with A hA hconv
  have hW0 : Tendsto (fun i : ℕ => W (i + M₀) A) atTop (𝓝 0) := by
    have h2 := tendsto_atTop_iInf (hWanti A)
    have h3 : (⨅ i : ℕ, W (i + M₀) A) = 0 := hA
    rwa [h3] at h2
  have hle : ∀ m, M₀ ≤ m → boxLim (dim γ) A (strip S m) ≤ W m A := by
    intro m hm
    set I : Set (ℤ × ℕ) := {p | (closure (dyadicSquare m p.1 p.2) ∩ frontier S).Nonempty} with hI
    have hpos : ∀ p ∈ I, 0 < p.2 := by
      rintro p ⟨w, hw1, hw2⟩
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have h2 := (closure_sq hw1).2.2
      rw [h0, Nat.cast_zero, zero_add, one_mul] at h2
      have h3 := (closure_sq (frontier_subset_closure hw2)).2.1
      have h4 : t ≤ w.im := by
        refine le_trans ?_ h3
        rw [← ht]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have h5 : w.im ≤ s m := h2
      linarith [hsmall m hm, hs0 m]
    have hfin : I.Finite := by
      refine ((finite_Icc ⌈(j : ℝ) * t / s m - 1⌉ ⌊((j : ℝ) + 1) * t / s m⌋).prod
        (finite_Iic ⌊((k : ℝ) + 1) * t / s m⌋₊)).subset ?_
      rintro p ⟨w, hw1, hw2⟩
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := closure_sq hw1
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := closure_sq (frontier_subset_closure hw2)
      rw [← ht] at b1 b2 b3 b4
      change (p.1 : ℝ) * s m ≤ w.re at a1
      change w.re ≤ ((p.1 : ℝ) + 1) * s m at a2
      change (p.2 : ℝ) * s m ≤ w.im at a3
      refine ⟨⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, Nat.le_floor ?_⟩
      · rw [sub_le_iff_le_add, div_le_iff₀ (hs0 m)]
        linarith
      · rw [le_div_iff₀ (hs0 m)]
        linarith
      · rw [le_div_iff₀ (hs0 m)]
        linarith
    have hstrip : strip S m = ⋃ p ∈ hfin.toFinset, dyadicSquare m p.1 p.2 := by
      ext z
      simp only [strip, mem_iUnion, Set.Finite.mem_toFinset, exists_prop, Prod.exists, hI, mem_setOf_eq]
    have hdis : (hfin.toFinset : Set (ℤ × ℕ)).PairwiseDisjoint fun p => dyadicSquare m p.1 p.2 :=
      fun p _ q _ hpq => disjoint_sq hpq
    have htend : Tendsto (boxApprox (dim γ) A (strip S m)) atTop
        (𝓝 (∑ p ∈ hfin.toFinset, boxLim (dim γ) A (dyadicSquare m p.1 p.2))) := by
      have e : boxApprox (dim γ) A (strip S m) =
          fun r => ∑ p ∈ hfin.toFinset, boxApprox (dim γ) A (dyadicSquare m p.1 p.2) r := by
        funext r
        rw [hstrip]
        exact boxApprox_biUnion _ A _ _ (fun p => measurableSet_sq _ _ _) hdis r
      rw [e]
      exact tendsto_finset_sum _ fun p hp => (hconv.tendsto (hpos p (hfin.mem_toFinset.1 hp))).1
    have hsub : strip S m ⊆ T m := by
      intro z hz
      rw [hstrip] at hz
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
      obtain ⟨w, hw1, hw2⟩ := hfin.mem_toFinset.1 hp
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := closure_sq hw1
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := closure_sq (subset_closure hzp)
      refine Metric.mem_cthickening_of_dist_le z w _ _ hw2 ?_
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change (p.1 : ℝ) * s m ≤ w.re at a1
      change w.re ≤ ((p.1 : ℝ) + 1) * s m at a2
      change (p.2 : ℝ) * s m ≤ w.im at a3
      change w.im ≤ ((p.2 : ℝ) + 1) * s m at a4
      change (p.1 : ℝ) * s m ≤ z.re at b1
      change z.re ≤ ((p.1 : ℝ) + 1) * s m at b2
      change (p.2 : ℝ) * s m ≤ z.im at b3
      change z.im ≤ ((p.2 : ℝ) + 1) * s m at b4
      have h2 : |(z - w).re| ≤ s m := by
        rw [Complex.sub_re, abs_le]
        constructor <;> linarith
      have h3 : |(z - w).im| ≤ s m := by
        rw [Complex.sub_im, abs_le]
        constructor <;> linarith
      linarith
    have h2 : Tendsto (fun N : ℕ => boxApprox (dim γ) A (strip S m) N) atTop
        (𝓝 (boxLim (dim γ) A (strip S m))) := by
      have e : boxLim (dim γ) A (strip S m) = ∑ p ∈ hfin.toFinset, boxLim (dim γ) A (dyadicSquare m p.1 p.2) :=
        htend.limsup_eq
      rw [e]
      exact htend.comp tendsto_natCast_atTop_atTop
    rw [← h2.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun N => boxApprox_mono hsub _)
  refine (tendsto_add_atTop_iff_nat M₀).1 ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW0 (fun i => zero_le)
    fun i => hle _ (by omega)

end Squares

/-- **The limits on squares**, almost surely for all squares at once. -/
theorem ae_boxLimits {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h1 : OnePoint γ) (h4 : StepBound γ) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, BoxLimits (dim γ) A := by
  have hκ : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hw : Word.bare.ordered := by
    rw [Lib.N7_1K.ordered_iff]
    simp [Word.bare]
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := by
    rw [Lib.N14_2.zero_pair hκ]
    exact Lib.StageLaw.isProbabilityMeasure_chordal hκ hw
  have hd : dim γ < 2 := by
    unfold dim
    nlinarith [hγ.1, hγ.2]
  have hstrips : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ (n j : ℤ) (k : ℕ), 0 < k → Squares.Conv (dim γ) A →
      Tendsto (fun m : ℕ => boxLim (dim γ) A (strip (dyadicSquare n j k) m)) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
    by_cases hk : 0 < k
    · exact (Squares.ae_strips hγ h1 n j k hk).mono fun A hA _ => hA
    · exact Eventually.of_forall fun A h => absurd h hk
  filter_upwards [Squares.ae_conv h4 hd.le, hstrips] with A hA hs
  exact
    { conv := fun n j k hk => (hA.tendsto hk).1
      finite := fun n j k hk => (hA.tendsto hk).2
      children := hA.children
      strips := fun n j k hk => hs n j k hk hA
      off := fun n j k _ hdis => hA.off hd n j k hdis }

end MoT.N23
