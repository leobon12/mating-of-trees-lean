import MoT.Pf.S27_F3j

/-!
# 27.F3 (j): the line time is the sum of its jumps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-! ## The sum of the jumps of a nondecreasing path -/

lemma jump_nonneg_of_monotone {x : ℝ≥0 → ℝ} (hm : Monotone x) (v : ℝ≥0) : 0 ≤ jump x v :=
  sub_nonneg.2 (hm.leftLim_le le_rfl)

lemma sum_jump_le {x : ℝ≥0 → ℝ} (hm : Monotone x) (t : ℝ≥0) (s : Finset ℝ≥0) :
    ∀ b, t ≤ b → (∀ v ∈ s, t < v ∧ v ≤ b) → ∑ v ∈ s, jump x v ≤ x b - x t := by
  induction s using Finset.induction_on_max with
  | empty => intro b hb _; simpa using hm hb
  | insert a s hlt ih =>
    intro b hb h
    have ha := h a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert fun h => lt_irrefl a (hlt a h)]
    have h1 : ∑ v ∈ s, jump x v ≤ Function.leftLim x a - x t := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using hm.le_leftLim ha.1
      have hmax := s.max'_mem hs
      have h2 := ih (s.max' hs) (h _ (Finset.mem_insert_of_mem hmax)).1.le fun v hv =>
        ⟨(h v (Finset.mem_insert_of_mem hv)).1, s.le_max' v hv⟩
      have h3 : x (s.max' hs) ≤ Function.leftLim x a := hm.le_leftLim (hlt _ hmax)
      linarith
    have h4 : x a ≤ x b := hm ha.2
    unfold jump at h1 ⊢
    linarith

/-- The jumps in `A`, as a function on all times. -/
def jumpIn (x : ℝ≥0 → ℝ) (A : Set ℝ≥0) : ℝ≥0 → ℝ := (jumps x ∩ A).indicator (jump x)

lemma jumpIn_nonneg {x : ℝ≥0 → ℝ} (hm : Monotone x) (A : Set ℝ≥0) (v : ℝ≥0) : 0 ≤ jumpIn x A v :=
  indicator_nonneg (fun w _ => jump_nonneg_of_monotone hm w) v

lemma sum_jumpIn_le {x : ℝ≥0 → ℝ} (hm : Monotone x) {t b : ℝ≥0} (htb : t ≤ b) (s : Finset ℝ≥0) :
    ∑ v ∈ s, jumpIn x (Ioc t b) v ≤ x b - x t := by
  unfold jumpIn
  rw [Finset.sum_indicator_eq_sum_filter]
  exact sum_jump_le hm t _ b htb fun v hv => (Finset.mem_filter.1 hv).2.2

lemma summable_jumpIn {x : ℝ≥0 → ℝ} (hm : Monotone x) (t b : ℝ≥0) (htb : t ≤ b) : Summable (jumpIn x (Ioc t b)) :=
  summable_of_sum_le (jumpIn_nonneg hm _) (sum_jumpIn_le hm htb)

lemma jumpIn_Iic_eq (x : ℝ≥0 → ℝ) (b : ℝ≥0) : jumpIn x (Iic b) = jumpIn x (Ioc 0 b) := by
  have : jumps x ∩ Iic b = jumps x ∩ Ioc 0 b := by
    ext v
    refine and_congr_right fun hv => ⟨fun h => ⟨pos_iff_ne_zero.2 fun h0 => ?_, h⟩, fun h => h.2⟩
    subst h0
    have h1 : 0 < jump x 0 := hv
    rw [jump_zero] at h1
    exact lt_irrefl _ h1
  rw [jumpIn, jumpIn, this]

/-- The part of a nondecreasing path which its jumps do not give. -/
def contPart (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := x t - ∑' v, jumpIn x (Iic t) v

lemma contPart_sub {x : ℝ≥0 → ℝ} (hm : Monotone x) {t b : ℝ≥0} (htb : t ≤ b) :
    contPart x b - contPart x t = x b - x t - ∑' v, jumpIn x (Ioc t b) v := by
  have h1 : ∀ c : ℝ≥0, Summable (jumpIn x (Iic c)) := fun c => by
    rw [jumpIn_Iic_eq]
    exact summable_jumpIn hm 0 c zero_le
  have h2 : ∑' v, jumpIn x (Iic b) v = ∑' v, jumpIn x (Iic t) v + ∑' v, jumpIn x (Ioc t b) v := by
    rw [← (h1 t).tsum_add (summable_jumpIn hm t b htb)]
    refine tsum_congr fun v => ?_
    have hd : Disjoint (jumps x ∩ Iic t) (jumps x ∩ Ioc t b) :=
      (Iic_disjoint_Ioc le_rfl).mono inter_subset_right inter_subset_right
    have hu : jumps x ∩ Iic b = jumps x ∩ Iic t ∪ jumps x ∩ Ioc t b := by
      rw [← inter_union_distrib_left, Iic_union_Ioc_eq_Iic htb]
    unfold jumpIn
    rw [hu]
    exact congrFun (indicator_union_of_disjoint hd _) v
  unfold contPart
  rw [h2]
  ring

lemma contPart_mono {x : ℝ≥0 → ℝ} (hm : Monotone x) : Monotone (contPart x) := by
  intro t b htb
  rw [← sub_nonneg, contPart_sub hm htb, sub_nonneg]
  exact (summable_jumpIn hm t b htb).tsum_le_of_sum_le (sum_jumpIn_le hm htb)

lemma contPart_continuous {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hm : Monotone x) : Continuous (contPart x) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
  · show Tendsto (contPart x) (𝓝[<] a) (𝓝 (contPart x a))
    rcases eq_or_ne a 0 with rfl | ha
    · rw [← bot_eq_zero'', Iio_bot, nhdsWithin_empty]
      exact tendsto_bot
    have h1 : Tendsto (fun t => x a - x t - jump x a) (𝓝[<] a) (𝓝 0) := by
      have h2 : Tendsto x (𝓝[<] a) (𝓝 (Function.leftLim x a)) := hm.tendsto_leftLim a
      have h3 := (h2.const_sub (x a)).sub_const (jump x a)
      rwa [show x a - Function.leftLim x a - jump x a = 0 from sub_self _] at h3
    have h4 : Tendsto (fun t => contPart x a - contPart x t) (𝓝[<] a) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · exact eventually_mem_nhdsWithin.mono fun t (ht : t < a) => sub_nonneg.2 (contPart_mono hm ht.le)
      · refine eventually_mem_nhdsWithin.mono fun t (ht : t < a) => ?_
        rw [contPart_sub hm ht.le]
        refine sub_le_sub_left ?_ _
        have h5 : jumpIn x (Ioc t a) a = jump x a := by
          by_cases hj : a ∈ jumps x
          · exact indicator_of_mem (show a ∈ jumps x ∩ Ioc t a from ⟨hj, ht, le_rfl⟩) _
          · rw [jumpIn, indicator_of_notMem fun h => hj h.1]
            exact le_antisymm (jump_nonneg_of_monotone hm a) (not_lt.1 hj)
        rw [← h5]
        exact (summable_jumpIn hm t a ht.le).le_tsum a fun v _ => jumpIn_nonneg hm _ v
    have h6 := h4.const_sub (contPart x a)
    simpa only [sub_sub_cancel, sub_zero] using h6
  · show Tendsto (contPart x) (𝓝[>] a) (𝓝 (contPart x a))
    have h1 : Tendsto (fun t => x t - x a) (𝓝[>] a) (𝓝 0) := by
      have := ((hx.isRightContinuous a).tendsto).sub_const (x a)
      rwa [sub_self] at this
    have h4 : Tendsto (fun t => contPart x t - contPart x a) (𝓝[>] a) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · exact eventually_mem_nhdsWithin.mono fun t (ht : a < t) => sub_nonneg.2 (contPart_mono hm ht.le)
      · refine eventually_mem_nhdsWithin.mono fun t (ht : a < t) => ?_
        rw [contPart_sub hm ht.le]
        exact sub_le_self _ (tsum_nonneg fun v => jumpIn_nonneg hm _ v)
    have h6 := h4.add_const (contPart x a)
    simpa only [sub_add_cancel, zero_add] using h6

/-- The sums over fine dyadic partitions see all of the continuous part. -/
lemma cont_le_sums {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hm : Monotone x) (h0 : x 0 = 0) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (q * contPart x n) ≤ liminf (fun m : ℕ => ∑ i ∈ Finset.range (2 ^ m),
      ENNReal.ofReal (1 - Real.exp (-q * (x (((i + 1 : ℕ) : ℝ≥0) * (n / 2 ^ m)) - x ((i : ℝ≥0) * (n / 2 ^ m))))))
      atTop := by
  have hC0 : contPart x 0 = 0 := by
    have : jumpIn x (Iic 0) = 0 := by
      rw [jumpIn_Iic_eq, jumpIn, Ioc_self, inter_empty, indicator_empty']
    rw [contPart, this, h0]
    simp
  have key : ∀ η : ℝ, 0 < η → ENNReal.ofReal (q * contPart x n / (1 + q * η)) ≤ liminf (fun m : ℕ =>
      ∑ i ∈ Finset.range (2 ^ m), ENNReal.ofReal
        (1 - Real.exp (-q * (x (((i + 1 : ℕ) : ℝ≥0) * (n / 2 ^ m)) - x ((i : ℝ≥0) * (n / 2 ^ m)))))) atTop := by
    intro η hη
    have huc : UniformContinuousOn (contPart x) (Icc 0 (n : ℝ≥0)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (contPart_continuous hx hm).continuousOn
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
    have hstep : Tendsto (fun m : ℕ => (n : ℝ) / 2 ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hstep.eventually_lt_const hδ] with m hmδ
    set h : ℝ≥0 := n / 2 ^ m with hh
    have h2 : ((2 ^ m : ℕ) : ℝ≥0) * h = n := by
      rw [hh, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)
    have hsum : ∑ i ∈ Finset.range (2 ^ m), (contPart x (((i + 1 : ℕ) : ℝ≥0) * h) - contPart x ((i : ℝ≥0) * h)) =
        contPart x n := by
      rw [Finset.sum_range_sub (fun i : ℕ => contPart x ((i : ℝ≥0) * h)), h2, Nat.cast_zero, zero_mul, hC0, sub_zero]
    have hle : ∀ i : ℕ, (i : ℝ≥0) * h ≤ ((i + 1 : ℕ) : ℝ≥0) * h := fun i =>
      mul_le_mul_left (Nat.cast_le.2 (Nat.le_succ i)) h
    rw [← hsum, Finset.mul_sum, Finset.sum_div,
      ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (mul_nonneg hq.le (sub_nonneg.2 (contPart_mono hm (hle i))))
        (by positivity)]
    refine Finset.sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal ?_
    set d := contPart x (((i + 1 : ℕ) : ℝ≥0) * h) - contPart x ((i : ℝ≥0) * h) with hdd
    have hd0 : 0 ≤ d := sub_nonneg.2 (contPart_mono hm (hle i))
    have hin : ∀ j : ℕ, j ≤ 2 ^ m → (j : ℝ≥0) * h ∈ Icc 0 (n : ℝ≥0) := fun j hj =>
      ⟨zero_le, h2 ▸ mul_le_mul_left (Nat.cast_le.2 hj) h⟩
    have hdη : d ≤ η := by
      have hi' := Finset.mem_range.1 hi
      have hdist : dist (((i + 1 : ℕ) : ℝ≥0) * h) ((i : ℝ≥0) * h) < δ := by
        rw [NNReal.dist_eq]
        have e : ((((i + 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ) - (((i : ℝ≥0) * h : ℝ≥0) : ℝ) = (n : ℝ) / 2 ^ m := by
          rw [hh]
          push_cast
          ring
        rw [e, abs_of_nonneg (by positivity)]
        exact hmδ
      have := hd _ (hin (i + 1) hi') _ (hin i hi'.le) hdist
      rw [Real.dist_eq, ← hdd, abs_of_nonneg hd0] at this
      exact this.le
    have hΔ : d ≤ x (((i + 1 : ℕ) : ℝ≥0) * h) - x ((i : ℝ≥0) * h) := by
      rw [hdd, contPart_sub hm (hle i)]
      exact sub_le_self _ (tsum_nonneg fun v => jumpIn_nonneg hm _ v)
    have h1 : q * d / (1 + q * η) ≤ 1 - Real.exp (-q * d) := by
      have hqd : 0 ≤ q * d := mul_nonneg hq.le hd0
      have he : Real.exp (-q * d) ≤ (1 + q * d)⁻¹ := by
        rw [neg_mul, Real.exp_neg]
        refine inv_anti₀ (by positivity) ?_
        rw [add_comm]
        exact Real.add_one_le_exp _
      have h3 : q * d / (1 + q * η) ≤ q * d / (1 + q * d) :=
        div_le_div_of_nonneg_left hqd (by positivity) (by gcongr)
      have h4 : q * d / (1 + q * d) = 1 - (1 + q * d)⁻¹ := by
        have : (1 + q * d) ≠ 0 := by positivity
        field_simp
        ring
      linarith
    refine h1.trans (sub_le_sub_left (Real.exp_le_exp.2 ?_) _)
    exact mul_le_mul_of_nonpos_left hΔ (neg_nonpos.2 hq.le)
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (q * contPart x n / (1 + q * η))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (q * contPart x n))) := by
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have h1 : Tendsto (fun η : ℝ => 1 + q * η) (𝓝 0) (𝓝 1) := by
      have := (tendsto_id.const_mul q (x := 𝓝 (0 : ℝ))).const_add 1
      simpa using this
    have h3 := (tendsto_const_nhds (x := q * contPart x n)).div h1 one_ne_zero
    rwa [div_one] at h3
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη => key η hη)

/-- A stable subordinator of index below one is the sum of its jumps. -/
lemma sub_pure_jump {β : ℝ} (hβ : β < 1) {T : ℝ≥0 → Ω → ℝ} (hT : IsStableSub β 1 T P) :
    ∀ᵐ ω ∂P, ∀ y : ℝ≥0, HasSum (fun v : (jumps (path T ω) ∩ Iic y : Set ℝ≥0) => jump (path T ω) v) (T y ω) := by
  have hgood : ∀ᵐ ω ∂P, IsCadlag (path T ω) ∧ Monotone (path T ω) ∧ path T ω 0 = 0 := by
    filter_upwards [hT.cadlag, hT.mono, hT.zero] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hzero : ∀ n : ℕ, ∀ᵐ ω ∂P, contPart (path T ω) n ≤ 0 := by
    intro n
    set S : ℝ → ℕ → Ω → ℝ≥0∞ := fun q m ω => ∑ i ∈ Finset.range (2 ^ m), ENNReal.ofReal
      (1 - Real.exp (-q * (T (((i + 1 : ℕ) : ℝ≥0) * (n / 2 ^ m)) ω - T ((i : ℝ≥0) * (n / 2 ^ m)) ω))) with hS
    have hterm : ∀ (q : ℝ) (a b : ℝ≥0), AEMeasurable (fun ω => ENNReal.ofReal (1 - Real.exp (-q * (T b ω - T a ω)))) P :=
      fun q a b => (aemeasurable_const.sub (((hT.meas b).sub (hT.meas a)).const_mul (-q)).exp).ennreal_ofReal
    have hSm : ∀ q m, AEMeasurable (S q m) P := fun q m =>
      Finset.aemeasurable_fun_sum _ fun i _ => hterm q _ _
    have hSint : ∀ q : ℝ, 0 < q → ∀ m, ∫⁻ ω, S q m ω ∂P ≤ ENNReal.ofReal (n * q ^ β) := by
      intro q hq m
      set h : ℝ≥0 := n / 2 ^ m with hh
      have h1 : ∀ i : ℕ, ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-q * (T (((i + 1 : ℕ) : ℝ≥0) * h) ω -
          T ((i : ℝ≥0) * h) ω))) ∂P ≤ ENNReal.ofReal (h * q ^ β) := by
        intro i
        set a : ℝ≥0 := (i : ℝ≥0) * h with ha
        set b : ℝ≥0 := ((i + 1 : ℕ) : ℝ≥0) * h with hb
        have hab : a ≤ b := mul_le_mul_left (Nat.cast_le.2 (Nat.le_succ i)) h
        have hba : b - a = h := by
          rw [hb, ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_tsub_cancel_left]
        have hid := (hT.stat a b hab).comp (u := fun z => Real.exp (-q * z))
          ((measurable_const.mul measurable_id).exp)
        have hE : ∫ ω, Real.exp (-q * (T b ω - T a ω)) ∂P = Real.exp (-(h * q ^ β)) := by
          have h2 := hid.integral_eq
          simp only [Function.comp_def] at h2
          rw [h2, hba, hT.laplace h q hq.le, one_mul]
        have hi : Integrable (fun ω => Real.exp (-q * (T b ω - T a ω))) P := by
          by_contra hc
          rw [integral_undef hc] at hE
          exact (Real.exp_pos _).ne hE
        have hpos : ∀ᵐ ω ∂P, 0 ≤ 1 - Real.exp (-q * (T b ω - T a ω)) := by
          refine hgood.mono fun ω h => sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)
          rw [neg_mul]
          exact neg_nonpos.2 (mul_nonneg hq.le (sub_nonneg.2 (h.2.1 hab)))
        have hi2 : Integrable (fun ω => 1 - Real.exp (-q * (T b ω - T a ω))) P := (integrable_const 1).sub hi
        rw [← ofReal_integral_eq_lintegral_ofReal hi2 hpos, integral_sub (integrable_const 1) hi, hE]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const, probReal_univ, one_smul]
        have := Real.add_one_le_exp (-((h : ℝ) * q ^ β))
        linarith
      rw [hS, lintegral_finsetSum' _ fun i _ => hterm q _ _]
      refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      rw [hh]
      push_cast
      field_simp
    set G : ℕ → Ω → ℝ≥0∞ := fun k ω => liminf (fun m => S (k + 1) m ω) atTop with hG
    have hGm : ∀ k, AEMeasurable (G k) P := by
      intro k
      have e : G k = fun ω => ⨆ N : ℕ, ⨅ i : ℕ, S (k + 1) (i + N) ω :=
        funext fun ω => liminf_eq_iSup_iInf_of_nat'
      rw [e]
      exact AEMeasurable.iSup fun N => AEMeasurable.iInf fun i => hSm _ _
    have hGint : ∀ k : ℕ, ∫⁻ ω, G k ω ∂P ≤ ENNReal.ofReal (n * ((k : ℝ) + 1) ^ β) := by
      intro k
      refine (lintegral_liminf_le' fun m => hSm _ m).trans ?_
      exact liminf_le_of_frequently_le' (Frequently.of_forall fun m => hSint _ (by positivity) m)
    set H : Ω → ℝ≥0∞ := fun ω => ⨅ k : ℕ, G k ω / ENNReal.ofReal ((k : ℝ) + 1) with hH
    have hHm : AEMeasurable H P := AEMeasurable.iInf fun k => (hGm k).div_const _
    have hHint : ∫⁻ ω, H ω ∂P = 0 := by
      have h1 : ∀ k : ℕ, ∫⁻ ω, H ω ∂P ≤ ENNReal.ofReal (n * ((k : ℝ) + 1) ^ (-(1 - β))) := by
        intro k
        have hk : (0 : ℝ) < k + 1 := by positivity
        refine (lintegral_mono fun ω => iInf_le _ k).trans ?_
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hk).ne')]
        refine (mul_le_mul_left (hGint k) _).trans_eq ?_
        rw [← ENNReal.ofReal_inv_of_pos hk, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [neg_sub, Real.rpow_sub hk, Real.rpow_one, mul_assoc, div_eq_mul_inv]
      have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal (n * ((k : ℝ) + 1) ^ (-(1 - β)))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero, ← mul_zero (n : ℝ)]
        refine ENNReal.tendsto_ofReal (Tendsto.const_mul _ ?_)
        exact (tendsto_rpow_neg_atTop (sub_pos.2 hβ)).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      exact le_antisymm (ge_of_tendsto' h2 h1) zero_le
    have hH0 := (lintegral_eq_zero_iff' hHm).1 hHint
    filter_upwards [hH0, hgood] with ω h1 h2
    have h3 : ENNReal.ofReal (contPart (path T ω) n) ≤ H ω := by
      refine le_iInf fun k => ?_
      have hk : (0 : ℝ) < k + 1 := by positivity
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hk).ne') (Or.inl ENNReal.ofReal_ne_top),
        mul_comm, ← ENNReal.ofReal_mul hk.le]
      exact cont_le_sums h2.1 h2.2.1 h2.2.2 n hk
    rw [h1] at h3
    exact ENNReal.ofReal_eq_zero.1 (le_antisymm h3 zero_le)
  filter_upwards [hgood, ae_all_iff.2 hzero] with ω h hz y
  set x := path T ω with hx
  have hxm := h.2.1
  have hsum : Summable (jumpIn x (Iic y)) := by
    rw [jumpIn_Iic_eq]
    exact summable_jumpIn hxm 0 y zero_le
  have hC : contPart x y = 0 := by
    obtain ⟨n, hn⟩ := exists_nat_ge y
    refine le_antisymm ((contPart_mono hxm hn).trans (hz n)) ?_
    have h0 : contPart x 0 = 0 := by
      have : jumpIn x (Iic 0) = 0 := by
        rw [jumpIn_Iic_eq, jumpIn, Ioc_self, inter_empty, indicator_empty']
      rw [contPart, this, h.2.2]
      simp
    rw [← h0]
    exact contPart_mono hxm zero_le
  have hval : ∑' v, jumpIn x (Iic y) v = T y ω := (sub_eq_zero.1 hC).symm
  have h1 : HasSum (jumpIn x (Iic y)) (T y ω) := hval ▸ hsum.hasSum
  exact (hasSum_subtype_iff_indicator (s := jumps x ∩ Iic y) (f := jump x)).2 h1

/-- **F3(c).** It has no drift: it is the sum of its jumps. -/
theorem f3_lineTime_pure_jump (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ y : ℝ≥0,
      let T : ℝ≥0 → ℝ := fun v => (lineTime (path X ω) v : ℝ)
      HasSum (fun v : (jumps T ∩ Iic y : Set ℝ≥0) => jump T v) (T y) :=
  sub_pure_jump (show 1 / p < 1 by rw [div_lt_one (by linarith [hp.1])]; exact hp.1)
    (f3_lineTime_subordinator hp hX)

end MoT.Pf.S27_F3
