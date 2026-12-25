import IGBlueprint.S24Order

/-! # Proposition 23.4 (e): the averages of an integrable function along a mixing map converge in `L¹` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace MoT.N23.Erg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Ω}

/-- The centred average along the orbit. -/
def dev (P : Measure Ω) (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ range n, f (T^[j] x) - ∫ y, f y ∂P

def Good (P : Measure Ω) (T : Ω → Ω) (f : Ω → ℝ) : Prop :=
  Tendsto (fun n => eLpNorm (dev P T f n) 1 P) atTop (𝓝 0)

lemma integrable_comp_iter (hT : MeasurePreserving T P P) {f : Ω → ℝ} (hf : Integrable f P) (j : ℕ) :
    Integrable (fun x => f (T^[j] x)) P :=
  (hT.iterate j).integrable_comp_of_integrable hf

lemma integrable_dev [IsFiniteMeasure P] (hT : MeasurePreserving T P P) {f : Ω → ℝ} (hf : Integrable f P) (n : ℕ) :
    Integrable (dev P T f n) P :=
  ((integrable_finsetSum _ fun j _ => integrable_comp_iter hT hf j).const_mul _).sub (integrable_const _)

lemma dev_add {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (n : ℕ) :
    dev P T (f + g) n = dev P T f n + dev P T g n := by
  funext x
  simp only [dev, Pi.add_apply, sum_add_distrib, integral_add hf hg]
  ring

lemma good_add [IsFiniteMeasure P] (hT : MeasurePreserving T P P) {f g : Ω → ℝ} (hf : Integrable f P)
    (hg : Integrable g P) (Gf : Good P T f) (Gg : Good P T g) : Good P T (f + g) := by
  have h := Tendsto.add Gf Gg
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
  rw [dev_add hf hg]
  exact eLpNorm_add_le (integrable_dev hT hf n).aestronglyMeasurable
    (integrable_dev hT hg n).aestronglyMeasurable le_rfl

/-- A square average of a sequence whose two point function depends on the gap and tends to zero tends to zero. -/
lemma sq_average (a : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (ha : ∀ i j, a i j = c (Nat.dist i j))
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, a i j) atTop (𝓝 0) := by
  have habs : Tendsto (fun k => |c k|) atTop (𝓝 0) := by simpa using hc.abs
  have hces := habs.cesaro.const_mul (2 : ℝ)
  rw [mul_zero] at hces
  refine squeeze_zero_norm (fun n => ?_) hces
  have row : ∀ i ∈ range n, ∑ j ∈ range n, |a i j| ≤ 2 * ∑ k ∈ range n, |c k| := by
    intro i hi
    rw [mem_range] at hi
    have h1 : ∑ j ∈ range i, |a i j| ≤ ∑ k ∈ range n, |c k| := by
      have e : ∑ j ∈ range i, |a i j| = ∑ j ∈ range i, |c (i - 1 - j + 1)| := by
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [ha, Nat.dist_eq_sub_of_le_right hj.le]
        congr 2; omega
      rw [e, sum_range_reflect (fun k => |c (k + 1)|) i]
      have := sum_range_succ' (fun k => |c k|) i
      have h2 : ∑ k ∈ range (i + 1), |c k| ≤ ∑ k ∈ range n, |c k| :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => abs_nonneg _
      linarith [abs_nonneg (c 0)]
    have h2 : ∑ j ∈ Ico i n, |a i j| ≤ ∑ k ∈ range n, |c k| := by
      have e : ∑ j ∈ Ico i n, |a i j| = ∑ k ∈ range (n - i), |c k| := by
        rw [sum_Ico_eq_sum_range]
        refine sum_congr rfl fun k _ => ?_
        rw [ha, Nat.dist_eq_sub_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [e]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => abs_nonneg _
    rw [← sum_range_add_sum_Ico _ hi.le]
    linarith
  have tot : |∑ i ∈ range n, ∑ j ∈ range n, a i j| ≤ (n : ℝ) * (2 * ∑ k ∈ range n, |c k|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans (row i hi)).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹ ^ 2)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans_eq ?_
  field_simp

lemma good_indicator [IsProbabilityMeasure P] (hT : MeasurePreserving T P P)
    (hmix : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)))
    {s : Set Ω} (hs : MeasurableSet s) (b : ℝ) : Good P T (s.indicator fun _ => b) := by
  set g : Ω → ℝ := fun x => s.indicator (fun _ => b) x - P.real s * b with hg
  have hint : ∫ y, s.indicator (fun _ => b) y ∂P = P.real s * b := by
    rw [integral_indicator_const b hs, smul_eq_mul]
  have hgb : ∀ x, ‖g x‖ ≤ ‖b‖ + ‖P.real s * b‖ := fun x =>
    (norm_sub_le _ _).trans (add_le_add (norm_indicator_le_norm_self _ _) le_rfl)
  have hgm : Measurable g := (measurable_const.indicator hs).sub_const _
  have hgi : ∀ i j : ℕ, Integrable (fun x => g (T^[i] x) * g (T^[j] x)) P := fun i j => by
    refine Integrable.of_bound ((hgm.comp (hT.measurable.iterate i)).mul
      (hgm.comp (hT.measurable.iterate j))).aestronglyMeasurable
      ((‖b‖ + ‖P.real s * b‖) * (‖b‖ + ‖P.real s * b‖)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul (hgb _) (hgb _) (norm_nonneg _) (by positivity)
  set c : ℕ → ℝ := fun k => ∫ x, g x * g (T^[k] x) ∂P with hc
  have hcform : ∀ k, c k = b ^ 2 * (P.real (s ∩ (T^[k]) ⁻¹' s) - P.real s * P.real s) := by
    intro k
    have hk := hT.iterate k
    have hsk : MeasurableSet ((T^[k]) ⁻¹' s) := hs.preimage hk.measurable
    have hpre : P.real ((T^[k]) ⁻¹' s) = P.real s := by
      simp only [measureReal_def, hk.measure_preimage hs.nullMeasurableSet]
    have e : (fun x => g x * g (T^[k] x)) = fun x =>
        (s ∩ (T^[k]) ⁻¹' s).indicator (fun _ => b ^ 2) x - s.indicator (fun _ => P.real s * b ^ 2) x
          - ((T^[k]) ⁻¹' s).indicator (fun _ => P.real s * b ^ 2) x + (P.real s) ^ 2 * b ^ 2 := by
      funext x
      by_cases h1 : x ∈ s <;> by_cases h2 : T^[k] x ∈ s <;> simp [hg, h1, h2] <;> ring
    have i1 : Integrable ((s ∩ (T^[k]) ⁻¹' s).indicator fun _ => b ^ 2) P :=
      (integrable_const _).indicator (hs.inter hsk)
    have i2 : Integrable (s.indicator fun _ => P.real s * b ^ 2) P := (integrable_const _).indicator hs
    have i3 : Integrable (((T^[k]) ⁻¹' s).indicator fun _ => P.real s * b ^ 2) P :=
      (integrable_const _).indicator hsk
    have i12 : Integrable (fun x => (s ∩ (T^[k]) ⁻¹' s).indicator (fun _ => b ^ 2) x
        - s.indicator (fun _ => P.real s * b ^ 2) x) P := i1.sub i2
    have i123 : Integrable (fun x => (s ∩ (T^[k]) ⁻¹' s).indicator (fun _ => b ^ 2) x
        - s.indicator (fun _ => P.real s * b ^ 2) x
        - ((T^[k]) ⁻¹' s).indicator (fun _ => P.real s * b ^ 2) x) P := i12.sub i3
    simp only [hc]
    rw [e, integral_add i123 (integrable_const _), integral_sub i12 i3, integral_sub i1 i2,
      integral_indicator_const _ (hs.inter hsk), integral_indicator_const _ hs, integral_indicator_const _ hsk,
      integral_const, probReal_univ, hpre]
    simp only [smul_eq_mul]
    ring
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have h := ((hmix s s hs hs).sub_const (P.real s * P.real s)).const_mul (b ^ 2)
    rw [sub_self, mul_zero] at h
    exact h.congr fun k => (hcform k).symm
  have hcov : ∀ i j, ∫ x, g (T^[i] x) * g (T^[j] x) ∂P = c (Nat.dist i j) := by
    have key : ∀ i k : ℕ, ∫ x, g (T^[i] x) * g (T^[i + k] x) ∂P = c k := by
      intro i k
      have hi := hT.iterate i
      have hm : Measurable fun y => g y * g (T^[k] y) := hgm.mul (hgm.comp (hT.measurable.iterate k))
      have e := integral_map (μ := P) hi.measurable.aemeasurable (f := fun y => g y * g (T^[k] y))
        hm.aestronglyMeasurable
      rw [hi.map_eq] at e
      simp only [hc]
      rw [e]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [add_comm i k, Function.iterate_add_apply]
    intro i j
    rcases le_total i j with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.dist_eq_sub_of_le h, Nat.add_sub_cancel_left, key]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.dist_eq_sub_of_le_right h, Nat.add_sub_cancel_left, ← key j k]
      simp only [mul_comm]
  have hsq := sq_average (fun i j => ∫ x, g (T^[i] x) * g (T^[j] x) ∂P) c hcov hc0
  have hdev : ∀ n, 0 < n → ∀ x, dev P T (s.indicator fun _ => b) n x = (n : ℝ)⁻¹ * ∑ j ∈ range n, g (T^[j] x) := by
    intro n hn x
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [dev, hint, hg, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [mul_sub, inv_mul_cancel_left₀ hn']
  have hL2 : ∀ n, 0 < n → eLpNorm (dev P T (s.indicator fun _ => b) n) 2 P ^ 2 = ENNReal.ofReal
      ((n : ℝ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, ∫ x, g (T^[i] x) * g (T^[j] x) ∂P) := by
    intro n hn
    have hm : MemLp (dev P T (s.indicator fun _ => b) n) 2 P := by
      rw [show dev P T (s.indicator fun _ => b) n = fun x => (n : ℝ)⁻¹ * ∑ j ∈ range n, g (T^[j] x) from
        funext (hdev n hn)]
      have hj : ∀ j ∈ range n, MemLp (fun x => g (T^[j] x)) 2 P := fun j _ =>
        MemLp.of_bound (hgm.comp (hT.measurable.iterate j)).aestronglyMeasurable (‖b‖ + ‖P.real s * b‖)
          (Eventually.of_forall fun x => hgb (T^[j] x))
      exact (memLp_finsetSum (range n) hj).const_mul (n : ℝ)⁻¹
    have e : ∫ x, ‖dev P T (s.indicator fun _ => b) n x‖ ^ 2 ∂P
        = (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, ∫ x, g (T^[i] x) * g (T^[j] x) ∂P := by
      have e1 : (fun x => ‖dev P T (s.indicator fun _ => b) n x‖ ^ 2)
          = fun x => (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, g (T^[i] x) * g (T^[j] x) := by
        funext x
        rw [hdev n hn, Real.norm_eq_abs, sq_abs, mul_pow, sq (∑ j ∈ range n, g (T^[j] x)), sum_mul_sum]
      rw [e1, integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hgi i j]
      exact congrArg _ (sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hgi i j)
    rw [← e]
    clear e
    revert hm
    generalize dev P T (s.indicator fun _ => b) n = d
    intro hm
    rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    have h0 : 0 ≤ ∫ x, ‖d x‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have h2 : Tendsto (fun n => eLpNorm (dev P T (s.indicator fun _ => b) n) 2 P ^ 2) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hsq
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hL2 n hn).symm
  have h3 : Tendsto (fun n => eLpNorm (dev P T (s.indicator fun _ => b) n) 2 P) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0 |>.comp h2
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n => ?_
  exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    (integrable_dev hT ((integrable_const b).indicator hs) n).aestronglyMeasurable

/-- **The `L¹` ergodic theorem for a mixing map.** -/
theorem good_of_mixing [IsProbabilityMeasure P] (hT : MeasurePreserving T P P)
    (hmix : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)))
    {f : Ω → ℝ} (hf : Integrable f P) : Good P T f := by
  have hsimple : ∀ g : SimpleFunc Ω ℝ, Integrable g P ∧ Good P T g := by
    intro g
    induction g using SimpleFunc.induction with
    | @const b s hs =>
      have e : ⇑(SimpleFunc.piecewise _ hs (SimpleFunc.const Ω b) (SimpleFunc.const Ω 0))
          = s.indicator fun _ => b := by
        funext x
        simp [Set.indicator, Set.piecewise]
      rw [e]
      exact ⟨(integrable_const b).indicator hs, good_indicator hT hmix hs b⟩
    | add _ h1 h2 =>
      rw [SimpleFunc.coe_add]
      exact ⟨h1.1.add h2.1, good_add hT h1.1 h2.1 h1.2 h2.2⟩
  rw [Good, ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h4 : (0 : ℝ≥0∞) < ε / 4 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨g, hg, _⟩ := (memLp_one_iff_integrable.2 hf).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top h4.ne'
  obtain ⟨hgi, hgG⟩ := hsimple g
  have hd : Integrable (f - ⇑g) P := hf.sub hgi
  have hbound : ∀ n, eLpNorm (dev P T (f - ⇑g) n) 1 P ≤ ε / 4 + ε / 4 := by
    intro n
    have hI : eLpNorm (fun _ : Ω => ∫ y, (f - ⇑g) y ∂P) 1 P ≤ ε / 4 := by
      rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow, mul_one]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm]
      exact hg.le
    have hA : eLpNorm (fun x => (n : ℝ)⁻¹ * ∑ j ∈ range n, (f - ⇑g) (T^[j] x)) 1 P ≤ ε / 4 := by
      have e : (fun x => (n : ℝ)⁻¹ * ∑ j ∈ range n, (f - ⇑g) (T^[j] x))
          = (n : ℝ)⁻¹ • ∑ j ∈ range n, fun x => (f - ⇑g) (T^[j] x) := by
        funext x
        simp [Finset.sum_apply]
      rw [e, eLpNorm_const_smul]
      have hs : eLpNorm (∑ j ∈ range n, fun x => (f - ⇑g) (T^[j] x)) 1 P ≤ n * (ε / 4) := by
        refine (eLpNorm_sum_le (fun j _ => (integrable_comp_iter hT hd j).aestronglyMeasurable) le_rfl).trans ?_
        refine (sum_le_sum fun j _ => ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
        exact (eLpNorm_comp_measurePreserving hd.aestronglyMeasurable (hT.iterate j)).le.trans hg.le
      refine (mul_le_mul_right hs _).trans ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast,
        ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n), one_mul]
    have hAm : AEStronglyMeasurable (fun x => (n : ℝ)⁻¹ * ∑ j ∈ range n, (f - ⇑g) (T^[j] x)) P :=
      ((integrable_finsetSum _ fun j _ => integrable_comp_iter hT hd j).const_mul _).aestronglyMeasurable
    exact (eLpNorm_sub_le hAm aestronglyMeasurable_const le_rfl).trans (add_le_add hA hI)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hgG (ε / 2) (ENNReal.half_pos hε.ne')] with n hn
  have e : f = (f - ⇑g) + ⇑g := (sub_add_cancel f g).symm
  calc eLpNorm (dev P T f n) 1 P = eLpNorm (dev P T (f - ⇑g) n + dev P T g n) 1 P := by
        rw [← dev_add hd hgi, ← e]
    _ ≤ eLpNorm (dev P T (f - ⇑g) n) 1 P + eLpNorm (dev P T g n) 1 P :=
        eLpNorm_add_le (integrable_dev hT hd n).aestronglyMeasurable
          (integrable_dev hT hgi n).aestronglyMeasurable le_rfl
    _ ≤ (ε / 4 + ε / 4) + ε / 2 := add_le_add (hbound n) hn
    _ = ε := by
        have h : ε / 4 + ε / 4 = ε / 2 := by
          rw [ENNReal.div_add_div_same, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
        rw [h, ENNReal.add_halves]

end MoT.N23.Erg
