import MoT.Num.N30_OnePoint

/-!
# The one-point bound before time one

`one_pt`: (eq:fastgreen) at time one: the one-point bound with the additional factor `exp(-δ|z|²)`, by the strong Markov property at the first time at which the driver is
of the order of `|z|`. `far_pt`: the trace until time one leaves the ball of radius `R` with probability at most `C exp(-δR²)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.S29N0 MoT.S04B2

variable {K : ℝ}

/-- The image of `z` at the first hit of `-m`, as a function of the stopped driver. -/
def Zm (m : ℝ) (z : ℂ) (u : HalfPath) : ℂ := QuantumZipper.fwdMap (fun s : ℝ => u s.toNNReal - u 0) (hit m u) z

theorem measurable_Zm (m : ℝ) (z : ℂ) : Measurable (Zm m z) :=
  (InteractingSLE.Exist.StagedLaw.measurable_fwdMap_param (W := fun (u : HalfPath) (s : ℝ) => u s.toNNReal - u 0) (τ := fun u => (hit m u : ℝ)) (y := fun _ => z)
    (fun u => (u.continuous.comp continuous_real_toNNReal).sub continuous_const)
    (fun t => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)) (fun u => by simp)
    (measurable_coe_nnreal_real.comp (measurable_hit m)) (fun u => (hit m u).coe_nonneg) measurable_const).1

theorem Zm_eq {m : ℝ} (z : ℂ) {w : HalfPath} (hw : w ∈ Dr) (hh : w ∈ Hits m) : Zm m z (stp m w) = (ofW w).centered (hit m w) z := by
  have h0 : (w : HalfPath) 0 = 0 := (drives_crv hw).zero
  unfold Zm
  rw [hit_stp hh]
  refine Ito.fwdMap_congr_of_eqOn fun s hs => ?_
  have hs1 : s.toNNReal ≤ hit m w := Real.toNNReal_le_iff_le_coe.2 hs.2
  simp only [stp_apply]
  rw [min_eq_left hs1, min_eq_left zero_le, h0, sub_zero]
  rfl

theorem tail_pst {m : ℝ} {w : HalfPath} (hw : w ∈ Dr) (hh : w ∈ Hits m) : (tail (ofW w) (hit m w)).η = (ofW (pst m w)).η := by
  have h1 := drives_tail (drives_crv hw) (hit m w)
  have h2 := drW_mem h1
  have h3 : drW h1 = pst m w := by
    ext u
    rw [pst_apply]
    show w (hit m w + u) - w (hit m w) = _
    rw [at_hit hh]; ring
  rw [h3] at h2
  have h4 := drives_crv h2.1
  rw [h2.2] at h4
  exact (h1.unique h4 0).1

/-- The first time at which the driver has absolute value `A`. -/
theorem first_exit {w : HalfPath} (h0 : w 0 = 0) {A : ℝ} (hA : 0 < A) {s : ℝ≥0} (hs : ∃ t ≤ s, A < |w t|) :
    ∃ m, |m| = A ∧ w ∈ Hits m ∧ hit m w ≤ s ∧ ∀ t ≤ hit m w, |w t| ≤ A := by
  obtain ⟨t₀, ht₀, h1⟩ := hs
  have hc : Continuous fun t => |w t| := w.continuous.abs
  have hK : IsCompact (Icc 0 s ∩ {t | A ≤ |w t|}) := isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  obtain ⟨T, ⟨hT1, hT2⟩, hT⟩ := hK.exists_isLeast ⟨t₀, ⟨zero_le, ht₀⟩, h1.le⟩
  have below : ∀ t < T, |w t| < A := fun t ht => by
    by_contra h
    exact absurd (hT ⟨⟨zero_le, ht.le.trans hT1.2⟩, not_lt.1 h⟩) (not_le.2 ht)
  have hT0 : 0 < T := by
    rcases (zero_le : 0 ≤ T).eq_or_lt with h | h
    · rw [← h] at hT2
      have hT2 : A ≤ |w 0| := hT2
      rw [h0, abs_zero] at hT2; linarith
    · exact h
  have hle : |w T| ≤ A := by
    have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
    exact le_of_tendsto (hc.continuousWithinAt (s := Iio T)) (eventually_mem_nhdsWithin.mono fun t ht => (below t ht).le)
  have he : |w T| = A := le_antisymm hle hT2
  have hmem : w ∈ Hits (-w T) := ⟨T, (neg_neg _).symm⟩
  have hhit : hit (-w T) w = T := by
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) (neg_neg _).symm) (le_csInf ⟨T, (neg_neg _).symm⟩ fun t ht => ?_)
    by_contra h
    have h2 := below t (not_le.1 h)
    rw [show w t = w T from ht.trans (neg_neg _), he] at h2
    exact lt_irrefl _ h2
  refine ⟨-w T, by rw [abs_neg, he], hmem, hhit.le.trans hT1.2, fun t ht => ?_⟩
  rw [hhit] at ht
  rcases ht.eq_or_lt with rfl | h
  · exact hle
  · exact (below t h).le

/-- **The one-point bound before time one.** -/
theorem one_pt (h4 : 4 < K) (h8 : K < 8) : ∃ C c₁ δ : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < δ ∧ ∀ z : ℂ, 0 < z.im → ∀ r, 0 < r → r ≤ c₁ * z.im →
    PK K {w | ∃ s : ℝ≥0, s ≤ 1 ∧ dist z ((ofW w).η s) < r} ≤
      ENNReal.ofReal (C * (r / z.im) ^ (1 - K / 8) * (z.im / ‖z‖) ^ (8 / K - 1) * Real.exp (-(δ * ‖z‖ ^ 2))) := by
  obtain ⟨C, c₁, hC, hc, hc1, H⟩ := all_time h4 h8
  have hK : 0 < K := by linarith
  have ha : 0 < 1 - K / 8 := by linarith
  have hb : 0 < 8 / K - 1 := by rw [sub_pos, lt_div_iff₀ hK]; linarith
  set α := 1 - K / 8
  set β := 8 / K - 1
  set δ : ℝ := 1 / (8 * K * 192 ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨4 * (C * 4 ^ α * 2 ^ β) * Real.exp (δ * 64 ^ 2) + C * Real.exp (δ * 64 ^ 2), c₁ / 4, δ, by positivity, by positivity, by linarith, hδ0, fun z hz r hr hrz => ?_⟩
  have hR0 : 0 < ‖z‖ := hz.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  have hzR : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  set P := (r / z.im) ^ α * (z.im / ‖z‖) ^ β with hP
  have hP0 : 0 ≤ P := by positivity
  rcases le_or_gt ‖z‖ 64 with hR | hR
  · refine (measure_mono fun w hw => ?_).trans ((H z hz r hr (by linarith [mul_pos hc hz])).trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨s, -, h⟩ := hw; exact ⟨s, h⟩
    · have h1 : 1 ≤ Real.exp (δ * 64 ^ 2) * Real.exp (-(δ * ‖z‖ ^ 2)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        nlinarith [mul_nonneg hδ0.le (show 0 ≤ (64 : ℝ) ^ 2 - ‖z‖ ^ 2 by nlinarith)]
      calc C * (r / z.im) ^ α * (z.im / ‖z‖) ^ β = C * P * 1 := by rw [hP]; ring
        _ ≤ C * P * (Real.exp (δ * 64 ^ 2) * Real.exp (-(δ * ‖z‖ ^ 2))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ C * P * (Real.exp (δ * 64 ^ 2) * Real.exp (-(δ * ‖z‖ ^ 2))) +
            4 * (C * 4 ^ α * 2 ^ β) * Real.exp (δ * 64 ^ 2) * P * Real.exp (-(δ * ‖z‖ ^ 2)) := le_add_of_nonneg_right (by positivity)
        _ = _ := by rw [hP]; ring
  -- far points
  set A : ℝ := (‖z‖ / 4 - 8) / 24 with hAd
  have hA192 : ‖z‖ / 192 ≤ A := by rw [hAd]; linarith
  have hA0 : 0 < A := by linarith
  have hAR : 4 * (24 * A + 8) ≤ ‖z‖ := by rw [hAd]; linarith
  set B : ℝ≥0∞ := ENNReal.ofReal (C * 4 ^ α * 2 ^ β * P) with hB
  set F : ℝ → Set (HalfPath × HalfPath) := fun m => {q | (hit m q.1 ≤ 1 ∧ z.im / 2 ≤ (Zm m z q.1).im ∧ (Zm m z q.1).im ≤ z.im ∧ ‖z‖ / 2 ≤ ‖Zm m z q.1‖) ∧
    ∃ s : ℝ≥0, dist (Zm m z q.1) ((ofW q.2).η s) < 2 * r} with hF
  have hFm : ∀ m, MeasurableSet (F m) := fun m => by
    have z1 : Measurable fun q : HalfPath × HalfPath => Zm m z q.1 := (measurable_Zm m z).comp measurable_fst
    refine MeasurableSet.inter ?_ ((z1.prodMk measurable_snd) (meas_near (2 * r)))
    exact (measurableSet_le ((measurable_hit m).comp measurable_fst) measurable_const).inter
      ((measurableSet_le measurable_const (Complex.measurable_im.comp z1)).inter ((measurableSet_le (Complex.measurable_im.comp z1) measurable_const).inter
        (measurableSet_le measurable_const z1.norm)))
  have inner : ∀ m u, ∫⁻ y, (F m).indicator 1 (u, y) ∂PK K ≤ {u | hit m u ≤ 1}.indicator (fun _ => B) u := by
    intro m u
    by_cases hu : hit m u ≤ 1 ∧ z.im / 2 ≤ (Zm m z u).im ∧ (Zm m z u).im ≤ z.im ∧ ‖z‖ / 2 ≤ ‖Zm m z u‖
    · rw [indicator_of_mem (show u ∈ {u | hit m u ≤ 1} from hu.1)]
      have hy0 : 0 < (Zm m z u).im := by linarith [hu.2.1]
      have e : ∀ y, (F m).indicator (1 : HalfPath × HalfPath → ℝ≥0∞) (u, y) = {w : HalfPath | ∃ s : ℝ≥0, dist (Zm m z u) ((ofW w).η s) < 2 * r}.indicator 1 y := by
        intro y
        by_cases hy : y ∈ {w : HalfPath | ∃ s : ℝ≥0, dist (Zm m z u) ((ofW w).η s) < 2 * r}
        · rw [indicator_of_mem hy, indicator_of_mem (show (u, y) ∈ F m from ⟨hu, hy⟩)]; rfl
        · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy h.2]
      simp only [e]
      have hmm : MeasurableSet {w : HalfPath | ∃ s : ℝ≥0, dist (Zm m z u) ((ofW w).η s) < 2 * r} :=
        (measurable_const.prodMk measurable_id) (meas_near (2 * r))
      rw [lintegral_indicator_one hmm]
      refine (H _ hy0 _ (by linarith) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · have := mul_le_mul_of_nonneg_left hu.2.1 hc.le; linarith
      · have h1 : 2 * r / (Zm m z u).im ≤ 4 * (r / z.im) := by
          rw [div_le_iff₀ hy0]
          have : 4 * (r / z.im) * (z.im / 2) = 2 * r := by field_simp; ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left hu.2.1 (by positivity)
        have h2 : (Zm m z u).im / ‖Zm m z u‖ ≤ 2 * (z.im / ‖z‖) := by
          rw [div_le_iff₀ (by linarith [hu.2.2.2])]
          have : 2 * (z.im / ‖z‖) * (‖z‖ / 2) = z.im := by field_simp
          calc _ ≤ z.im := hu.2.2.1
            _ = _ := this.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hu.2.2.2 (by positivity)
        have h3 := Real.rpow_le_rpow (by positivity) h1 ha.le
        have h4 := Real.rpow_le_rpow (by positivity) h2 hb.le
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h3 h4
        calc _ ≤ C * (4 ^ α * (r / z.im) ^ α) * (2 ^ β * (z.im / ‖z‖) ^ β) := by gcongr
          _ = _ := by rw [hP]; ring
    · have e : ∀ y, (F m).indicator (1 : HalfPath × HalfPath → ℝ≥0∞) (u, y) = 0 := fun y => indicator_of_notMem (fun h => hu h.1) _
      simp only [e, lintegral_zero]
      exact zero_le
  set Q : ℝ≥0∞ := PK K {w | ∃ s : ℝ≥0, s ≤ 1 ∧ A / 2 < |w s|} with hQ
  have each : ∀ m, |m| = A → ∫⁻ w in Hits m, (F m).indicator 1 (stp m w, pst m w) ∂PK K ≤ B * Q := by
    intro m hm
    rw [lintegral_parts K 0 m (Φ := (F m).indicator 1) (measurable_one.indicator (hFm m))]
    refine (lintegral_mono fun w => inner m (stp m w)).trans ?_
    have hs : MeasurableSet {w | hit m (stp m w) ≤ 1} := measurableSet_le ((measurable_hit m).comp (measurable_stp m)) measurable_const
    have e : (fun w => {u | hit m u ≤ 1}.indicator (fun _ => B) (stp m w)) = {w | hit m (stp m w) ≤ 1}.indicator fun _ => B := by
      funext w; by_cases h : hit m (stp m w) ≤ 1
      · rw [indicator_of_mem (show w ∈ {w | hit m (stp m w) ≤ 1} from h), indicator_of_mem (show stp m w ∈ {u | hit m u ≤ 1} from h)]
      · rw [indicator_of_notMem (show w ∉ {w | hit m (stp m w) ≤ 1} from h), indicator_of_notMem (show stp m w ∉ {u | hit m u ≤ 1} from h)]
    rw [e, lintegral_indicator_const hs, Measure.restrict_apply hs]
    refine mul_le_mul' le_rfl (measure_mono fun w hw => ?_)
    have h1 : hit m (stp m w) ≤ 1 := hw.1
    rw [hit_stp hw.2] at h1
    refine ⟨_, h1, ?_⟩
    rw [at_hit hw.2, abs_neg, hm]; linarith
  have cover : PK K {w | ∃ s : ℝ≥0, s ≤ 1 ∧ dist z ((ofW w).η s) < r} ≤ B * Q + B * Q := by
    have h1 : ∀ m, ∫⁻ w in Hits m, (F m).indicator 1 (stp m w, pst m w) ∂PK K = PK K ({w | (stp m w, pst m w) ∈ F m} ∩ Hits m) := fun m => by
      have hs : MeasurableSet {w | (stp m w, pst m w) ∈ F m} := ((measurable_stp m).prodMk (measurable_pst m)) (hFm m)
      have e : (fun w => (F m).indicator (1 : HalfPath × HalfPath → ℝ≥0∞) (stp m w, pst m w)) = {w | (stp m w, pst m w) ∈ F m}.indicator 1 := rfl
      rw [e, lintegral_indicator_one hs, Measure.restrict_apply hs]
    refine le_trans ?_ (add_le_add ((h1 A).symm.le.trans (each A (abs_of_pos hA0))) ((h1 (-A)).symm.le.trans (each (-A) (by rw [abs_neg, abs_of_pos hA0]))))
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [ae_Dr h4] with w hw
    rintro ⟨s, hs, hd⟩
    have h := drives_crv hw
    have h0 : w 0 = 0 := h.zero
    have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast hs
    have hex : ∃ t ≤ s, A < |w t| := by
      by_contra hn
      push Not at hn
      have h2 := eta_ball h (T := s) (A := A) hn
      have h3 : √(s : ℝ) ≤ 1 := Real.sqrt_le_one.2 hs1
      rw [dist_eq_norm] at hd
      have h4 := norm_sub_norm_le z ((ofW w).η s)
      have h5 : r ≤ z.im / 4 := by nlinarith
      linarith
    obtain ⟨m, hm, hmH, hms, hmb⟩ := first_exit h0 hA0 hex
    have h1 : hit m w ≤ 1 := hms.trans hs
    obtain ⟨n1, n2⟩ := near_step h h1 (A := A) hmb hz hAR
    have hgood : (stp m w, pst m w) ∈ F m := by
      refine ⟨?_, s - hit m w, ?_⟩
      · simp only [hit_stp hmH, Zm_eq z hw hmH]; exact ⟨h1, n1⟩
      · simp only [Zm_eq z hw hmH]
        rw [← tail_pst hw hmH]
        refine n2 r (by nlinarith) _ ?_
        rwa [add_tsub_cancel_of_le hms]
    rcases abs_eq hA0.le |>.1 hm with rfl | rfl
    · exact Or.inl ⟨hgood, hmH⟩
    · exact Or.inr ⟨hgood, hmH⟩
  have hQb : Q ≤ ENNReal.ofReal (2 * Real.exp (-(δ * ‖z‖ ^ 2))) := by
    refine (drv_tail hK (half_pos hA0)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    have h1 : (‖z‖ / 192) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hA192 2
    have h2 : δ * ‖z‖ ^ 2 = (‖z‖ / 192) ^ 2 / (8 * K) := by rw [hδ]; field_simp
    have h3 : (A / 2) ^ 2 / (2 * K) = A ^ 2 / (8 * K) := by field_simp; ring
    rw [neg_div, neg_le_neg_iff, h2, h3]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  refine cover.trans ?_
  rw [← two_mul]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hQb)).trans ?_
  rw [hB, ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ Real.exp (δ * 64 ^ 2) := Real.one_le_exp (by positivity)
  have hX : 0 ≤ 4 * (C * 4 ^ α * 2 ^ β) * P * Real.exp (-(δ * ‖z‖ ^ 2)) := by positivity
  have hY : 0 ≤ C * Real.exp (δ * 64 ^ 2) * P * Real.exp (-(δ * ‖z‖ ^ 2)) := by positivity
  calc _ = 4 * (C * 4 ^ α * 2 ^ β) * P * Real.exp (-(δ * ‖z‖ ^ 2)) * 1 := by ring
    _ ≤ 4 * (C * 4 ^ α * 2 ^ β) * P * Real.exp (-(δ * ‖z‖ ^ 2)) * Real.exp (δ * 64 ^ 2) := mul_le_mul_of_nonneg_left h1 hX
    _ ≤ _ := le_add_of_nonneg_right hY
    _ = _ := by rw [hP]; ring

/-- The chord is far away before time one. -/
theorem far_pt (h4 : 4 < K) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ R : ℝ, 0 ≤ R →
    PK K {w | ∃ s : ℝ≥0, s ≤ 1 ∧ R ≤ ‖(ofW w).η s‖} ≤ ENNReal.ofReal (C * Real.exp (-(δ * R ^ 2))) := by
  have hK : 0 < K := by linarith
  set δ : ℝ := 1 / (2 * K * 192 ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨2 + Real.exp (δ * 64 ^ 2), δ, by positivity, hδ0, fun R hR0 => ?_⟩
  rcases le_or_gt R 64 with hR | hR
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ Real.exp (δ * 64 ^ 2) * Real.exp (-(δ * R ^ 2)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith [mul_nonneg hδ0.le (show 0 ≤ (64 : ℝ) ^ 2 - R ^ 2 by nlinarith)]
    nlinarith [Real.exp_pos (-(δ * R ^ 2))]
  have hA0 : 0 < R / 192 := by linarith
  refine le_trans (measure_mono_ae ?_) ((drv_tail hK hA0).trans (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [ae_Dr h4] with w hw
    rintro ⟨s, hs, hd⟩
    by_contra hn
    have hn' : ∀ t ≤ s, |w t| ≤ R / 192 := fun t ht => by
      by_contra h; exact hn ⟨t, ht.trans hs, not_le.1 h⟩
    have h2 := eta_ball (drives_crv hw) (T := s) hn'
    have h3 : √(s : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by exact_mod_cast hs)
    linarith
  · have e : -(R / 192) ^ 2 / (2 * K) = -(δ * R ^ 2) := by rw [hδ]; field_simp
    rw [e]
    nlinarith [Real.exp_pos (-(δ * R ^ 2)), Real.exp_pos (δ * 64 ^ 2), mul_pos (Real.exp_pos (-(δ * R ^ 2))) (Real.exp_pos (δ * 64 ^ 2))]

end MoT.N30
