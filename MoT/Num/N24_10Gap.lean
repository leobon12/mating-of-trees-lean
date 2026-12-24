import MoT.Num.N24_10Def
import IGBlueprint.Lib.N49_2FinTim
import IGBlueprint.Lib.N49_1FinLaw
import IGBlueprint.Lib.N25_1Fin

/-!
# 24.10: the angle between the tip and the mark reaches a small level soon

`level_det`, no probability: a path `Y` with the drift `a cot(Y/2)` and a small noise, started below the small level `x`, is at the level `x` before the time
`t₀`, and the integral of the cotangent is small until then. `noise_small`: the noise of the branch of the filling towards `u` is small for a short time,
uniformly in the target `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real NNReal ENNReal

namespace MoT.Num.N24_10

open IGBlueprint.Lib.N49_1Fin (RT Fine arg_mem' measurable_RT radial_law i1)
open IGBlueprint.Lib.N36_2Fin.Rad (cw legal_cw)
open IGBlueprint.Lib.N49_2Fin (hitT hit_mem hit_le)
open IGBlueprint.Lib.N21_1Pair (codeNoise continuous_codeNoise codeNoise_zero measurable_codeNoise)

theorem cot_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x ≤ 1) : x⁻¹ ≤ Real.cot (y / 2) := by
  have h1 : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  have h2 : Real.sin (y / 2) ≤ y / 2 := Real.sin_le (by linarith)
  have h3 : 1 / 2 ≤ Real.cos (y / 2) := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := y / 2)]
  rw [Real.cot_eq_cos_div_sin, le_div_iff₀ h1]
  have h4 : x⁻¹ * y ≤ 1 := by rw [inv_mul_le_iff₀ (hy.trans_le hyx)]; linarith
  have h5 : 0 < x⁻¹ := inv_pos.2 (hy.trans_le hyx)
  nlinarith

/-- A gap which starts below the small level `x` reaches this level before the time `t₀`, if its noise is at most `n` until then; the integral of the cotangent is small until it does. -/
theorem level_det {Y : Angle} {N : ℝ≥0 → ℝ} {a n x : ℝ} {t₀ : ℝ≥0} (hc : Continuous Y) (hm : ∀ t, Y t ∈ Icc 0 (2 * π)) (hn : ∀ t, noCollisionTime Y t)
    (ha : 0 < a) (he : ∀ t, Y t = Y 0 + a * cotInt Y t + N t) (hN : ∀ t ≤ t₀, |N t| ≤ n) (hx1 : x ≤ 1) (hx0 : Y 0 < x)
    (ht1 : t₀ ≤ 1) (hs : 2 * x * (x + n) < a * t₀) :
    hitT (fun t => Y t - Y 0) (x - Y 0) < t₀ ∧ Y (hitT (fun t => Y t - Y 0) (x - Y 0)) = x ∧
      ∀ t ≤ hitT (fun t => Y t - Y 0) (x - Y 0), 0 ≤ cotInt Y t ∧ cotInt Y t ≤ (x + n) / a := by
  set T := hitT (fun t => Y t - Y 0) (x - Y 0) with hT
  have hx : 0 < x := (hm 0).1.trans_lt hx0
  have hyc : Continuous fun t => Y t - Y 0 := hc.sub continuous_const
  have hy0 : Y 0 - Y 0 = 0 := sub_self _
  have hℓ : 0 < x - Y 0 := by linarith
  have hbel : ∀ t < T, Y t < x := fun t ht => by
    by_contra h
    exact absurd ((hit_le hyc hy0 hℓ).2 (Or.inr ⟨t, le_rfl, by linarith⟩)) (not_le.2 ht)
  have hint : ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot (Y u.toNNReal / 2)) volume 0 t := fun t =>
    GapContraction.intervalIntegrable_cot hc (hn t)
  have hlow : ∀ t ≤ T, (t : ℝ) * x⁻¹ ≤ cotInt Y t := fun t ht => by
    have h1 : ∫ _ in (0 : ℝ)..t, x⁻¹ = (t : ℝ) * x⁻¹ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← h1]
    refine intervalIntegral.integral_mono_ae_restrict t.coe_nonneg intervalIntegrable_const (hint t) ?_
    have h2 := (hn t).1
    have h3 : ∀ᵐ u ∂volume.restrict (Icc 0 (t : ℝ)), u ∈ Icc 0 (t : ℝ) ∧ u ≠ t :=
      (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae (by simp [ae_iff]))
    filter_upwards [h2, h3] with u hu hu'
    have h4 : u.toNNReal < T := ((Real.toNNReal_lt_iff_lt_coe hu'.1.1).2 (lt_of_le_of_ne hu'.1.2 hu'.2)).trans_le ht
    exact cot_ge hu.1 (hbel _ h4).le hx1
  have hlt : T < t₀ := by
    by_contra h
    have h : t₀ ≤ T := not_lt.1 h
    have hp : 0 < t₀ := by
      rw [← NNReal.coe_pos]
      have : 0 ≤ n := (abs_nonneg _).trans (hN 0 zero_le)
      by_contra h0
      nlinarith [mul_pos hx (by linarith : 0 < x + n), t₀.coe_nonneg]
    have h1 : t₀ / 2 < t₀ := NNReal.half_lt_self hp.ne'
    have h2 := hlow (t₀ / 2) (h1.le.trans h)
    have h3 := hbel (t₀ / 2) (h1.trans_le h)
    have h4 := (abs_le.1 (hN (t₀ / 2) h1.le)).1
    rw [he] at h3
    have h5 : x + n < a * (((t₀ / 2 : ℝ≥0) : ℝ) * x⁻¹) := by
      rw [NNReal.coe_div, NNReal.coe_ofNat, ← div_eq_mul_inv, ← mul_div_assoc, lt_div_iff₀ hx]; linarith
    have h6 := mul_le_mul_of_nonneg_left h2 ha.le
    linarith [(hm 0).1]
  have hval : Y T = x := by
    rcases hit_mem (ℓ := x - Y 0) hyc with h | h
    · exact absurd (h ▸ hlt) (not_lt.2 ht1)
    · have : Y T - Y 0 = x - Y 0 := h
      linarith
  refine ⟨hlt, hval, fun t ht => ⟨(mul_nonneg t.coe_nonneg (inv_pos.2 hx).le).trans (hlow t ht), ?_⟩⟩
  have h1 : Y t ≤ x := by
    rcases ht.lt_or_eq with h | h
    · exact (hbel t h).le
    · rw [h, hval]
  have h2 := (abs_le.1 (hN t (ht.trans hlt.le))).1
  rw [he] at h1
  rw [le_div_iff₀ ha]
  linarith [(hm 0).1]

/-! ### The noise -/

/-- The noise of the branch, as a function of the driver and the mark. -/
def nse (K : ℝ) (r : Radial) (t : ℝ≥0) : ℝ := r.W t - r.W 0 + (K - 6) / 2 * (r.V 1 t - 2 * π)

theorem measurable_nse (K : ℝ) (t : ℝ≥0) : Measurable fun r => nse K r t := by
  unfold nse
  exact ((N35_2Fin.measurable_W t).sub (N35_2Fin.measurable_W 0)).add (((N35_2Fin.measurable_V 1 t).sub_const _).const_mul _)

/-- A dense sequence of times. -/
def dt : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

/-- The noise is large before the time `t`. -/
def Loud (m : ℝ) (t : ℝ≥0) (f : ℝ≥0 → ℝ) : Prop := ∃ n, m < |f (min t (dt n))|

theorem Loud.of_gt {m : ℝ} {t s : ℝ≥0} {f : ℝ≥0 → ℝ} (hf : Continuous f) (hs : s ≤ t) (h : m < |f s|) : Loud m t f := by
  have h1 : Continuous fun x => |f (min t x)| := (hf.comp (continuous_const.min continuous_id)).abs
  obtain ⟨x, hx, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ (isOpen_Ioi.preimage h1)
    ⟨s, (by show m < |f (min t s)|; rwa [min_eq_right hs])⟩
  exact ⟨n, hx⟩

theorem measurableSet_loud {X : Type*} [MeasurableSpace X] {f : X → ℝ≥0 → ℝ} (hf : ∀ t, Measurable fun x => f x t) (m : ℝ) (t : ℝ≥0) :
    MeasurableSet {x | Loud m t (f x)} := by
  have : {x | Loud m t (f x)} = ⋃ n, {x | m < |f x (min t (dt n))|} := by ext x; simp [Loud]
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (hf _).abs

/-- The law of the noise. -/
theorem noise_law {K : ℝ} (hK : 4 < K) {u : ℂ} (hu : u ∈ H) : ∃ P : Measure InteractingSLE.Sec2.Assembly.PCode, IsProbabilityMeasure P ∧
    IsBrownianReal codeNoise P ∧ ∀ (m : ℝ) (t : ℝ≥0),
      radial K (0 / Real.sqrt K) (cw u.arg K) {r | Loud m t (nse K r)} = P {c | Loud m t fun s => Real.sqrt K * codeNoise s c} := by
  have ha := legal_cw hK (arg_mem' hu)
  obtain ⟨ε, h0, hb⟩ := N35_2Fin.exists_cls ha
  obtain ⟨P, hP, F, X, hX, -, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := 0 / Real.sqrt K) (by linarith : 0 < K) hb.ord (hb.not_killed h0)
  refine ⟨P, hP, hX.2.2.1.1, fun m t => ?_⟩
  rw [← hL, Measure.map_apply hX.2.1 (measurableSet_loud (measurable_nse K) m t)]
  refine measure_congr ?_
  filter_upwards [hX.2.2.2.2] with c hc
  have hB := codeNoise_zero c
  have hl := N35_2Fin.life_eq_top h0 hb hc hB
  have e : ∀ s, nse K (X c) s = Real.sqrt K * codeNoise s c := fun s => by
    have h1 := (hc.2 s (by rw [hl]; exact le_top)).2.2
    have h2 := h1.2
    have h3 : (X c).V 1 s = 2 * π + cotInt ((X c).gap (cw u.arg K) (i1 u.arg K)) s := (h1.1 (i1 u.arg K)).2
    have h4 := (N21_1Pair.radial_initial_state hc hB).1
    have h5 : ∑ i : (cw u.arg K).Idx, (cw u.arg K).ρ i * cotInt ((X c).gap (cw u.arg K) i) s =
        (K - 6) * cotInt ((X c).gap (cw u.arg K) (i1 u.arg K)) s := by
      refine (Finset.sum_eq_single (i1 u.arg K) (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h)
      have : (cw u.arg K).ρ j = 0 := by
        obtain ⟨j, hj'⟩ := j
        have hj3 : j < 3 := hj'
        interval_cases j
        · rfl
        · exact absurd rfl hj
        · rfl
      rw [this, zero_mul]
    rw [h5] at h2
    unfold nse
    rw [h2, h4, h3, zero_div]
    ring
  show (Loud m t (nse K (X c))) = _
  rw [funext e]

open QuantumZipper.RS in
theorem loud_law {P P' : Measure InteractingSLE.Sec2.Assembly.PCode} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (hP : IsBrownianReal codeNoise P) (hP' : IsBrownianReal codeNoise P')
    (m c : ℝ) (t : ℝ≥0) : P {x | Loud m t fun s => c * codeNoise s x} = P' {x | Loud m t fun s => c * codeNoise s x} := by
  have h := map_toCPath_eq hP.toIsPreBrownianReal hP'.toIsPreBrownianReal measurable_codeNoise measurable_codeNoise continuous_codeNoise continuous_codeNoise
  have hS : MeasurableSet {w : CPath | Loud m t fun s => c * canonBM s w} :=
    measurableSet_loud (f := fun w s => c * canonBM s w) (fun s => (measurable_canonBM s).const_mul c) m t
  have h1 := congrArg (fun ν => ν {w : CPath | Loud m t fun s => c * canonBM s w}) h
  beta_reduce at h1
  rwa [Measure.map_apply (measurable_toCPath measurable_codeNoise continuous_codeNoise) hS,
    Measure.map_apply (measurable_toCPath measurable_codeNoise continuous_codeNoise) hS] at h1

/-- **The noise is small, uniformly in the target.** -/
theorem noise_small {K : ℝ} (hK : K ∈ Ioo (4 : ℝ) 8) {m : ℝ} (hm : 0 < m) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ u ∈ H, (N36_2Fin.J K) {g | ¬ (Fine u (RT K u g) ∧ ∀ t ≤ t₀, |nse K (RT K u g) t| ≤ m)} ≤ ε := by
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  obtain ⟨P, hP, hB, -⟩ := noise_law hK.1 hI
  have hA : Tendsto (fun n : ℕ => P {x | Loud m ((n : ℝ≥0) + 1)⁻¹ fun s => Real.sqrt K * codeNoise s x}) atTop (𝓝 0) := by
    have hanti : Antitone fun n : ℕ => {x | ∃ s ≤ ((n : ℝ≥0) + 1)⁻¹, m < |Real.sqrt K * codeNoise s x|} := fun n k hnk x ⟨s, hs, h⟩ =>
      ⟨s, hs.trans (by gcongr), h⟩
    have e : ∀ n : ℕ, {x | Loud m ((n : ℝ≥0) + 1)⁻¹ fun s => Real.sqrt K * codeNoise s x} = {x | ∃ s ≤ ((n : ℝ≥0) + 1)⁻¹, m < |Real.sqrt K * codeNoise s x|} :=
      fun n => by
        ext x
        exact ⟨fun ⟨k, h⟩ => ⟨_, min_le_left _ _, h⟩, fun ⟨s, hs, h⟩ => Loud.of_gt (continuous_const.mul (continuous_codeNoise x)) hs h⟩
    have h1 := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ => {x | ∃ s ≤ ((n : ℝ≥0) + 1)⁻¹, m < |Real.sqrt K * codeNoise s x|})
      (fun n => by rw [← e n]; exact (measurableSet_loud (fun s => (measurable_codeNoise s).const_mul _) m _).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ n : ℕ, {x | ∃ s ≤ ((n : ℝ≥0) + 1)⁻¹, m < |Real.sqrt K * codeNoise s x|}) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      have hc : Continuous fun s => |Real.sqrt K * codeNoise s x| := (continuous_const.mul (continuous_codeNoise x)).abs
      have h3 : ∀ᶠ s in 𝓝 (0 : ℝ≥0), |Real.sqrt K * codeNoise s x| < m := hc.continuousAt.eventually_lt continuousAt_const (by
        rw [codeNoise_zero, mul_zero, abs_zero]; exact hm)
      obtain ⟨δ, hδ, h4⟩ := NNReal.nhds_zero_basis.eventually_iff.1 h3
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hδ)
      obtain ⟨s, hs, h5⟩ := mem_iInter.1 hx n
      refine absurd (h4 (show s < δ from hs.trans_lt ?_)) (not_lt.2 h5.le)
      rw [← NNReal.coe_lt_coe]; push_cast; rwa [one_div] at hn
    rw [h2, measure_empty] at h1
    exact h1.congr fun n => by rw [e n]; rfl
  obtain ⟨n, hn⟩ := (hA.eventually (gt_mem_nhds hε)).exists
  refine ⟨((n : ℝ≥0) + 1)⁻¹, by positivity, fun u hu => ?_⟩
  obtain ⟨P', hP', hB', hl⟩ := noise_law hK.1 hu
  have hF := N49_1Fin.fineStep n35_3 K hK u hu
  calc _ ≤ (N36_2Fin.J K) ({g | ¬ Fine u (RT K u g)} ∪ RT K u ⁻¹' {r | Loud m ((n : ℝ≥0) + 1)⁻¹ (nse K r)}) := by
        refine measure_mono fun g hg => ?_
        by_cases hf : Fine u (RT K u g)
        · refine Or.inr ?_
          have h1 : ¬ ∀ t ≤ ((n : ℝ≥0) + 1)⁻¹, |nse K (RT K u g) t| ≤ m := fun h => hg ⟨hf, h⟩
          push Not at h1
          obtain ⟨t, ht, h1⟩ := h1
          refine Loud.of_gt ?_ ht h1
          exact (hf.cW.sub continuous_const).add (continuous_const.mul ((hf.cV 1).sub continuous_const))
        · exact Or.inl hf
    _ ≤ 0 + P {x | Loud m ((n : ℝ≥0) + 1)⁻¹ fun s => Real.sqrt K * codeNoise s x} := by
        refine (measure_union_le _ _).trans (add_le_add (ae_iff.1 hF).le ?_)
        rw [← Measure.map_apply (measurable_RT (by linarith [hK.1]) hu) (measurableSet_loud (measurable_nse K) _ _), radial_law n35_3 hK.1 hu, hl,
          loud_law hB' hB]
    _ ≤ ε := by rw [zero_add]; exact hn.le

end MoT.Num.N24_10
