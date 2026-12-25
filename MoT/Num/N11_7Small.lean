import MoT.Num.N11_7Gap
import InteractingSLE.Foundations.Loewner.YuanCorollary13
import QuantumZipper.Proofs.Zipper.F1Side2

/-! # Small times

The three processes of a stage are small up to a small time with high probability, uniformly in the weight: they are
controlled by the supremum of the driving Brownian motion. -/
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE QuantumZipper
open InteractingSLE.Bessel (IsBesselPath)
open scoped NNReal ENNReal

noncomputable section

namespace MoT.Num.N11_7

/-- A force point on the side `σ` of the driver, solving the Loewner flow after time zero. -/
structure Force (σ : ℝ) (U F : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < t → 0 < σ * (U t - F t)
  deriv : ∀ t, 0 < t → HasDerivAt F (2 / (F t - U t)) t

/-- A force point given by its integral equation solves the flow after time zero. -/
theorem force_of_integral {σ : ℝ} {W F : ℝ≥0 → ℝ} (hW : Continuous W) (hF : Continuous F)
    (hpos : ∀ t : ℝ≥0, 0 < t → 0 < σ * (W t - F t))
    (hint : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => 2 / (F r.toNNReal - W r.toNNReal)) volume 0 t)
    (heq : ∀ t : ℝ≥0, F t = ∫ r in (0 : ℝ)..t, 2 / (F r.toNNReal - W r.toNNReal)) :
    Force σ (fun t => W t.toNNReal) (fun t => F t.toNNReal) := by
  refine ⟨fun t ht => hpos _ (Real.toNNReal_pos.2 ht), fun t ht => ?_⟩
  set g : ℝ → ℝ := fun r => 2 / (F r.toNNReal - W r.toNNReal) with hg
  have hne : ∀ r : ℝ, 0 < r → F r.toNNReal - W r.toNNReal ≠ 0 := fun r hr h => by
    have h1 := hpos _ (Real.toNNReal_pos.2 hr)
    rw [show W r.toNNReal - F r.toNNReal = 0 by linarith, mul_zero] at h1
    exact lt_irrefl _ h1
  have hgc : ContinuousOn g (Ioi 0) := by
    refine continuousOn_const.div (Continuous.continuousOn ?_) hne
    exact (hF.comp continuous_real_toNNReal).sub (hW.comp continuous_real_toNNReal)
  have hi : IntervalIntegrable g volume 0 t := by
    have h := hint t.toNNReal
    rwa [Real.coe_toNNReal t ht.le] at h
  have h := intervalIntegral.integral_hasDerivAt_right hi
    (hgc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hgc.continuousAt (Ioi_mem_nhds ht))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs' : (0 : ℝ) < s := hs
  have h1 := heq s.toNNReal
  rwa [Real.coe_toNNReal s hs'.le] at h1

/-- **A Bessel path started at zero is small while the noise is small.** -/
theorem bessel_le {c m : ℝ} (hc : 0 < c) {b X : ℝ≥0 → ℝ} (hX : IsBesselPath c 0 b X)
    {τ : ℝ≥0} (hτ : 0 < τ) (hm : ∀ t ≤ τ, |b t| ≤ m) {t : ℝ≥0} (ht : t ≤ τ) :
    X t ≤ (1 + c) * √τ + 3 * m := by
  obtain ⟨hXc, -, -, hXi, hXe⟩ := hX
  have hsτ : 0 < √(τ : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 hτ)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 zero_le)
  set L : ℝ := max (√τ) m with hL
  have hLle : L ≤ √τ + m := max_le (le_add_of_nonneg_right hm0) (le_add_of_nonneg_left hsτ.le)
  by_cases hle : X t ≤ L
  · nlinarith [mul_nonneg hc.le hsτ.le]
  have hX0 : X 0 ≤ L := by
    have h := hXe 0
    rw [NNReal.coe_zero, intervalIntegral.integral_same, zero_add, add_zero] at h
    rw [h]
    exact ((le_abs_self _).trans (hm 0 zero_le)).trans (le_max_right _ _)
  set S : Set ℝ≥0 := {s | s ≤ t ∧ X s ≤ L} with hS
  have hSne : S.Nonempty := ⟨0, zero_le, hX0⟩
  have hSb : BddAbove S := ⟨t, fun s hs => hs.1⟩
  have hSc : IsClosed S := (isClosed_le continuous_id continuous_const).inter
    (isClosed_le hXc continuous_const)
  obtain ⟨hσt, hσL⟩ := hSc.csSup_mem hSne hSb
  set σ := sSup S with hσ
  have habove : ∀ r : ℝ, r ∈ Ioo (σ : ℝ) t → L < X r.toNNReal := by
    intro r hr
    by_contra h
    have hr0 : 0 ≤ r := σ.coe_nonneg.trans hr.1.le
    have h1 : r.toNNReal ∈ S := ⟨Real.toNNReal_le_iff_le_coe.2 hr.2.le, not_lt.1 h⟩
    have h2 := NNReal.coe_le_coe.2 (le_csSup hSb h1)
    rw [Real.coe_toNNReal r hr0, ← hσ] at h2
    exact absurd hr.1 (not_lt.2 h2)
  have hσt' : (σ : ℝ) ≤ t := NNReal.coe_le_coe.2 hσt
  have hiσ : ∀ u : ℝ≥0, IntervalIntegrable (fun r : ℝ => c / X r.toNNReal) volume 0 u := fun u => by
    simpa only [div_eq_mul_inv] using (hXi u).const_mul c
  have hint : IntervalIntegrable (fun r : ℝ => c / X r.toNNReal) volume σ t :=
    (hiσ σ).symm.trans (hiσ t)
  have hI : ∫ r in (σ : ℝ)..t, c / X r.toNNReal ≤ c * √τ := by
    have h1 : ∫ r in (σ : ℝ)..t, c / X r.toNNReal ≤ ∫ _ in (σ : ℝ)..t, c / √τ := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hσt' hint intervalIntegrable_const fun r hr => ?_
      exact div_le_div_of_nonneg_left hc.le hsτ ((le_max_left _ _).trans (habove r hr).le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    refine h1.trans ?_
    have h2 : (t : ℝ) - σ ≤ τ := by
      have := NNReal.coe_le_coe.2 ht
      linarith [σ.coe_nonneg]
    have h3 : (τ : ℝ) * (c / √τ) = c * √τ := by
      rw [mul_div_assoc', div_eq_iff hsτ.ne', mul_assoc, Real.mul_self_sqrt τ.coe_nonneg, mul_comm]
    rw [← h3]
    exact mul_le_mul_of_nonneg_right h2 (div_nonneg hc.le hsτ.le)
  have e1 := hXe t
  have e2 := hXe σ
  rw [zero_add] at e1 e2
  have e3 := intervalIntegral.integral_interval_sub_left (hiσ t) (hiσ σ)
  have h1 := (abs_le.1 (hm t ht)).2
  have h2 := (abs_le.1 (hm σ (hσt.trans ht))).1
  linarith

/-- **A Brownian motion is small for a small time**, uniformly over the spaces which carry one. -/
theorem bm_small {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (β : ℝ≥0 → Ω → ℝ), IsPreBrownianReal β P → (∀ t, Measurable (β t)) → (∀ ω, Continuous (β · ω)) →
      P.real {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ τ ∧ m < |β t ω|} ≤ ε := by
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (β : ℝ≥0 → Ω → ℝ), IsPreBrownianReal β P ∧ (∀ t, Measurable (β t)) ∧ ∀ ω, Continuous (β · ω)
  swap
  · exact ⟨1, one_pos, fun Ω _ P _ β h1 h2 h3 => (hex ⟨Ω, _, P, ‹_›, β, h1, h2, h3⟩).elim⟩
  obtain ⟨Ω, mΩ, P, hP, β, hβ, hβm, hβc⟩ := hex
  set S : ℕ → Set QuantumZipper.RS.CPath := fun n =>
    ⋃ q : {q : ℚ≥0 // (q : ℝ) ≤ 1 / (n + 1)}, {f | m < |QuantumZipper.RS.canonBM (q.1 : ℝ≥0) f|} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => MeasurableSet.iUnion fun q =>
    measurableSet_lt measurable_const (QuantumZipper.RS.measurable_canonBM _).abs
  set E : ℕ → Set Ω := fun n => QuantumZipper.RS.toCPath β hβc ⁻¹' S n with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n => (QuantumZipper.RS.measurable_toCPath hβm hβc) (hSm n)
  have hanti : Antitone E := fun a c hac => preimage_mono <| iUnion_subset fun q =>
    subset_iUnion_of_subset ⟨q.1, q.2.trans (Nat.one_div_le_one_div hac)⟩ subset_rfl
  have h0 : P (⋂ n, E n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hβ.eval_zero_ae_eq_zero] with ω hω h
    have hc : Tendsto (fun t : ℝ≥0 => β t ω) (𝓝 0) (𝓝 0) := hω ▸ (hβc ω).tendsto 0
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ≥0), |β t ω| < m := by
      have := hc.abs
      rw [abs_zero] at this
      exact this.eventually_lt_const hm
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    obtain ⟨q, hq⟩ := mem_iUnion.1 (mem_iInter.1 h n)
    have h2 : dist (q.1 : ℝ≥0) 0 < d := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
      have h3 : ((q.1 : ℝ≥0) : ℝ) = (q.1 : ℝ) := by norm_cast
      rw [h3]
      exact lt_of_le_of_lt q.2 hn
    have h4 : m < |β (q.1 : ℝ≥0) ω| := hq
    exact lt_asymm h4 (hd' h2)
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hEm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_le_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨1 / (n + 1), by positivity, fun Ω' _ P' _ β' hβ' hβm' hβc' => ?_⟩
  have e : P' (QuantumZipper.RS.toCPath β' hβc' ⁻¹' S n) = P (E n) := by
    rw [hE, ← Measure.map_apply (QuantumZipper.RS.measurable_toCPath hβm' hβc') (hSm n),
      ← Measure.map_apply (QuantumZipper.RS.measurable_toCPath hβm hβc) (hSm n),
      QuantumZipper.RS.map_toCPath_eq hβ' hβ hβm' hβm hβc' hβc]
  have hsub : {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ 1 / (n + 1) ∧ m < |β' t ω|}
      ⊆ QuantumZipper.RS.toCPath β' hβc' ⁻¹' S n := by
    rintro ω ⟨t, ht, hbig⟩
    have hO : IsOpen {s : ℝ≥0 | m < |β' s ω|} := isOpen_lt continuous_const (hβc' ω).abs
    have hq : ∃ q : ℚ≥0, (q : ℝ) ≤ 1 / (n + 1) ∧ m < |β' (q : ℝ≥0) ω| := by
      rcases eq_or_ne t 0 with rfl | ht0
      · exact ⟨0, by rw [NNRat.cast_zero]; positivity, by rwa [NNRat.cast_zero]⟩
      have htpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
      obtain ⟨d, hd, hd'⟩ := Metric.isOpen_iff.1 hO t hbig
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 ((t : ℝ) - d) < t from max_lt htpos (by linarith))
      have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr1
      have hr0' : 0 ≤ r := by exact_mod_cast hr0.le
      have e1 : ((r.toNNRat : ℚ≥0) : ℝ) = r := by
        exact_mod_cast Rat.coe_toNNRat r hr0'
      have e2 : (((r.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = r := by
        rw [← e1]; norm_cast
      refine ⟨r.toNNRat, by rw [e1]; exact hr2.le.trans ht, ?_⟩
      refine hd' (?_ : dist ((r.toNNRat : ℚ≥0) : ℝ≥0) t < d)
      rw [NNReal.dist_eq, e2, abs_sub_comm, abs_of_nonneg (by linarith)]
      have := lt_of_le_of_lt (le_max_right (0 : ℝ) _) hr1
      linarith
    obtain ⟨q, hq1, hq2⟩ := hq
    exact mem_iUnion.2 ⟨⟨q, hq1⟩, hq2⟩
  refine (measureReal_mono hsub).trans ?_
  exact ENNReal.toReal_le_of_le_ofReal hε.le (e.le.trans hn)

end MoT.Num.N11_7
