import MoT.Num.N23_C4OneAfter
import MoT.Num.N23_C4Geo
import QuantumZipper.Proofs.Thm18.G1ZB2CLaw
import QuantumZipper.Proofs.Thm18.LWRenew2HitAdapt
import QuantumZipper.Proofs.Zipper.FieldLawlerMeas

/-! # Case B, the main part

The curve is stopped at the first time at which the radius of `w` is `c₁/8`. The main part of case B, without the condition on `w`,
belongs to the past of this time, and there `4 e₁ ≤ c₁/8`. So the one-point estimate after a stopping time applies to both discs about
`w`. Its main terms agree after division by `e^λ`, and the rest is a small multiple of the probability that the curve comes within `e`
of `z` and within `c₁/2` of `w`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart QuantumZipper.Thm18Asm MoT.N23.C4Sine

/-- A set of the past of the time `i`, cut down to where the stopping time is later than `i`, belongs to the past of the stopping
time. -/
theorem measurableSet_inter_later {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (i : ℝ≥0) {s : Set Ω} (hs : MeasurableSet[𝓕 i] s) :
    MeasurableSet[hτ.measurableSpace] (s ∩ {ω | (i : WithTop ℝ≥0) < τ ω}) := by
  have hgt : MeasurableSet[𝓕 i] {ω | (i : WithTop ℝ≥0) < τ ω} := by
    have e : {ω | (i : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ i}ᶜ := by
      ext ω
      show (i : WithTop ℝ≥0) < τ ω ↔ ¬τ ω ≤ i
      exact not_le.symm
    rw [e]; exact (hτ i).compl
  refine (hτ.measurableSet _).2 ⟨(le_iSup (fun t => (𝓕 t : MeasurableSpace Ω)) i) _ (hs.inter hgt), fun t => ?_⟩
  rcases le_or_gt t i with h | h
  · have e : s ∩ {ω | (i : WithTop ℝ≥0) < τ ω} ∩ {ω | τ ω ≤ t} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      exact absurd (le_trans hω.2 (WithTop.coe_le_coe.2 h)) (not_le.2 hω.1.2)
    rw [e]; exact @MeasurableSet.empty _ (𝓕 t)
  · exact (𝓕.mono h.le _ (hs.inter hgt)).inter (hτ t)

/-- The first time at which a continuous strictly decreasing function is at most `b`. -/
theorem first_below {R : ℝ → ℝ} (hc : ContinuousOn R (Ici 0)) (ha : StrictAntiOn R (Ici 0)) {b : ℝ} (h0 : b < R 0)
    {τ : WithTop ℝ≥0} (hτ : ∀ t : ℝ≥0, τ ≤ t ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ R s ≤ b) :
    (∀ t : ℝ≥0, τ = t → R t = b) ∧ (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ↔ b < R t) ∧ (τ ≠ ⊤ ↔ ∃ s : ℝ, 0 ≤ s ∧ R s < b) := by
  have h2 : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ↔ b < R t := fun t => by
    rw [← not_le, ← not_le, not_iff_not, hτ t]
    constructor
    · rintro ⟨s, hs, hst, h⟩
      exact (ha.antitoneOn (mem_Ici.2 hs) (mem_Ici.2 t.coe_nonneg) hst).trans h
    · exact fun h => ⟨t, t.coe_nonneg, le_rfl, h⟩
  have h1 : ∀ t : ℝ≥0, τ = t → R t = b := fun t ht => by
    have hle : R t ≤ b := by
      by_contra h
      have := (h2 t).2 (not_le.1 h)
      rw [ht] at this
      exact lt_irrefl _ this
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc' t.coe_nonneg (hc.mono fun x hx => hx.1) ⟨hlt.le, h0.le⟩
    have h3 : τ ≤ s.toNNReal := (hτ _).2 ⟨s, hs.1, Real.le_coe_toNNReal s, hsb.le⟩
    rw [ht, WithTop.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1] at h3
    rw [← le_antisymm hs.2 h3, hsb] at hlt
    exact lt_irrefl _ hlt
  refine ⟨h1, h2, fun h => ?_, fun ⟨s, hs, h⟩ => ?_⟩
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
    refine ⟨t + 1, by positivity, ?_⟩
    rw [← h1 t ht.symm]
    exact ha (mem_Ici.2 t.coe_nonneg) (mem_Ici.2 (by positivity)) (lt_add_one _)
  · exact ne_top_of_le_ne_top WithTop.coe_ne_top ((hτ s.toNNReal).2 ⟨s, hs, Real.le_coe_toNNReal s, h.le⟩)

/-- **Case B, main part.** -/
theorem caseB_main_proof {κ η c₀ C₀ α : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) (h1 : OnePointWith κ c₀ C₀ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w → ∀ c c₁ e e₁ e₂ : ℝ, 0 < e → e ≤ 1 →
      0 < e₂ → e₂ ≤ e₁ → 10000 * e₁ ≤ c₁ → 100 * c₁ ≤ 1 →
      |e₁ ^ (-(1 - κ / 8)) * P.real {ω | MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) w e₁} -
          e₂ ^ (-(1 - κ / 8)) * P.real {ω | MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) w e₂}| ≤
        C * (c₁ ^ (-(1 - κ / 8)) * (e₁ / c₁) ^ α * (e * c₁) ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8)))) := by
  obtain ⟨C₁, hC₁, hstart⟩ := far_start hη hη2
  have hc₀ : 0 < c₀ := h1.1
  have hC₀ : 0 < C₀ := h1.2.1
  have hα : 0 < α := h1.2.2.1
  have hκ : κ ∈ Ioo (0 : ℝ) 4 := ⟨hη.1, hη.2.1⟩
  refine ⟨16 * C₀ * (16 : ℝ) ^ α * C₁, by positivity, ?_⟩
  intro Ω _ P _ B hB D f z w h c c₁ e e₁ e₂ he _ he2 he21 hec hc₁
  have hzD : z ∈ D := h.left (mem_ball_self one_pos)
  have hwD : w ∈ D := h.right (mem_ball_self one_pos)
  obtain ⟨hfz, -, -⟩ := h.facts
  obtain ⟨hfw, hNw, hstartw⟩ := h.symm.facts
  have he10 : 0 < e₁ := he2.trans_le he21
  have hc₁0 : 0 < c₁ := by linarith
  have hb0 : 0 < c₁ / 8 := by positivity
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - κ / 8 := ⟨_, rfl⟩
  have hl0 : 0 < l := by have := hκ.2; rw [hl]; linarith
  have hl1 : l ≤ 1 := by have := hκ.1; rw [hl]; linarith
  have hμ0 : 0 < l - η := by have := hη.2.2.2.1; rw [hl]; linarith
  have ha0 : 0 ≤ 8 / κ - 1 := by
    have : 1 ≤ 8 / κ := (one_le_div hκ.1).2 (by linarith [hκ.2])
    linarith
  -- a version with continuous paths
  obtain ⟨G, hGm, hGc, hG0, hG, hae, hgood⟩ := exists_good (z := z) (w := w) hκ hB hfz hfw
  have hS := FieldLawler.smSetup_natFilt hG hGm hGc hG0
  have hdrv : ∀ᵐ ω ∂P, G1zDrvGood (drive κ G ω) := by
    have h2 := ae_g1zDrvGood_of_brownian (γ := Real.sqrt κ) (Real.sqrt_pos.2 hκ.1)
      ((Real.sqrt_lt' (by norm_num)).2 (by linarith [hκ.2])) hG
    rwa [Real.sq_sqrt hκ.1.le] at h2
  -- the first time at which the radius of `w` is `c₁/8`
  have hCc : IsClosed {s : E2 | s.2.2 ≤ Real.log (c₁ / 8 * ‖deriv f w‖)} :=
    isClosed_le (continuous_snd.comp continuous_snd) continuous_const
  obtain ⟨τ, hτ, hτle, -⟩ := MoT.N23.exists_first_time hS κ hfz hfw hCc
  have hmem : ∀ (U : ℝ → ℝ) (s : ℝ), farState U (f z) (f w) s ∈ {s : E2 | s.2.2 ≤ Real.log (c₁ / 8 * ‖deriv f w‖)} ↔
      slitRad f U w s ≤ c₁ / 8 := fun U s => by
    show FwdClock.fwdLogCR U s (f w) ≤ Real.log (c₁ / 8 * ‖deriv f w‖) ↔
      Real.exp (FwdClock.fwdLogCR U s (f w)) / ‖deriv f w‖ ≤ c₁ / 8
    rw [div_le_iff₀ hNw, Real.le_log_iff_exp_le (mul_pos hb0 hNw)]
  have hfirst : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, τ ω = t → slitRad f (drive κ G ω) w t = c₁ / 8) ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω ↔ c₁ / 8 < slitRad f (drive κ G ω) w t) ∧
      (τ ω ≠ ⊤ ↔ ∃ s : ℝ, 0 ≤ s ∧ slitRad f (drive κ G ω) w s < c₁ / 8) := by
    filter_upwards [hgood] with ω hω
    obtain ⟨-, hwc, hwa⟩ := hω.radii h
    refine first_below hwc hwa ?_ fun t => ?_
    · rw [slitRad_zero f hω.zero hfw]; linarith
    · rw [hτle ω t]
      refine exists_congr fun s => and_congr_right fun hs => and_congr_right fun _ => ?_
      rw [hmem]
      exact and_iff_right (And.intro (hω.left s hs) (hω.right s hs))
  -- the main part without the condition on `w`, as an event of the past of this time
  choose _hz Yz hYzm hYz using fun q : ℚ => state1_adapted hS κ hfz (q : ℝ).toNNReal
  choose _hw Yw hYwm hYw using fun q : ℚ => state1_adapted hS κ hfw (q : ℝ).toNNReal
  obtain ⟨A, hAdef⟩ : ∃ A : Set Ω, A = {ω | τ ω ≠ ⊤} ∩
      (⋃ q : ℚ, {ω | Real.exp (Yz q ω).2 / ‖deriv f z‖ < c} ∩ {ω | c₁ < Real.exp (Yw q ω).2 / ‖deriv f w‖} ∩
        {ω | ((q : ℝ).toNNReal : WithTop ℝ≥0) < τ ω}) ∩
      ⋃ q : ℚ, {ω | sleTrace κ G ω (q : ℝ).toNNReal ∈ f '' (ball z e ∩ D)} ∩
        {ω | ((q : ℝ).toNNReal : WithTop ℝ≥0) < τ ω} := ⟨_, rfl⟩
  have hA : MeasurableSet[hτ.measurableSpace] A := by
    rw [hAdef]
    refine MeasurableSet.inter (MeasurableSet.inter ?_ (MeasurableSet.iUnion fun q => ?_)) (MeasurableSet.iUnion fun q => ?_)
    · have e0 : {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_iUnion, mem_ofPred_eq]
        refine ⟨fun h0 => ?_, fun ⟨_, h0⟩ => ne_top_of_le_ne_top WithTop.coe_ne_top h0⟩
        obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h0
        obtain ⟨n, hn⟩ := exists_nat_ge a
        exact ⟨n, by rw [← ha]; exact WithTop.coe_le_coe.2 hn⟩
      rw [e0]
      exact MeasurableSet.iUnion fun n => hτ.measurableSet_le' _
    · refine measurableSet_inter_later hτ _ (MeasurableSet.inter ?_ ?_)
      · exact ((Real.measurable_exp.comp (hYzm q).snd).div_const ‖deriv f z‖) (measurableSet_Iio (a := c))
      · exact ((Real.measurable_exp.comp (hYwm q).snd).div_const ‖deriv f w‖) (measurableSet_Ioi (a := c₁))
    · refine measurableSet_inter_later hτ _ ?_
      exact (LWFar.measurable_sleTrace_adapt hS κ (q : ℝ).toNNReal)
        (isOpen_disc_image h.isOpen h.holo h.bij z e).measurableSet
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  have hid : ∀ᵐ ω ∂P, (MainB D f (drive κ G ω) z w c c₁ e ↔ ω ∈ A) := by
    filter_upwards [hgood, hfirst] with ω hω hF
    obtain ⟨⟨hzc, -⟩, hwc, -⟩ := hω.radii h
    have hrq : ∀ q : ℚ, ((q : ℝ).toNNReal : ℝ) = ((max q 0 : ℚ) : ℝ) := fun q => by
      rw [Real.coe_toNNReal', Rat.cast_max, Rat.cast_zero]
    have hrq0 : ∀ q : ℚ, 0 ≤ q → ((q : ℝ).toNNReal : ℝ) = (q : ℝ) := fun q hq =>
      Real.coe_toNNReal _ (by exact_mod_cast hq)
    have hZ : ∀ q : ℚ, Real.exp (Yz q ω).2 / ‖deriv f z‖ = slitRad f (drive κ G ω) z (q : ℝ).toNNReal := fun q => by
      rw [hYz q ω (hω.left _ (q : ℝ).toNNReal.coe_nonneg)]; rfl
    have hW : ∀ q : ℚ, Real.exp (Yw q ω).2 / ‖deriv f w‖ = slitRad f (drive κ G ω) w (q : ℝ).toNNReal := fun q => by
      rw [hYw q ω (hω.right _ (q : ℝ).toNNReal.coe_nonneg)]; rfl
    have hfin : τ ω ≠ ⊤ ↔ ∃ q : ℚ, 0 ≤ q ∧ slitRad f (drive κ G ω) w (q : ℝ) < c₁ / 8 := by
      rw [hF.2.2]
      constructor
      · rintro ⟨s, hs, h0⟩
        exact exists_rat_of_open hwc isOpen_Iio hs h0
      · rintro ⟨q, hq, h0⟩
        exact ⟨q, by exact_mod_cast hq, h0⟩
    rw [mainB_iff_rat h hω hc₁0 e, caseB_iff_rat hzc hwc, hAdef]
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, hq0, hqz, hqw⟩, hQ, p, hp0, hpO, hpw⟩
      refine ⟨⟨hfin.2 hQ, q, ⟨?_, ?_⟩, ?_⟩, p, ?_, ?_⟩
      · rw [hZ, hrq0 q hq0]; exact hqz
      · rw [hW, hrq0 q hq0]; exact hqw
      · refine (hF.2.1 _).2 ?_
        rw [hrq0 q hq0]; linarith
      · show trace (drive κ G ω) ((p : ℝ).toNNReal : ℝ) ∈ f '' (ball z e ∩ D)
        rw [hrq0 p hp0]; exact hpO
      · refine (hF.2.1 _).2 ?_
        rw [hrq0 p hp0]; exact hpw
    · rintro ⟨⟨hQ, q, ⟨hqz, hqw⟩, -⟩, p, hpO, hpτ⟩
      refine ⟨⟨max q 0, le_max_right _ _, ?_, ?_⟩, hfin.1 hQ, max p 0, le_max_right _ _, ?_, ?_⟩
      · rw [← hrq q, ← hZ]; exact hqz
      · rw [← hrq q, ← hW]; exact hqw
      · rw [← hrq p]; exact hpO
      · rw [← hrq p]; exact (hF.2.1 _).1 hpτ
  have hev : ∀ e' : ℝ, P.real {ω | MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) w e'} =
      P.real (A ∩ {ω | Hits D f (drive κ G ω) w e'}) := fun e' => by
    refine congrArg ENNReal.toReal (measure_congr (Filter.eventuallyEq_set.2 ?_))
    filter_upwards [hae, hid] with ω h2 h3
    show MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) w e' ↔ ω ∈ A ∧ Hits D f (drive κ G ω) w e'
    rw [← h2, h3]
  -- the probability of this event
  have hPA : P.real A ≤ C₁ * ((e * c₁) ^ (l - η) * (1 + ‖z - w‖ ^ (-l))) := by
    have hsub : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ {ω | Hits D f (drive κ G ω) z e ∧ Hits D f (drive κ G ω) w (c₁ / 2)} := by
      filter_upwards [hgood, hfirst, hdrv] with ω hω hF hg hωA
      rw [hAdef] at hωA
      obtain ⟨⟨hfin, -⟩, hT⟩ := hωA
      obtain ⟨p, hpO, -⟩ := mem_iUnion.1 hT
      have hpO' : sleTrace κ G ω ((p : ℝ).toNNReal : ℝ) ∈ f '' (ball z e ∩ D) := hpO
      have hfin' : τ ω ≠ ⊤ := hfin
      refine ⟨⟨_, hpO', _, mem_Ici.2 (p : ℝ).toNNReal.coe_nonneg, rfl⟩, ?_⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hfin'
      have hR := hF.1 t ht.symm
      obtain ⟨hne, hdist⟩ := slitDist_le h.isOpen h.holo h.bij hω.cont hω.zero t.coe_nonneg hwD (hω.right _ t.coe_nonneg)
      obtain ⟨y, hy, hwy⟩ := (infDist_lt_iff hne).1 (show slitDist D f (drive κ G ω) w t < c₁ / 2 by linarith)
      have hyD : y ∈ D := h.right (by rw [mem_ball, dist_comm]; linarith)
      have hyh : f y ∈ fwdHull (drive κ G ω) t := by
        by_contra hn
        exact hy (mem_slitDom h.bij hyD hn)
      rw [hg.2.2.2.2 t t.coe_nonneg] at hyh
      obtain ⟨s, hs, hsy⟩ := hyh
      exact ⟨f y, mem_image_of_mem f ⟨by rw [mem_ball, dist_comm]; exact hwy, hyD⟩, s, mem_Ici.2 hs.1.le, hsy⟩
    have h2 : P.real A ≤ P.real {ω | Hits D f (drive κ G ω) z e ∧ Hits D f (drive κ G ω) w (c₁ / 2)} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    have h3 := hstart P G hG D f z w h e (c₁ / 2) he (by positivity)
    rw [← hl] at h3
    refine h2.trans (h3.trans ?_)
    have h4 : (e * (c₁ / 2)) ^ (l - η) ≤ (e * c₁) ^ (l - η) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (by linarith) he.le) hμ0.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) hC₁.le
  -- the one-point estimate after this time
  obtain ⟨g, hg⟩ : ∃ g : Ω → ℝ, ∀ ω, g ω = (8 / c₁) ^ l *
      sine (fwdMap (drive κ G ω) ((τ ω).untopD 0).toReal (f w)) ^ (8 / κ - 1) := ⟨_, fun _ => rfl⟩
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ e₁ →
      |ε ^ (-l) * P.real (A ∩ {ω | Hits D f (drive κ G ω) w ε}) - c₀ * ∫ ω in A, g ω ∂P| ≤
        C₀ * ((8 / c₁) ^ l * (16 * e₁ / c₁) ^ α) * P.real A := fun ε hε hε1 => by
    have hAσ : ∀ᵐ ω ∂P, ω ∈ A → τ ω ≠ ⊤ := ae_of_all _ fun ω hω => by
      rw [hAdef] at hω; exact hω.1.1
    have hAε : ∀ᵐ ω ∂P, ω ∈ A → 4 * ε ≤ slitRad f (drive κ G ω) w ((τ ω).untopD 0).toReal := by
      filter_upwards [hfirst, hAσ] with ω hF h2 hω
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (h2 hω)
      rw [← ht, WithTop.untopD_coe, hF.1 t ht.symm]
      linarith
    have h2 := one_after hκ h1 hS h.isOpen h.holo h.bij hwD hε hτ hA hAσ hAε
    have hsine : ∀ᵐ ω ∂P, 0 ≤ g ω ∧ g ω ≤ (8 / c₁) ^ l := by
      filter_upwards [hgood] with ω hω
      have ht : (0 : ℝ) ≤ ((τ ω).untopD 0).toReal := NNReal.coe_nonneg _
      have hW : 0 < (fwdMap (drive κ G ω) ((τ ω).untopD 0).toReal (f w)).im :=
        FwdHolo.mapsTo_fwdMap hω.cont ht ⟨hfw, hω.right _ ht⟩
      have hs0 : 0 ≤ sine (fwdMap (drive κ G ω) ((τ ω).untopD 0).toReal (f w)) := div_nonneg hW.le (norm_nonneg _)
      have hs1 : sine (fwdMap (drive κ G ω) ((τ ω).untopD 0).toReal (f w)) ≤ 1 :=
        div_le_one_of_le₀ (Complex.im_le_norm _) (norm_nonneg _)
      have h8 : 0 ≤ (8 / c₁) ^ l := Real.rpow_nonneg (by positivity) _
      rw [hg ω]
      exact ⟨mul_nonneg h8 (Real.rpow_nonneg hs0 _), mul_le_of_le_one_right h8 (Real.rpow_le_one hs0 hs1 ha0)⟩
    have hL : ∀ᵐ ω ∂P, ω ∈ A → leftGreen κ f (drive κ G ω) w ε ((τ ω).untopD 0).toReal = ε ^ l * g ω ∧
        2 * ε / slitRad f (drive κ G ω) w ((τ ω).untopD 0).toReal = 16 * ε / c₁ := by
      filter_upwards [hfirst, hAσ] with ω hF h3 hω
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (h3 hω)
      have hR : slitRad f (drive κ G ω) w ((τ ω).untopD 0).toReal = c₁ / 8 := by
        rw [← ht, WithTop.untopD_coe]; exact hF.1 t ht.symm
      constructor
      · unfold leftGreen
        rw [hR, ← hl, show ε / (c₁ / 8) = ε * (8 / c₁) by rw [div_div_eq_mul_div, mul_div_assoc],
          Real.mul_rpow hε.le (by positivity), mul_assoc, hg ω]
      · rw [hR, div_div_eq_mul_div]; ring
    have e1 : ∫ ω in A, leftGreen κ f (drive κ G ω) w ε ((τ ω).untopD 0).toReal ∂P = ε ^ l * ∫ ω in A, g ω ∂P := by
      rw [← integral_const_mul]
      exact setIntegral_congr_ae hAm (hL.mono fun ω h0 hω => (h0 hω).1)
    have e2 : ∫ ω in A, leftGreen κ f (drive κ G ω) w ε ((τ ω).untopD 0).toReal *
          (2 * ε / slitRad f (drive κ G ω) w ((τ ω).untopD 0).toReal) ^ α ∂P ≤
        ε ^ l * ((8 / c₁) ^ l * (16 * e₁ / c₁) ^ α) * P.real A := by
      have h3 : ∀ᵐ ω ∂P.restrict A, 0 ≤ leftGreen κ f (drive κ G ω) w ε ((τ ω).untopD 0).toReal *
            (2 * ε / slitRad f (drive κ G ω) w ((τ ω).untopD 0).toReal) ^ α ∧
          leftGreen κ f (drive κ G ω) w ε ((τ ω).untopD 0).toReal *
            (2 * ε / slitRad f (drive κ G ω) w ((τ ω).untopD 0).toReal) ^ α ≤
            ε ^ l * ((8 / c₁) ^ l * (16 * e₁ / c₁) ^ α) := by
        rw [ae_restrict_iff' hAm]
        filter_upwards [hL, hsine] with ω h4 h5 hω
        obtain ⟨a1, a2⟩ := h4 hω
        rw [a1, a2]
        have h6 : 0 ≤ ε ^ l := Real.rpow_nonneg hε.le _
        have h7 : 0 ≤ (16 * ε / c₁) ^ α := Real.rpow_nonneg (by positivity) _
        refine ⟨mul_nonneg (mul_nonneg h6 h5.1) h7, ?_⟩
        have h8 : (16 * ε / c₁) ^ α ≤ (16 * e₁ / c₁) ^ α :=
          Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith) hc₁0.le) hα.le
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h5.2 h6) h8 h7 (mul_nonneg h6 (Real.rpow_nonneg (by positivity) _))
      refine (integral_mono_of_nonneg (h3.mono fun ω h4 => h4.1)
        (integrable_const (ε ^ l * ((8 / c₁) ^ l * (16 * e₁ / c₁) ^ α))) (h3.mono fun ω h4 => h4.2)).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [e1] at h2
    have hp : 0 < ε ^ l := Real.rpow_pos_of_pos hε _
    have h4 : ε ^ (-l) * P.real (A ∩ {ω | Hits D f (drive κ G ω) w ε}) - c₀ * ∫ ω in A, g ω ∂P =
        (ε ^ l)⁻¹ * (P.real (A ∩ {ω | Hits D f (drive κ G ω) w ε}) - c₀ * (ε ^ l * ∫ ω in A, g ω ∂P)) := by
      rw [Real.rpow_neg hε.le, mul_sub, mul_left_comm (ε ^ l)⁻¹ c₀, inv_mul_cancel_left₀ hp.ne']
    rw [h4, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
    refine h2.trans ((mul_le_mul_of_nonneg_left e2 hC₀.le).trans_eq ?_)
    ring
  have r1 := key e₁ he10 le_rfl
  have r2 := key e₂ he2 he21
  rw [← hev e₁] at r1
  rw [← hev e₂] at r2
  rw [← hl]
  have h8 : (8 / c₁) ^ l ≤ 8 * c₁ ^ (-l) := by
    rw [Real.div_rpow (by norm_num) hc₁0.le, Real.rpow_neg hc₁0.le, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.rpow_nonneg hc₁0.le _))
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hl1
  have h16 : (16 * e₁ / c₁) ^ α = (16 : ℝ) ^ α * (e₁ / c₁) ^ α := by
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
  have hY : 0 ≤ (e * c₁) ^ (l - η) * (1 + ‖z - w‖ ^ (-l)) := by positivity
  have hK : 0 ≤ (8 / c₁) ^ l * (16 * e₁ / c₁) ^ α :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  have hK' : (8 / c₁) ^ l * (16 * e₁ / c₁) ^ α ≤ 8 * c₁ ^ (-l) * ((16 : ℝ) ^ α * (e₁ / c₁) ^ α) := by
    rw [← h16]
    exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg (by positivity) _)
  have htri := abs_sub_le (e₁ ^ (-l) * P.real {ω | MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) w e₁})
    (c₀ * ∫ ω in A, g ω ∂P)
    (e₂ ^ (-l) * P.real {ω | MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) w e₂})
  rw [abs_sub_comm (c₀ * ∫ ω in A, g ω ∂P)] at htri
  have hmul : C₀ * ((8 / c₁) ^ l * (16 * e₁ / c₁) ^ α) * P.real A ≤
      C₀ * (8 * c₁ ^ (-l) * ((16 : ℝ) ^ α * (e₁ / c₁) ^ α)) * (C₁ * ((e * c₁) ^ (l - η) * (1 + ‖z - w‖ ^ (-l)))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hK' hC₀.le) hPA measureReal_nonneg
      (mul_nonneg hC₀.le (hK.trans hK'))
  refine htri.trans ((add_le_add (r1.trans hmul) (r2.trans hmul)).trans_eq ?_)
  ring

end MoT.N23
