import MoT.Num.N23_C8Arc
import IGBlueprint.Lib.N6_3Zero
import IGBlueprint.Lib.N1_3M2
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N3_2Joint

/-! # The arcs near the start have positive content

`Near d m` is the set of the curves for which some dyadic square inside the disc of radius `2^{-m}` about `0` has a positive limit.
Its probability does not depend on `m`, since the law of the chord is invariant under dilations; it is positive, since the mean on
one square is positive. For a simple curve, the limits on squares close to `0` depend only on an initial stub. So the event for all
`m` agrees with a germ event, and its probability is one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Pointwise
open IGBlueprint

namespace MoT.N23.C8

local notation "I" => unitInterval

/-- Some dyadic square in the disc of radius `2^{-m}` about `0` has a positive limit. -/
def Near (d : ℝ) (m : ℕ) : Set Curve :=
  {A | ∃ (n j : ℤ) (k : ℕ), 0 < k ∧ dyadicSquare n j k ⊆ Metric.ball 0 ((1 / 2 : ℝ) ^ m) ∧
    0 < boxLim d A (dyadicSquare n j k)}

theorem measurableSet_near' (d : ℝ) (m : ℕ) : MeasurableSet (Near d m) := by
  unfold Near
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_lt measurable_const (measurable_boxLim d n j k)))

theorem near_anti (d : ℝ) : Antitone (Near d) := fun m m' h A ⟨n, j, k, hk, hS, hp⟩ =>
  ⟨n, j, k, hk, hS.trans (Metric.ball_subset_ball (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)), hp⟩

/-! ### Scaling -/

private theorem half_square (n j : ℤ) (k : ℕ) :
    dyadicSquare (n + 1) j k = (1 / 2 : ℝ) • dyadicSquare n j k := by
  have h2 : (2 : ℝ) ^ (-(n + 1)) = (1 / 2) * (2 : ℝ) ^ (-n) := by
    rw [show -(n + 1) = -n - 1 by ring, zpow_sub_one₀ two_ne_zero]
    ring
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  simp only [dyadicSquare, mem_ofPred_eq, mem_Ico, Complex.smul_re, Complex.smul_im, smul_eq_mul, h2]
  constructor
  · rintro ⟨⟨a, b⟩, c, e⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, e⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem half_trace (A : Curve) : (A.map (dilation (1 / 2))).finiteTrace = (1 / 2 : ℝ) • A.finiteTrace := by
  unfold Curve.finiteTrace
  rw [Lib.N30_2Trace.trace_map A (Lib.N17_2Rev.continuous_dilation (by norm_num))]
  ext z
  rw [mem_smul_set]
  constructor
  · rintro ⟨x, hx, e⟩
    induction x using OnePoint.rec with
    | infty => exact absurd e.symm (OnePoint.coe_ne_infty z)
    | coe w => exact ⟨w, hx, by
        have h1 := OnePoint.coe_injective e
        rw [← h1, Complex.real_smul]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨pt w, hw, by rw [Complex.real_smul]; rfl⟩

private theorem boxApprox_half (d : ℝ) (A : Curve) (n j : ℤ) (k : ℕ) (r : ℝ) :
    boxApprox d (A.map (dilation (1 / 2))) (dyadicSquare (n + 1) j k) r =
      ENNReal.ofReal (1 / 4 * Real.exp ((2 - d) * Real.log 2)) * boxApprox d A (dyadicSquare n j k) (r - Real.log 2) := by
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hset : dyadicSquare (n + 1) j k ∩ {z | Metric.infDist z (A.map (dilation (1 / 2))).finiteTrace ≤ Real.exp (-r)} =
      (1 / 2 : ℝ) • (dyadicSquare n j k ∩ {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-(r - Real.log 2))}) := by
    rw [half_square, half_trace, smul_set_inter₀ h2]
    congr 1
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ h2]
    have h3 : z = (1 / 2 : ℝ) • ((1 / 2 : ℝ)⁻¹ • z) := (smul_inv_smul₀ h2 z).symm
    have h4 : Metric.infDist z ((1 / 2 : ℝ) • A.finiteTrace) =
        1 / 2 * Metric.infDist ((1 / 2 : ℝ)⁻¹ • z) A.finiteTrace := by
      conv_lhs => rw [h3]
      rw [infDist_smul₀ h2, Real.norm_of_nonneg (by norm_num)]
    have h5 : Real.exp (-(r - Real.log 2)) = 2 * Real.exp (-r) := by
      rw [show -(r - Real.log 2) = Real.log 2 + -r by ring, Real.exp_add, Real.exp_log two_pos]
    rw [mem_ofPred_eq, mem_ofPred_eq, h4, h5]
    constructor <;> intro h <;> linarith
  unfold boxApprox
  rw [hset, Measure.addHaar_smul, Complex.finrank_real_complex,
    show (2 - d) * (r - Real.log 2) = (2 - d) * r - (2 - d) * Real.log 2 by ring, Real.exp_sub,
    show |(1 / 2 : ℝ) ^ 2| = 1 / 4 by norm_num]
  have e : Real.exp ((2 - d) * r) =
      Real.exp ((2 - d) * Real.log 2) * (Real.exp ((2 - d) * r) / Real.exp ((2 - d) * Real.log 2)) :=
    (mul_div_cancel₀ _ (Real.exp_pos _).ne').symm
  conv_lhs => rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  ring

private theorem boxLim_half (d : ℝ) (A : Curve) (n j : ℤ) (k : ℕ) (h : 0 < boxLim d A (dyadicSquare n j k)) :
    0 < boxLim d (A.map (dilation (1 / 2))) (dyadicSquare (n + 1) j k) := by
  have h1 : limsup (fun r : ℝ => boxApprox d A (dyadicSquare n j k) (r - Real.log 2)) atTop =
      boxLim d A (dyadicSquare n j k) := by
    have h2 : map (fun r : ℝ => r - Real.log 2) atTop = atTop := (OrderIso.subRight (Real.log 2)).map_atTop
    unfold boxLim
    conv_rhs => rw [← h2]
    rfl
  have h3 : boxLim d (A.map (dilation (1 / 2))) (dyadicSquare (n + 1) j k) =
      ENNReal.ofReal (1 / 4 * Real.exp ((2 - d) * Real.log 2)) * boxLim d A (dyadicSquare n j k) := by
    rw [← h1, ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact limsup_congr (Eventually.of_forall fun r => boxApprox_half d A n j k r)
  rw [h3]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' h.ne'

/-- The probability of `Near d m` does not depend on `m`. -/
private theorem near_const {q : ℝ} (hq : 0 < q) (d : ℝ) (m : ℕ) : adjLaw q 0 0 (Near d m) = adjLaw q 0 0 (Near d 0) := by
  have hP : IsProbabilityMeasure (adjLaw q 0 0) := Lib.N3_2.prob_adj hq _ _
  have hinv : (adjLaw q 0 0).map (fun c => c.map (dilation (1 / 2))) = adjLaw q 0 0 := by
    have := Lib.N1_3.inChart_dil_bare hq (a := 1 / 2) (by norm_num)
    rw [← Lib.N14_2.zero_pair hq] at this
    exact this
  have hmeas : AEMeasurable (fun c : Curve => c.map (dilation (1 / 2))) (adjLaw q 0 0) :=
    Lib.N17_2Chart.aemeasurable_map isCompact_univ
      (Lib.N17_2Rev.continuous_dilation (by norm_num : (0 : ℝ) < 1 / 2)).continuousOn
      (Eventually.of_forall fun _ => subset_univ _)
  induction m with
  | zero => rfl
  | succ m ih =>
    refine le_antisymm (measure_mono (near_anti d (Nat.zero_le _))) ?_
    rw [← ih]
    conv_rhs => rw [← hinv, Measure.map_apply_of_aemeasurable hmeas (measurableSet_near' d (m + 1))]
    refine measure_mono fun A ⟨n, j, k, hk, hS, hp⟩ => ⟨n + 1, j, k, hk, ?_, boxLim_half d A n j k hp⟩
    rw [half_square]
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hS hz
    rw [mem_ball_zero_iff] at h1 ⊢
    show ‖(1 / 2 : ℝ) • z‖ < _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), pow_succ]
    linarith

/-! ### The limits near `0` depend on an initial stub only -/

private theorem infDist_iff {T T' : Set ℂ} (hTT : T' ⊆ T) (hne : T'.Nonempty) {ρ : ℝ} (h : T ∩ Metric.ball 0 ρ ⊆ T')
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (ρ / 2)) {e : ℝ} (he : e < ρ / 2) :
    Metric.infDist z T ≤ e ↔ Metric.infDist z T' ≤ e := by
  refine ⟨fun hi => ?_, (Metric.infDist_le_infDist_of_subset hTT hne).trans⟩
  by_contra hc
  obtain ⟨η, h1, h2⟩ := exists_between (lt_min (not_le.1 hc) he)
  obtain ⟨y, hy, hd⟩ := (Metric.infDist_lt_iff (hne.mono hTT)).1 (hi.trans_lt h1)
  have h3 : dist y 0 < ρ := by
    have h4 := dist_triangle y z 0
    rw [dist_comm y z] at h4
    have h5 := Metric.mem_ball.1 hz
    linarith [h2.trans_le (min_le_right _ _)]
  exact absurd ((Metric.infDist_le_dist_of_mem (h ⟨hy, h3⟩)).trans_lt hd)
    (not_lt.2 (h2.le.trans (min_le_left _ _)))

private theorem boxLim_congr {A B : Curve} (hTT : B.finiteTrace ⊆ A.finiteTrace) (hne : B.finiteTrace.Nonempty) {ρ : ℝ}
    (hρ : 0 < ρ) (h : A.finiteTrace ∩ Metric.ball 0 ρ ⊆ B.finiteTrace) (d : ℝ) {S : Set ℂ}
    (hS : S ⊆ Metric.ball 0 (ρ / 2)) : boxLim d A S = boxLim d B S := by
  refine limsup_congr ?_
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (half_pos hρ))] with r hr
  unfold boxApprox
  congr 2
  ext z
  exact and_congr_right fun hz => infDist_iff hTT hne h (hS hz) hr

/-- A simple curve from `0` stays away from `0` after a positive time. -/
private theorem away {A : Curve} (hs : A.Simple) (h0 : A.start = pt 0) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ u ∈ Icc σ 1, A.run u ≠ pt z := by
  have hK : IsClosed (A.run '' Icc σ 1) :=
    (isCompact_Icc.image (Lib.N17_2Window.continuous_run A)).isClosed
  have hO : IsOpen (pt ⁻¹' (A.run '' Icc σ 1)ᶜ) := hK.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO 0 fun ⟨u, hu, e⟩ =>
    hσ.ne' (le_antisymm (hu.1.trans_eq (hs ⟨hσ.le.trans hu.1, hu.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm))) hσ.le)
  exact ⟨ρ, hρ, fun z hz u hu e => hball hz ⟨u, hu, e⟩⟩

/-- A simple curve from `0` and its part before a positive time are in the same sets `Near d m` for all `m`. -/
private theorem near_part {A : Curve} (hs : A.Simple) (h0 : A.start = pt 0) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (d : ℝ) :
    A ∈ ⋂ m, Near d m ↔ A.part 0 σ ∈ ⋂ m, Near d m := by
  obtain ⟨ρ, hρ, haw⟩ := away hs h0 hσ
  have ht : (A.part 0 σ).trace = A.run '' Icc 0 σ := Lib.N15_1.trace_part A le_rfl hσ.le hσ1
  have hTT : (A.part 0 σ).finiteTrace ⊆ A.finiteTrace := fun z hz => by
    have h1 : pt z ∈ (A.part 0 σ).trace := hz
    rw [ht] at h1
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨u, ⟨hu.1, hu.2.trans hσ1⟩, e⟩
  have hne : (A.part 0 σ).finiteTrace.Nonempty := ⟨0, by
    show pt 0 ∈ (A.part 0 σ).trace
    rw [ht]
    exact ⟨0, ⟨le_rfl, hσ.le⟩, h0⟩⟩
  have hsub : A.finiteTrace ∩ Metric.ball 0 ρ ⊆ (A.part 0 σ).finiteTrace := fun z ⟨⟨u, hu, e⟩, hz⟩ => by
    show pt z ∈ (A.part 0 σ).trace
    rw [ht]
    rcases le_total u σ with h | h
    · exact ⟨u, ⟨hu.1, h⟩, e⟩
    · exact absurd e (haw z hz u ⟨h, hu.2⟩)
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (half_pos hρ) (by norm_num : (1 / 2 : ℝ) < 1)
  have hS : ∀ m, m₀ ≤ m → Metric.ball (0 : ℂ) ((1 / 2 : ℝ) ^ m) ⊆ Metric.ball 0 (ρ / 2) := fun m hm =>
    Metric.ball_subset_ball ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans hm₀.le)
  have hiff : ∀ m, m₀ ≤ m → (A ∈ Near d m ↔ A.part 0 σ ∈ Near d m) := fun m hm =>
    exists_congr fun n => exists_congr fun j => exists_congr fun k => and_congr_right fun _ =>
      and_congr_right fun h => by rw [boxLim_congr hTT hne hρ hsub d (h.trans (hS m hm))]
  simp only [mem_iInter]
  exact ⟨fun h m => near_anti d (le_max_left m m₀) ((hiff _ (le_max_right _ _)).1 (h _)),
    fun h m => near_anti d (le_max_left m m₀) ((hiff _ (le_max_right _ _)).2 (h _))⟩

/-- Almost surely there are squares with a positive limit arbitrarily close to `0`. -/
theorem ae_near {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hpos : ∀ (n j : ℤ) (k : ℕ), 0 < k → 0 < ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ∂adjLaw (γ ^ 2) 0 0) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, A ∈ ⋂ m, Near (dim γ) m := by
  have hκ : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hP : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := Lib.N3_2.prob_adj hκ _ _
  set μ := adjLaw (γ ^ 2) 0 0 with hμ
  set d := dim γ
  have hQm : MeasurableSet (⋂ m, Near d m) := MeasurableSet.iInter fun m => measurableSet_near' d m
  have hp0 : 0 < μ (Near d 0) := by
    rw [pos_iff_ne_zero]
    intro h
    refine (hpos 2 0 1 one_pos).ne' ((lintegral_eq_zero_iff (measurable_boxLim d 2 0 1)).2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with A hA
    by_contra hb
    refine hA ⟨2, 0, 1, one_pos, fun z hz => ?_, pos_iff_ne_zero.2 hb⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    norm_num at h1 h2 h3 h4
    rw [mem_ball_zero_iff, pow_zero]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  have hp : μ (⋂ m, Near d m) = μ (Near d 0) := by
    rw [(near_anti d).measure_iInter (fun m => (measurableSet_near' d m).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    simp only [hμ, near_const hκ, ciInf_const]
  -- the germ event
  let T : Set Curve := {A | ∃ M₁ : ℕ, ∀ M, M₁ ≤ M → Lib.N6_3.stubSeq M A ∈ ⋂ m, Near d m}
  have hT : Lib.N6_3.Germ Lib.N6_3.stubSeq T := fun M => by
    refine ⟨{B | ∃ M₁ : ℕ, ∀ M', max M₁ M ≤ M' → Lib.N6_3.stubSeq M' B ∈ ⋂ m, Near d m}, ?_, ?_⟩
    · simp only [ofPred_exists, ofPred_forall]
      exact MeasurableSet.iUnion fun M₁ => MeasurableSet.iInter fun M' => MeasurableSet.iInter fun _ =>
        Lib.N6_3.measurable_stub _ hQm
    · ext A
      have hst : ∀ M', M ≤ M' → Lib.N6_3.stubSeq M' (Lib.N6_3.stubSeq M A) = Lib.N6_3.stubSeq M' A := fun M' h =>
        Lib.N6_3.stub_stub A (Lib.N6_3.rad_pos M') (Lib.N6_3.rad_anti h)
      constructor
      · rintro ⟨M₁, h⟩
        refine ⟨max M₁ M, fun M' hM' => ?_⟩
        rw [← hst M' ((le_max_right _ _).trans hM')]
        exact h M' hM'
      · rintro ⟨M₁, h⟩
        refine ⟨M₁, fun M' hM' => ?_⟩
        rw [hst M' ((le_max_right _ _).trans hM')]
        exact h M' ((le_max_left _ _).trans hM')
  have hiff : ∀ᵐ A ∂μ, A ∈ ⋂ m, Near d m ↔ A ∈ T := by
    filter_upwards [ae_shape hγ] with A hA
    have h1 : ∀ M, A ∈ ⋂ m, Near d m ↔ Lib.N6_3.stubSeq M A ∈ ⋂ m, Near d m := fun M =>
      near_part hA.1 hA.2.1.1 (Lib.N6_3.firstTime_outside_pos A (Lib.N6_3.rad_pos M))
        (Lib.N2_9.firstTime_le_one A _) d
    exact ⟨fun h => ⟨0, fun M _ => (h1 M).1 h⟩, fun ⟨M₁, h⟩ => (h1 M₁).2 (h M₁ le_rfl)⟩
  have hTQ : μ (⋂ m, Near d m) = μ T := measure_congr (eventuallyEqSet_iff.2 hiff)
  have h01 := Lib.N6_3.adj_germ_zeroOne (γ ^ 2) 0 0 hκ (by norm_num) (by norm_num) T hT
  have h1 : μ (⋂ m, Near d m) = 1 := by
    rw [hTQ]
    refine h01.resolve_left fun h => ?_
    rw [← hTQ, hp] at h
    exact hp0.ne' h
  exact (prob_compl_eq_zero_iff hQm).2 h1

/-- **The arcs near the start have positive content.** -/
theorem start_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hpos : ∀ (n j : ℤ) (k : ℕ), 0 < k → 0 < ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ∂adjLaw (γ ^ 2) 0 0)
    (h7 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ m : Measure ℝ, IsArcMeasure (dim γ) A m ∧ BoxMass (dim γ) A m) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ m : Measure ℝ, IsArcMeasure (dim γ) A m → ∀ t ∈ Ioo (0 : ℝ) 1, 0 < m (Ioo 0 t) := by
  filter_upwards [ae_shape hγ, h7, ae_near hγ hpos] with A hA h7 hQ m hm t ht
  obtain ⟨m₀, hm₀, hb⟩ := h7
  rw [pos_iff_ne_zero]
  intro h0
  -- the two measures agree on compact intervals of interior times
  have h1 : m₀ (Ioo 0 t) = 0 := by
    have hcov : Ioo 0 t ⊆ ⋃ q : ℚ × ℚ, {u : ℝ | 0 < (q.1 : ℝ) ∧ (q.2 : ℝ) < t ∧ u ∈ Icc (q.1 : ℝ) q.2} := fun u hu => by
      obtain ⟨a, ha0, ha⟩ := exists_rat_btwn hu.1
      obtain ⟨b, hb0, hb⟩ := exists_rat_btwn hu.2
      exact mem_iUnion.2 ⟨(a, b), ha0, hb, ha.le, hb0.le⟩
    refine measure_mono_null hcov (measure_iUnion_null fun q => ?_)
    by_cases hq : 0 < (q.1 : ℝ) ∧ (q.2 : ℝ) < t ∧ (q.1 : ℝ) ≤ q.2
    · obtain ⟨a, b, c⟩ := hq
      have h2 := tendsto_nhds_unique (hm₀.content _ _ a c (b.trans ht.2)) (hm.content _ _ a c (b.trans ht.2))
      refine measure_mono_null (fun u hu => hu.2.2) (h2.trans (measure_mono_null (fun u hu => ?_) h0))
      exact ⟨a.trans_le hu.1, hu.2.trans_lt b⟩
    · refine measure_mono_null (fun u hu => hq ⟨hu.1, hu.2.1, hu.2.2.1.trans hu.2.2.2⟩) measure_empty
  obtain ⟨ρ, hρ, haw⟩ := away hA.1 hA.2.1.1 ht.1
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n, j, k, hk, hS, hp⟩ := mem_iInter.1 hQ m₁
  rw [← hb n j k hk] at hp
  have hmeas : AEMeasurable (point A) m₀ := by
    have h2 := hA.continuousOn.aemeasurable (μ := m₀) measurableSet_Ioo
    rwa [Measure.restrict_eq_self_of_ae_mem (s := Ioo 0 1) (mem_ae_iff.2 hm₀.supp)] at h2
  have hS2 : MeasurableSet (dyadicSquare n j k) :=
    (Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ico)
  rw [Measure.map_apply_of_aemeasurable hmeas hS2] at hp
  refine hp.ne' (measure_mono_null (t := (Ioo 0 1)ᶜ ∪ Ioo 0 t) (fun u hu => ?_) (measure_union_null hm₀.supp h1))
  by_cases hu1 : u ∈ Ioo (0 : ℝ) 1
  · refine Or.inr ⟨hu1.1, ?_⟩
    by_contra h
    refine haw (point A u) (Metric.ball_subset_ball hm₁.le (hS hu)) u ⟨not_lt.1 h, hu1.2.le⟩ (hA.run hu1).1
  · exact Or.inl hu1

end MoT.N23.C8

#print axioms MoT.N23.C8.start_pos
