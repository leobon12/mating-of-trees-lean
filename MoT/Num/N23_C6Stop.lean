import MoT.Num.N23_C6StopChart
import MoT.Num.N23_C9
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N10_3FinVal
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.N23_1Chordal
import IGBlueprint.Lib.StrongMarkovGood

/-! # The second moment on squares with the factor `G`, by stopping

Cut the square into 64 equal squares. Each has side `t` and lies in a closed disc of radius `t` about a point `z₀`
with `Im z₀ ≥ 8t`. Stop the chord when it first comes to distance `2t` from `z₀`. The probability of this is at most
`C G(z₀) t^{2-d}` (`prob_ballStop_le`); here the factor `G` enters. The past has no mass in the small square
(`boxLim_eq_tail`). The rest is the image of a fresh chord under a chart `f` (`restart_bare_of_pos`), and in the chart
the mass is at most `C (t/y)^d` times the mass of the fresh chord in a box of size `y` (`boxLim_map_le`, from
`content_change_of_chart`). By `SquareMoment` the second moment of that mass is at most `C y^{2d}`, uniformly in the
real part, and the powers of `y` cancel. Together: `t^{2d} G t^{2-d} = t^d G t²`.

Points for the proof of `sq_boxLim_hits`. The chart is not normalised, so `y` is unknown. The component `U` need not
be the one which holds the disc; if it is another one, the rest has no mass in the square. The restart theorem gives
the conditional law on rectangles; it is extended to the function `boxLim (dim γ) · S ^ 2` of the rest, which is Borel
(`measurable_boxLim` in `N23_C9`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

/-- Stop at the first visit to the closed disc of radius `ρ` about `z₀`. -/
def ballStop (z₀ : ℂ) (ρ : ℝ) : PrefixStop := Lib.N4_6ClosedHit.closedHit (pt '' Metric.closedBall z₀ ρ)

theorem ballStop_valid (z₀ : ℂ) (ρ : ℝ) : (ballStop z₀ ρ).Valid :=
  Lib.N4_6ClosedHit.closedHit_valid ((isCompact_closedBall z₀ ρ).image OnePoint.continuous_coe).isClosed

/-- The chord is stopped if and only if one of its points in the plane lies in the closed disc. -/
theorem mem_hits {z₀ : ℂ} {ρ : ℝ} {A : Curve} :
    A ∈ (ballStop z₀ ρ).hits ↔ ∃ w ∈ A.finiteTrace, dist w z₀ ≤ ρ := by
  change ¬ Disjoint A.trace (pt '' Metric.closedBall z₀ ρ) ↔ _
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨_, h, w, hw, rfl⟩
    exact ⟨w, h, hw⟩
  · rintro ⟨w, h, hw⟩
    exact ⟨pt w, h, w, hw, rfl⟩

/-- For a simple curve the rest after the stop is the part from the first hitting time on. -/
theorem ballStop_tail {A : Curve} (hs : A.Simple) (z₀ : ℂ) (ρ : ℝ) :
    (ballStop z₀ ρ).tail A = A.part (A.firstTime (pt '' Metric.closedBall z₀ ρ)) 1 := by
  have h01 : A.start ≠ A.finish := fun h =>
    zero_ne_one (hs (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  exact Lib.N1_1.after_part A (Lib.N15_3G1Cut.firstTime_mem A _) (Lib.N1_1.Lc_pos_of_ne h01)

/-- Every point of the curve in the closed disc is on the rest after the stop. -/
theorem mem_tail_of_mem {A : Curve} (hs : A.Simple) {z₀ : ℂ} {ρ : ℝ} {w : ℂ} (hw : w ∈ A.finiteTrace)
    (hb : dist w z₀ ≤ ρ) : w ∈ ((ballStop z₀ ρ).tail A).finiteTrace := by
  obtain ⟨s, hs1, hsw⟩ := hw
  have hτ := Lib.N15_3G1Cut.firstTime_mem A (pt '' Metric.closedBall z₀ ρ)
  have hle : A.firstTime (pt '' Metric.closedBall z₀ ρ) ≤ s :=
    Lib.N15_3G1Cut.firstTime_le hs1 (hsw ▸ mem_image_of_mem pt (Metric.mem_closedBall.2 hb))
  change pt w ∈ ((ballStop z₀ ρ).tail A).trace
  rw [ballStop_tail hs, Lib.N15_1.trace_part A hτ.1 hτ.2 le_rfl]
  exact ⟨s, ⟨hle, hs1.2⟩, hsw⟩

/-- The rest after the stop is a part of the curve. -/
theorem tail_subset {A : Curve} (hs : A.Simple) (z₀ : ℂ) (ρ : ℝ) :
    ((ballStop z₀ ρ).tail A).finiteTrace ⊆ A.finiteTrace := by
  have hτ := Lib.N15_3G1Cut.firstTime_mem A (pt '' Metric.closedBall z₀ ρ)
  intro w hw
  change pt w ∈ ((ballStop z₀ ρ).tail A).trace at hw
  rw [ballStop_tail hs, Lib.N15_1.trace_part A hτ.1 hτ.2 le_rfl] at hw
  exact image_mono (Icc_subset_Icc_left hτ.1) hw

/-- The box of size `y` about `x + iy` in the chart. -/
def chartBox (x y : ℝ) : Set ℂ := Icc (x - 4 * y) (x + 4 * y) ×ℂ Icc (y / 4) (4 * y)

/-- **The probability of the stop**, with the factor `G`. -/
theorem prob_ballStop_le {γ : ℝ} (_hγ : γ ∈ Ioo 0 2) (h1 : OnePoint γ) :
    ∃ C : ℝ≥0, ∀ (z₀ : ℂ) (t : ℝ), 0 < t → 8 * t ≤ z₀.im →
      adjLaw (γ ^ 2) 0 0 (ballStop z₀ (2 * t)).hits ≤ C * ENNReal.ofReal (green γ z₀ * t ^ (2 - dim γ)) := by
  obtain ⟨c, C, -, hC, h⟩ := h1
  have hC' : 0 ≤ C * 2 ^ (2 - dim γ) := by positivity
  refine ⟨(C * 2 ^ (2 - dim γ)).toNNReal, fun z₀ t ht hz => ?_⟩
  have h2 := (h z₀ (by linarith) (2 * t) (by linarith) (by linarith)).2
  have hsub : (ballStop z₀ (2 * t)).hits ⊆ {A | Metric.infDist z₀ A.finiteTrace ≤ 2 * t} := fun A hA => by
    obtain ⟨w, hw, hb⟩ := mem_hits.1 hA
    exact (Metric.infDist_le_dist_of_mem hw).trans (by rwa [dist_comm])
  refine (measure_mono hsub).trans (h2.trans (le_of_eq ?_))
  change _ = ENNReal.ofReal (C * 2 ^ (2 - dim γ)) * _
  rw [← ENNReal.ofReal_mul hC', Real.mul_rpow (by norm_num) ht.le]
  congr 1
  ring

/-- **The past has no mass near `z₀`.** -/
theorem boxLim_eq_tail {d : ℝ} {A : Curve} (hs : A.Simple) {z₀ : ℂ} {t : ℝ} (ht : 0 < t)
    (hA : A ∈ (ballStop z₀ (2 * t)).hits) {n j : ℤ} {k : ℕ} (hS : dyadicSquare n j k ⊆ Metric.closedBall z₀ t) :
    boxLim d A (dyadicSquare n j k) = boxLim d ((ballStop z₀ (2 * t)).tail A) (dyadicSquare n j k) := by
  obtain ⟨w₀, hw₀, hb₀⟩ := mem_hits.1 hA
  have hne : ((ballStop z₀ (2 * t)).tail A).finiteTrace.Nonempty := ⟨w₀, mem_tail_of_mem hs hw₀ hb₀⟩
  refine limsup_congr ?_
  have hev : ∀ᶠ r : ℝ in atTop, Real.exp (-r) < t :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const ht)
  filter_upwards [hev] with r hr
  unfold boxApprox
  congr 2
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
  intro hz
  have hzt : dist z z₀ ≤ t := hS hz
  refine ⟨fun h => le_of_forall_gt_imp_ge_of_dense fun a ha => ?_,
    fun h => (Metric.infDist_le_infDist_of_subset (tail_subset hs z₀ (2 * t)) hne).trans h⟩
  obtain ⟨w, hw, hzw⟩ := (Metric.infDist_lt_iff ⟨w₀, hw₀⟩).1 (h.trans_lt (lt_min ha hr))
  refine (Metric.infDist_le_dist_of_mem (mem_tail_of_mem hs hw ?_)).trans (hzw.le.trans (min_le_left _ _))
  have h1 := dist_triangle w z z₀
  rw [dist_comm w z] at h1
  linarith [hzw.trans_le (min_le_right a t)]

/-- **The mass in the chart.** The disc of radius `2t` about `z₀` lies in `U` and the image `p` of `0` lies on its
circle, outside `U`. The numbers `x`, `y` depend on the chart and not on the curve `B`. -/
theorem boxLim_map_le {d : ℝ} (hd : d ∈ Ioo 1 2) :
    ∃ C : ℝ≥0, ∀ (U : Region) (f : SphereMap) (p : Sph) (z₀ : ℂ) (t : ℝ), 0 < t → ChordChart f U p pole → U ⊆ half →
      pt '' Metric.ball z₀ (2 * t) ⊆ U → p ∈ pt '' Metric.sphere z₀ (2 * t) → p ∉ U →
      ∃ x y : ℝ, 0 < y ∧ ∀ B : Curve, B.Simple → halfChord B → B.realTrace = {0} →
        ∀ m : Measure ℝ, IsArcMeasure d B m → ∀ (n j : ℤ) (k : ℕ), dyadicSquare n j k ⊆ Metric.closedBall z₀ t →
          boxLim d (B.map f) (dyadicSquare n j k) ≤
            C * ENNReal.ofReal ((t / y) ^ d) * m.map (point B) (chartBox x y) := by
  have h768 : (0 : ℝ) ≤ 768 ^ d := by positivity
  refine ⟨((768 : ℝ) ^ d).toNNReal, fun U f p z₀ t ht hf hU hball hp hpU => ?_⟩
  obtain ⟨x, y, hy, h⟩ := C6Stop.boxLim_map_box_le hd ht hf hU hball hp hpU
  refine ⟨x, y, hy, fun B hs hc hr m hm n j k hS => (h B hs hc hr m hm _ hS).trans (le_of_eq ?_)⟩
  rw [Real.mul_rpow (by norm_num) (by positivity), ENNReal.ofReal_mul h768]
  rfl

/-! ### The mass of a fresh chord in the box -/

private lemma dim_mem_Ioo {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : dim γ ∈ Ioo 1 2 := by
  have h1 := hγ.1
  have h2 := hγ.2
  unfold dim
  constructor <;> nlinarith

private lemma sq_sum_le {ι : Type} (J : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ J, a i) ^ 2 ≤ (J.card : ℝ≥0∞) ^ 2 * ∑ i ∈ J, a i ^ 2 := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp
  obtain ⟨i, hi, hmax⟩ := J.exists_max_image a hJ
  have h1 : ∑ i ∈ J, a i ≤ J.card * a i := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hmax
  refine (pow_le_pow_left₀ zero_le h1 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_right (Finset.single_le_sum (f := fun i => a i ^ 2) (fun _ _ => zero_le) hi) _

/-- The box is covered by a bounded number of squares of side at most `y`, all at height at least their side. -/
theorem exists_cover {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ∃ (n : ℤ) (J : Finset (ℤ × ℕ)), J.card ≤ 8320 ∧ (∀ p ∈ J, 0 < p.2) ∧ (2 : ℝ) ^ (-n) ≤ y ∧
      chartBox x y ⊆ ⋃ p ∈ J, dyadicSquare n p.1 p.2 := by
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow (show 0 < y / 8 by positivity) (one_lt_two (α := ℝ))
  rw [zpow_add_one₀ two_ne_zero] at hm2
  set s : ℝ := (2 : ℝ) ^ m with hs
  have hs0 : 0 < s := by positivity
  refine ⟨-m, Finset.Icc ⌊(x - 4 * y) / s⌋ (⌊(x - 4 * y) / s⌋ + 129) ×ˢ Finset.Icc 1 64, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_product, Int.card_Icc, Nat.card_Icc,
      show (⌊(x - 4 * y) / s⌋ + 129 + 1 - ⌊(x - 4 * y) / s⌋).toNat = 130 by omega]
  · exact fun p hp => (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
  · rw [neg_neg]
    linarith
  · intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Complex.mem_reProdIm.1 hz
    have him : 0 ≤ z.im / s := div_nonneg (by linarith) hs0.le
    refine mem_iUnion₂.2 ⟨(⌊z.re / s⌋, ⌊z.im / s⌋₊), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩,
      Finset.mem_Icc.2 ⟨?_, ?_⟩⟩, ?_⟩
    · exact Int.floor_le_floor (div_le_div_of_nonneg_right h1 hs0.le)
    · have h5 : z.re / s ≤ (x - 4 * y) / s + 128 := by
        rw [div_add' _ _ _ hs0.ne', div_le_div_iff_of_pos_right hs0]
        linarith
      have h6 := Int.floor_le (z.re / s)
      have h7 := Int.lt_floor_add_one ((x - 4 * y) / s)
      have h8 : ((⌊z.re / s⌋ : ℤ) : ℝ) < ((⌊(x - 4 * y) / s⌋ + 129 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact (Int.cast_lt.1 h8).le
    · refine Nat.le_floor ?_
      rw [Nat.cast_one, le_div_iff₀ hs0]
      linarith
    · refine Nat.floor_le_of_le ?_
      rw [Nat.cast_ofNat, div_le_iff₀ hs0]
      linarith
    · change (_ ≤ z.re ∧ z.re < _) ∧ _ ≤ z.im ∧ z.im < _
      rw [neg_neg, ← hs]
      exact ⟨⟨(le_div_iff₀ hs0).1 (Int.floor_le _), (div_lt_iff₀ hs0).1 (Int.lt_floor_add_one _)⟩,
        (le_div_iff₀ hs0).1 (Nat.floor_le him), (div_lt_iff₀ hs0).1 (Nat.lt_floor_add_one _)⟩

/-- **The mass in the box**: it is at most a finite sum of limits on squares, with second moment of order `y^{2d}`. -/
theorem lintegral_box_le {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h2 : SquareMoment γ) :
    ∃ C : ℝ≥0, ∀ x y : ℝ, 0 < y → ∃ (n : ℤ) (J : Finset (ℤ × ℕ)),
      (∀ (A : Curve) (m : Measure ℝ), BoxMass (dim γ) A m →
        m.map (point A) (chartBox x y) ≤ ∑ p ∈ J, boxLim (dim γ) A (dyadicSquare n p.1 p.2)) ∧
      ∫⁻ A, (∑ p ∈ J, boxLim (dim γ) A (dyadicSquare n p.1 p.2)) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
        C * ENNReal.ofReal (y ^ (2 * dim γ)) := by
  obtain ⟨C, hC⟩ := h2
  refine ⟨8320 ^ 3 * C, fun x y hy => ?_⟩
  obtain ⟨n, J, hJ, hJ0, hn, hcov⟩ := exists_cover hy x
  refine ⟨n, J, fun A m hm => ?_, ?_⟩
  · refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun p hp => hm n p.1 p.2 (hJ0 p hp)
  have hd := dim_mem_Ioo hγ
  have hpow : (2 : ℝ) ^ (-(2 * dim γ) * (n : ℝ)) ≤ y ^ (2 * dim γ) := by
    rw [show -(2 * dim γ) * (n : ℝ) = ((-n : ℤ) : ℝ) * (2 * dim γ) by push_cast; ring, Real.rpow_mul (by norm_num),
      Real.rpow_intCast]
    exact Real.rpow_le_rpow (by positivity) hn (by linarith [hd.1])
  have hcard : (J.card : ℝ≥0∞) ≤ 8320 := by exact_mod_cast hJ
  calc ∫⁻ A, (∑ p ∈ J, boxLim (dim γ) A (dyadicSquare n p.1 p.2)) ^ 2 ∂adjLaw (γ ^ 2) 0 0
      ≤ ∫⁻ A, (J.card : ℝ≥0∞) ^ 2 * ∑ p ∈ J, boxLim (dim γ) A (dyadicSquare n p.1 p.2) ^ 2 ∂adjLaw (γ ^ 2) 0 0 :=
        lintegral_mono fun A => sq_sum_le _ _
    _ = (J.card : ℝ≥0∞) ^ 2 * ∑ p ∈ J, ∫⁻ A, boxLim (dim γ) A (dyadicSquare n p.1 p.2) ^ 2 ∂adjLaw (γ ^ 2) 0 0 := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
          lintegral_finsetSum _ fun p _ => (measurable_boxLim _ _ _ _).pow_const 2]
    _ ≤ (J.card : ℝ≥0∞) ^ 2 * ∑ _p ∈ J, C * ENNReal.ofReal (y ^ (2 * dim γ)) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun p hp => (hC n p.1 p.2 (hJ0 p hp)).trans ?_) _
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow) _
    _ = (J.card : ℝ≥0∞) ^ 3 * (C * ENNReal.ofReal (y ^ (2 * dim γ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 8320 ^ 3 * (C * ENNReal.ofReal (y ^ (2 * dim γ))) := by gcongr
    _ = _ := by
        push_cast
        ring

/-! ### The rest after the stop -/

/-- Almost every chord is simple, goes from `0` to `∞` in the closed half-plane and meets the real line only at `0`. -/
theorem ae_chord_facts {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, halfChord A ∧ A.Simple ∧ A.realTrace = {0} := by
  have hk : ordinary (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hl : Word.bare.legal := ⟨Lib.N1_3.ordered_bare, fun s r _ => by
    have h0 : Word.bare.cum s r = 0 := by cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    rw [h0]
    norm_num⟩
  rw [Lib.N14_2.zero_pair hk.1]
  filter_upwards [Lib.N10_3Fin.ae_chord hk hl, Lib.N23_1.ae_chordal_only_origin_of_admissible hk hl.1
    ⟨fun _ _ h => h.elim fun i _ => i.elim0, fun _ _ h => h.elim fun i _ => i.elim0⟩] with A h1 h2
  exact ⟨h1.1, h1.2, h2⟩

/-- The past stays outside the open disc and ends on its circle. -/
theorem cut_facts {A : Curve} (h0 : A.start = pt 0) {z₀ : ℂ} {ρ : ℝ} (hz : ρ < z₀.im) (hA : A ∈ (ballStop z₀ ρ).hits) :
    Disjoint ((ballStop z₀ ρ).cut A).trace (pt '' Metric.ball z₀ ρ) ∧
      ((ballStop z₀ ρ).cut A).finish ∈ pt '' Metric.sphere z₀ ρ := by
  set E := pt '' Metric.closedBall z₀ ρ with hE
  have hEc : IsClosed E := ((isCompact_closedBall z₀ ρ).image OnePoint.continuous_coe).isClosed
  have hVo : IsOpen (pt '' Metric.ball z₀ ρ) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hτ := Lib.N15_3G1Cut.firstTime_mem A E
  have hhit : A.run (A.firstTime E) ∈ E := Lib.N4_6ClosedHit.first_hits hEc hA
  have hτ0 : 0 < A.firstTime E := by
    refine lt_of_le_of_ne hτ.1 fun h => ?_
    rw [← h, show A.run 0 = pt 0 from h0] at hhit
    obtain ⟨u, hu, hu0⟩ := hhit
    have h1 : dist u z₀ ≤ ρ := hu
    rw [show u = 0 from OnePoint.coe_injective hu0, dist_zero_left] at h1
    linarith [Complex.im_le_norm z₀]
  have hbefore : ∀ s ∈ Ico 0 (A.firstTime E), A.run s ∉ pt '' Metric.ball z₀ ρ := fun s hs h =>
    absurd (Lib.N15_3G1Cut.firstTime_le ⟨hs.1, hs.2.le.trans hτ.2⟩ (image_mono Metric.ball_subset_closedBall h))
      (not_le.2 hs.2)
  have hat : A.run (A.firstTime E) ∉ pt '' Metric.ball z₀ ρ := fun h => by
    have h1 : ContinuousWithinAt A.run (Ico 0 (A.firstTime E)) (A.firstTime E) :=
      (Lib.N1_2.continuousOn_run A _ hτ).mono fun s hs => ⟨hs.1, hs.2.le.trans hτ.2⟩
    have : (𝓝[Ico 0 (A.firstTime E)] A.firstTime E).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hτ0]
      infer_instance
    obtain ⟨s, hs1, hs2⟩ := ((h1.eventually (hVo.mem_nhds h)).and self_mem_nhdsWithin).exists
    exact hbefore s hs2 hs1
  change Disjoint (A.part 0 (A.firstTime E)).trace _ ∧ (A.part 0 (A.firstTime E)).finish ∈ _
  rw [Lib.N15_1.trace_part A le_rfl hτ.1 hτ.2, Lib.N1_1J.part_finish]
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.eq_or_lt with h | h
    · rwa [h]
    · exact hbefore s ⟨hs.1, h⟩
  · obtain ⟨u, hu, hu1⟩ := hhit
    refine ⟨u, le_antisymm hu (not_lt.1 fun h => hat ⟨u, h, hu1⟩), hu1⟩

private lemma sq_rpow {a : ℝ} (ha : 0 ≤ a) (d : ℝ) : (a ^ d) ^ 2 = a ^ (2 * d) := by
  rw [mul_comm, Real.rpow_mul ha, Real.rpow_two]

/-- **The second moment of the image of a fresh chord** near `z₀`, for a chart onto any component left by the past. -/
theorem lintegral_rest_le {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h2 : SquareMoment γ)
    (h7 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ m : Measure ℝ, IsArcMeasure (dim γ) A m ∧ BoxMass (dim γ) A m) :
    ∃ C : ℝ≥0, ∀ (z₀ : ℂ) (t : ℝ), 0 < t → 8 * t ≤ z₀.im → ∀ (c : Curve) (U : Region) (f : SphereMap),
      IsComp (half \ c.trace) U → ChordChart f U c.finish pole → Disjoint c.trace (pt '' Metric.ball z₀ (2 * t)) →
      c.finish ∈ pt '' Metric.sphere z₀ (2 * t) → ∀ (n j : ℤ) (k : ℕ), dyadicSquare n j k ⊆ Metric.closedBall z₀ t →
        ∫⁻ B, boxLim (dim γ) (B.map f) (dyadicSquare n j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
          C * ENNReal.ofReal (t ^ (2 * dim γ)) := by
  obtain ⟨C₁, hC₁⟩ := boxLim_map_le (dim_mem_Ioo hγ)
  obtain ⟨C₂, hC₂⟩ := lintegral_box_le hγ h2
  refine ⟨C₁ ^ 2 * C₂, fun z₀ t ht hz c U f hU hf hdis hfin n j k hS => ?_⟩
  obtain ⟨u, -, rfl⟩ := hU
  set U := connectedComponentIn (half \ c.trace) u with hUdef
  have hUsub : U ⊆ half \ c.trace := connectedComponentIn_subset _ _
  have hfinU : c.finish ∉ U := fun h => (hUsub h).2 ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  have hVo : IsOpen (pt '' Metric.ball z₀ (2 * t)) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hVsub : pt '' Metric.ball z₀ (2 * t) ⊆ half \ c.trace := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨Lib.N17_2Chart.mem_half.2 ?_, fun h => Set.disjoint_left.1 hdis h ⟨w, hw, rfl⟩⟩
    have h1 := (Complex.abs_im_le_norm (w - z₀)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [Complex.sub_im] at h1
    linarith [(abs_lt.1 h1).1]
  by_cases hVU : (pt '' Metric.ball z₀ (2 * t) ∩ U).Nonempty
  · obtain ⟨v, hv, hvU⟩ := hVU
    have hsub : pt '' Metric.ball z₀ (2 * t) ⊆ U := by
      rw [hUdef, connectedComponentIn_eq hvU]
      exact ((convex_ball z₀ (2 * t)).isPreconnected.image pt
        OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn hv hVsub
    obtain ⟨x, y, hy, hxy⟩ := hC₁ U f c.finish z₀ t ht hf (hUsub.trans sdiff_subset) hsub hfin hfinU
    obtain ⟨n', J, hJ, hJ2⟩ := hC₂ x y hy
    have hpt : ∀ᵐ B ∂adjLaw (γ ^ 2) 0 0, boxLim (dim γ) (B.map f) (dyadicSquare n j k) ^ 2 ≤
        (C₁ * ENNReal.ofReal ((t / y) ^ dim γ)) ^ 2 * (∑ p ∈ J, boxLim (dim γ) B (dyadicSquare n' p.1 p.2)) ^ 2 := by
      filter_upwards [ae_chord_facts hγ, h7] with B hB hm
      obtain ⟨m, hm1, hm2⟩ := hm
      rw [← mul_pow]
      exact pow_le_pow_left₀ zero_le ((hxy B hB.2.1 hB.1 hB.2.2 m hm1 n j k hS).trans
        (mul_le_mul_right (hJ B m hm2) _)) 2
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))]
    refine (mul_le_mul_right hJ2 _).trans (le_of_eq ?_)
    have h1 : ENNReal.ofReal ((t / y) ^ dim γ) ^ 2 * ENNReal.ofReal (y ^ (2 * dim γ)) =
        ENNReal.ofReal (t ^ (2 * dim γ)) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), sq_rpow (by positivity),
        ← Real.mul_rpow (by positivity) hy.le, div_mul_cancel₀ _ hy.ne']
    rw [← h1]
    push_cast
    ring
  · have hdU : Disjoint (pt '' Metric.ball z₀ (2 * t)) (closure U) :=
      (Set.disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hVU)).closure_right hVo
    have hzero : ∀ᵐ B ∂adjLaw (γ ^ 2) 0 0, boxLim (dim γ) (B.map f) (dyadicSquare n j k) ^ 2 = 0 := by
      filter_upwards [ae_chord_facts hγ] with B hB
      have htr : (B.map f).trace = f '' B.trace := Lib.N19_2.trace_map_eq hB.1.2.2 hf.1.2
      obtain ⟨q, -, hq⟩ := hfin
      have hne : (B.map f).finiteTrace.Nonempty := by
        refine ⟨q, ?_⟩
        change pt q ∈ (B.map f).trace
        rw [htr, hq, ← hf.2.1]
        exact mem_image_of_mem f ⟨0, left_mem_Icc.2 zero_le_one, hB.1.1⟩
      have h0 : boxLim (dim γ) (B.map f) (dyadicSquare n j k) ≤ ∑ i ∈ (∅ : Finset ℕ), 0 := by
        refine C6Stop.boxLim_le_sum ∅ (fun _ => ∅) _ (by simp) (by simp) ht (fun z hzS w hw hzw => ?_) hne
        exfalso
        have h1 : pt w ∈ closure U := by
          have h2 : pt w ∈ f '' B.trace := htr ▸ hw
          have h3 := hf.1.2.image_closure (image_mono hB.1.2.2 h2)
          rwa [hf.1.1.2.2.1.image_eq] at h3
        have h4 : dist z z₀ ≤ t := hS hzS
        have h5 := dist_triangle w z z₀
        rw [dist_comm w z] at h5
        exact Set.disjoint_left.1 hdU ⟨w, Metric.mem_ball.2 (by linarith), rfl⟩ h1
      rw [Finset.sum_empty, nonpos_iff_eq_zero] at h0
      rw [h0, zero_pow two_ne_zero]
    rw [lintegral_congr_ae hzero, lintegral_zero]
    exact zero_le

/-- **The second moment after the stop.** -/
theorem sq_boxLim_hits {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h2 : SquareMoment γ)
    (h7 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ m : Measure ℝ, IsArcMeasure (dim γ) A m ∧ BoxMass (dim γ) A m) :
    ∃ C : ℝ≥0, ∀ (z₀ : ℂ) (t : ℝ), 0 < t → 8 * t ≤ z₀.im →
      ∀ (n j : ℤ) (k : ℕ), 0 < k → dyadicSquare n j k ⊆ Metric.closedBall z₀ t →
        ∫⁻ A in (ballStop z₀ (2 * t)).hits, boxLim (dim γ) A (dyadicSquare n j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
          C * ENNReal.ofReal (t ^ (2 * dim γ)) * adjLaw (γ ^ 2) 0 0 (ballStop z₀ (2 * t)).hits := by
  obtain ⟨C, hC⟩ := lintegral_rest_le hγ h2 h7
  refine ⟨C, fun z₀ t ht hz n j k _ hS => ?_⟩
  set P := adjLaw (γ ^ 2) 0 0 with hP
  set S := ballStop z₀ (2 * t) with hSdef
  have hSv : S.Valid := ballStop_valid _ _
  have hk : 0 < γ ^ 2 := by
    have := hγ.1
    positivity
  have hfacts := ae_chord_facts hγ
  have hrest := Lib.StrongMarkov.restart_bare_of_pos hk hSv
  rw [← Lib.N14_2.zero_pair hk, ← hP] at hrest
  have hlive : P.restrict S.live = P.restrict S.hits := by
    refine Measure.restrict_congr_set (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hfacts] with A hA
    refine ⟨fun h => h.1, fun h => ⟨h, fun hcut => ?_⟩⟩
    obtain ⟨q, -, hq⟩ := (cut_facts hA.1.1 (by linarith) h).2
    rw [← hSdef, hcut, hA.1.2.1] at hq
    exact OnePoint.coe_ne_infty _ hq
  rw [hlive] at hrest
  obtain ⟨K, ⟨hF, hG, hKm, -, hrect⟩, hR⟩ := hrest
  set h : Curve → ℝ≥0∞ := fun A => boxLim (dim γ) A (dyadicSquare n j k) ^ 2 with hh
  have hhm : Measurable h := (measurable_boxLim _ _ _ _).pow_const 2
  have hKc : AEMeasurable (fun A => K (S.cut A)) (P.restrict S.hits) := hKm.comp_aemeasurable hF
  have hbind : (P.restrict S.hits).map S.tail = (P.restrict S.hits).bind fun A => K (S.cut A) := by
    ext B hB
    rw [Measure.map_apply_of_aemeasurable hG hB, Measure.bind_apply hB hKc]
    have h1 := hrect univ B MeasurableSet.univ hB
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h1
    exact h1
  calc ∫⁻ A in S.hits, h A ∂P = ∫⁻ A in S.hits, h (S.tail A) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hfacts, ae_restrict_mem hSv.1] with A hA hhit
        simp only [hh]
        rw [boxLim_eq_tail hA.2.1 ht hhit hS]
    _ = ∫⁻ A in S.hits, ∫⁻ B, h B ∂K (S.cut A) ∂P := by
        rw [← lintegral_map' hhm.aemeasurable hG, hbind, Measure.lintegral_bind hKc hhm.aemeasurable]
    _ ≤ ∫⁻ _A in S.hits, C * ENNReal.ofReal (t ^ (2 * dim γ)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_of_ae_map hF hR, ae_restrict_of_ae hfacts, ae_restrict_mem hSv.1] with A hA hfA hhit
        obtain ⟨U, f, ν, hU, hf, rfl, hfm, hlaw⟩ := hA
        rw [← hlaw, lintegral_map' hhm.aemeasurable hfm]
        have hcut := cut_facts hfA.1.1 (by linarith) hhit
        exact hC z₀ t ht hz (S.cut A) U f hU hf hcut.1 hcut.2 n j k hS
    _ = _ := setLIntegral_const _ _

/-! ### The second moment on squares -/

/-- `G` at two points at distance at most an eighth of the height. -/
private lemma green_le {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {z w : ℂ} (hz : 0 < z.im) (h : ‖w - z‖ ≤ z.im / 8) :
    green γ z ≤ 2 ^ (2 - dim γ) * 4 ^ (8 / γ ^ 2 - 1) * green γ w := by
  have hd := dim_mem_Ioo hγ
  have him := (Complex.abs_im_le_norm (w - z)).trans h
  rw [Complex.sub_im, abs_le] at him
  have hw : 0 < w.im := by linarith [him.1]
  have hzn : z.im ≤ ‖z‖ := Complex.im_le_norm z
  have hwn : w.im ≤ ‖w‖ := Complex.im_le_norm w
  have hwz : ‖w‖ ≤ 2 * ‖z‖ := by linarith [norm_le_insert' w z]
  have he : 0 ≤ 8 / γ ^ 2 - 1 := by
    have h1 := hγ.1
    have h2 : γ ^ 2 ≤ 4 := by nlinarith [hγ.2]
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  have h1 : z.im ^ (dim γ - 2) ≤ 2 ^ (2 - dim γ) * w.im ^ (dim γ - 2) := by
    have h2 : (w.im / 2) ^ (dim γ - 2) = 2 ^ (2 - dim γ) * w.im ^ (dim γ - 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow hw.le (by norm_num), Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        neg_sub, mul_comm]
    rw [← h2]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [him.2]) (by linarith [hd.2])
  have h3 : (z.im / ‖z‖) ^ (8 / γ ^ 2 - 1) ≤ 4 ^ (8 / γ ^ 2 - 1) * (w.im / ‖w‖) ^ (8 / γ ^ 2 - 1) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ he
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [him.1, norm_nonneg z, norm_nonneg w]
  unfold green
  calc _ ≤ (2 ^ (2 - dim γ) * w.im ^ (dim γ - 2)) * (4 ^ (8 / γ ^ 2 - 1) * (w.im / ‖w‖) ^ (8 / γ ^ 2 - 1)) :=
        mul_le_mul h1 h3 (by positivity) (by positivity)
    _ = _ := by ring

/-- The bound for all squares whose height is at least `a` times their side. -/
private def SqBound (γ : ℝ) (a : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ (n j : ℤ) (k : ℕ), a ≤ k →
    ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
      C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) * ∫⁻ z in dyadicSquare n j k, ENNReal.ofReal (green γ z)

private lemma child_subset (n j : ℤ) (k : ℕ) {a b : ℕ} (ha : a < 2) (hb : b < 2) :
    dyadicSquare (n + 1) (2 * j + a) (2 * k + b) ⊆ dyadicSquare n j k := by
  have hu : (2 : ℝ) ^ (-n) = 2 * (2 : ℝ) ^ (-(n + 1)) := by
    rw [neg_add, zpow_add₀ two_ne_zero]
    norm_num
    ring
  have hu0 : (0 : ℝ) < (2 : ℝ) ^ (-(n + 1)) := by positivity
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 ha
  have hb1 : (b : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  push_cast at h1 h2 h3 h4
  change (_ ≤ z.re ∧ z.re < _) ∧ _ ≤ z.im ∧ z.im < _
  rw [hu]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

private lemma sqBound_half {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h5 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, BoxLimits (dim γ) A) {a : ℕ}
    (ha : 0 < a) (h : SqBound γ (2 * a)) : SqBound γ a := by
  obtain ⟨C, hC⟩ := h
  refine ⟨64 * C, fun n j k hk => ?_⟩
  have hd := dim_mem_Ioo hγ
  set J := Finset.range 2 ×ˢ Finset.range 2 with hJ
  have hcard : (J.card : ℝ≥0∞) = 4 := by
    rw [hJ, Finset.card_product, Finset.card_range]
    norm_num
  set I := ∫⁻ z in dyadicSquare n j k, ENNReal.ofReal (green γ z) with hI
  have hpow : (2 : ℝ) ^ (-(dim γ) * ((n + 1 : ℤ) : ℝ)) ≤ (2 : ℝ) ^ (-(dim γ) * (n : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith [hd.1]
  have hterm : ∀ p ∈ J, ∫⁻ A, boxLim (dim γ) A (dyadicSquare (n + 1) (2 * j + p.1) (2 * k + p.2)) ^ 2
      ∂adjLaw (γ ^ 2) 0 0 ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) * I := fun p hp => by
    have h1 := Finset.mem_range.1 (Finset.mem_product.1 hp).1
    have h2 := Finset.mem_range.1 (Finset.mem_product.1 hp).2
    refine (hC (n + 1) (2 * j + p.1) (2 * k + p.2) (by omega)).trans ?_
    exact mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow) _)
      (lintegral_mono_set (child_subset n j k h1 h2))
  calc ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0
      ≤ ∫⁻ A, (J.card : ℝ≥0∞) ^ 2 * ∑ p ∈ J, boxLim (dim γ) A (dyadicSquare (n + 1) (2 * j + p.1) (2 * k + p.2)) ^ 2
          ∂adjLaw (γ ^ 2) 0 0 := by
        refine lintegral_mono_ae ?_
        filter_upwards [h5] with A hA
        rw [hA.children n j k (by omega), ← Finset.sum_product']
        exact sq_sum_le J _
    _ = (J.card : ℝ≥0∞) ^ 2 * ∑ p ∈ J, ∫⁻ A, boxLim (dim γ) A (dyadicSquare (n + 1) (2 * j + p.1) (2 * k + p.2)) ^ 2
          ∂adjLaw (γ ^ 2) 0 0 := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
          lintegral_finsetSum _ fun p _ => (measurable_boxLim _ _ _ _).pow_const 2]
    _ ≤ (J.card : ℝ≥0∞) ^ 2 * ∑ _p ∈ J, C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) * I :=
        mul_le_mul_right (Finset.sum_le_sum hterm) _
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        push_cast
        ring

private lemma sqBound_eight {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h1 : OnePoint γ) (h2 : SquareMoment γ)
    (h7 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ m : Measure ℝ, IsArcMeasure (dim γ) A m ∧ BoxMass (dim γ) A m) :
    SqBound γ 8 := by
  obtain ⟨C₁, hC₁⟩ := prob_ballStop_le hγ h1
  obtain ⟨C₂, hC₂⟩ := sq_boxLim_hits hγ h2 h7
  have hD0 : (0 : ℝ) ≤ 2 ^ (2 - dim γ) * 4 ^ (8 / γ ^ 2 - 1) := by positivity
  set D : ℝ≥0 := (2 ^ (2 - dim γ) * 4 ^ (8 / γ ^ 2 - 1) : ℝ).toNNReal with hD
  refine ⟨C₂ * C₁ * (2 * D), fun n j k hk => ?_⟩
  set S := dyadicSquare n j k with hS
  set t : ℝ := (2 : ℝ) ^ (-n) with ht
  have ht0 : 0 < t := by positivity
  set z₀ : ℂ := ⟨(j + 1 / 2) * t, (k + 1 / 2) * t⟩ with hz₀
  have hk8 : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have him : 8 * t ≤ z₀.im := by
    change 8 * t ≤ (k + 1 / 2) * t
    nlinarith
  have hnorm : ∀ z ∈ S, ‖z - z₀‖ ≤ t := fun z hz => by
    obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hz
    rw [← ht] at h3 h4 h5 h6
    have h7 : |(z - z₀).re| ≤ t / 2 := by
      rw [Complex.sub_re, abs_le]
      constructor <;> simp only [hz₀] <;> linarith
    have h8 : |(z - z₀).im| ≤ t / 2 := by
      rw [Complex.sub_im, abs_le]
      constructor <;> simp only [hz₀] <;> linarith
    linarith [Complex.norm_le_abs_re_add_abs_im (z - z₀)]
  have hball : Metric.ball z₀ (t / 2) ⊆ S := fun z hz => by
    have h3 := mem_ball_iff_norm.1 hz
    have h4 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h3)
    have h5 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h3)
    rw [Complex.sub_re] at h4
    rw [Complex.sub_im] at h5
    simp only [hz₀] at h4 h5
    change (_ ≤ z.re ∧ z.re < _) ∧ _ ≤ z.im ∧ z.im < _
    rw [← ht]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h4.1, h4.2, h5.1, h5.2]
  have hvol : ENNReal.ofReal (t ^ 2) ≤ 2 * volume S := by
    have h3 : ENNReal.ofReal (t ^ 2) ≤ 2 * volume (Metric.ball z₀ (t / 2)) := by
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        show ((NNReal.pi : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal Real.pi from
          (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [Real.two_le_pi, sq_nonneg t]
    exact h3.trans (mul_le_mul_right (measure_mono hball) _)
  have hint : ENNReal.ofReal (green γ z₀) * volume S ≤ D * ∫⁻ z in S, ENNReal.ofReal (green γ z) := by
    rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    have hSm : MeasurableSet S := (measurableSet_Ico.preimage Complex.measurable_re).inter
      (measurableSet_Ico.preimage Complex.measurable_im)
    refine setLIntegral_mono' hSm fun z hz => ?_
    change _ ≤ ENNReal.ofReal (2 ^ (2 - dim γ) * 4 ^ (8 / γ ^ 2 - 1)) * _
    rw [← ENNReal.ofReal_mul hD0]
    exact ENNReal.ofReal_le_ofReal (green_le hγ (by linarith) ((hnorm z hz).trans (by linarith)))
  have hpow : t ^ (2 * dim γ) * (green γ z₀ * t ^ (2 - dim γ)) = t ^ dim γ * (green γ z₀ * t ^ 2) := by
    have h3 : t ^ (2 * dim γ) * t ^ (2 - dim γ) = t ^ dim γ * t ^ 2 := by
      rw [← Real.rpow_add ht0, ← Real.rpow_two, ← Real.rpow_add ht0]
      congr 1
      ring
    linear_combination green γ z₀ * h3
  have htd : t ^ dim γ = (2 : ℝ) ^ (-(dim γ) * (n : ℝ)) := by
    rw [ht, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hg0 : 0 ≤ green γ z₀ := by
    have : 0 < z₀.im := by linarith
    unfold green
    positivity
  have hoff : ∫⁻ A, boxLim (dim γ) A S ^ 2 ∂adjLaw (γ ^ 2) 0 0 =
      ∫⁻ A in (ballStop z₀ (2 * t)).hits, boxLim (dim γ) A S ^ 2 ∂adjLaw (γ ^ 2) 0 0 := by
    rw [← lintegral_indicator (ballStop_valid z₀ (2 * t)).1]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_chord_facts hγ] with A hA
    by_cases hhit : A ∈ (ballStop z₀ (2 * t)).hits
    · rw [indicator_of_mem hhit]
    rw [indicator_of_notMem hhit]
    have hne : A.finiteTrace.Nonempty := ⟨0, 0, left_mem_Icc.2 zero_le_one, hA.1.1⟩
    have h0 : boxLim (dim γ) A S ≤ ∑ i ∈ (∅ : Finset ℕ), 0 := by
      refine C6Stop.boxLim_le_sum ∅ (fun _ => ∅) _ (by simp) (by simp) ht0 (fun z hzS w hw hzw => ?_) hne
      have h3 : dist z z₀ ≤ t := (dist_eq_norm z z₀).trans_le (hnorm z hzS)
      have h4 := dist_triangle w z z₀
      rw [dist_comm w z] at h4
      exact absurd (mem_hits.2 ⟨w, hw, by linarith⟩) hhit
    rw [Finset.sum_empty, nonpos_iff_eq_zero] at h0
    rw [h0, zero_pow two_ne_zero]
  calc ∫⁻ A, boxLim (dim γ) A S ^ 2 ∂adjLaw (γ ^ 2) 0 0
      ≤ C₂ * ENNReal.ofReal (t ^ (2 * dim γ)) * (C₁ * ENNReal.ofReal (green γ z₀ * t ^ (2 - dim γ))) := by
        rw [hoff]
        exact (hC₂ z₀ t ht0 him n j k (by omega) fun z hz => mem_closedBall_iff_norm.2 (hnorm z hz)).trans
          (mul_le_mul_right (hC₁ z₀ t ht0 him) _)
    _ = C₂ * C₁ * (ENNReal.ofReal (t ^ dim γ) * (ENNReal.ofReal (green γ z₀) * ENNReal.ofReal (t ^ 2))) := by
        rw [← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_mul (p := t ^ dim γ) (by positivity), ← hpow,
          ENNReal.ofReal_mul (p := t ^ (2 * dim γ)) (by positivity)]
        ring
    _ ≤ C₂ * C₁ * (ENNReal.ofReal (t ^ dim γ) * (2 * (D * ∫⁻ z in S, ENNReal.ofReal (green γ z)))) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        calc _ ≤ ENNReal.ofReal (green γ z₀) * (2 * volume S) := mul_le_mul_right hvol _
          _ = 2 * (ENNReal.ofReal (green γ z₀) * volume S) := by ring
          _ ≤ _ := mul_le_mul_right hint _
    _ = _ := by
        rw [htd]
        push_cast
        ring

/-- **The second moment on squares**: the last clause of `chord_content`, with one constant. -/
theorem second_moment_boxLim {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h1 : OnePoint γ)
    (h5 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, BoxLimits (dim γ) A) (h2 : SquareMoment γ)
    (h7 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ m : Measure ℝ, IsArcMeasure (dim γ) A m ∧ BoxMass (dim γ) A m) :
    ∃ C : ℝ≥0, ∀ (n j : ℤ) (k : ℕ), 0 < k →
      ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) *
          ∫⁻ z in dyadicSquare n j k, ENNReal.ofReal (green γ z) := by
  obtain ⟨C, hC⟩ := sqBound_half hγ h5 one_pos (sqBound_half hγ h5 two_pos (sqBound_half hγ h5 four_pos
    (sqBound_eight hγ h1 h2 h7)))
  exact ⟨C, fun n j k hk => hC n j k hk⟩

end MoT.N23
