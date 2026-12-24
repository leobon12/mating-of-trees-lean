import MoT.Pf.S17_N17_5b

/-!
# N17.5, part 3: levels in `(0,1]` seen from the path `u + β_t + d t`

The levels `u` at which all zeros lie before time one have mean measure `d`, and at such a level
the path after the last zero has the conditioned law, independently of the level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Pf.S17_N17_5c

open MoT.Pf.S17_N17_5a MoT.Pf.S17_N17_5b MoT.Lev

variable {d : ℝ}

/-- The future minimum of `w + d·` after time `t`, read at countably many times. -/
def J (d : ℝ) (t : ℝ≥0) (w : HalfPath) : ℝ := ⨅ r : ℚ≥0, driftP d w (max t r)

theorem measurable_J (d : ℝ) (t : ℝ≥0) : Measurable (J d t) :=
  .iInf fun _ => (ContinuousMap.measurable_eval _).comp (measurable_driftP d)

/-- The minimum over `[t,∞)` is attained, and it is `J`. -/
theorem J_spec {w : HalfPath} (hw : Up d w) (t : ℝ≥0) :
    ∃ m, t ≤ m ∧ J d t w = driftP d w m ∧ ∀ s, t ≤ s → J d t w ≤ driftP d w s := by
  set X := driftP d w with hX
  have hXt : Tendsto (fun s => X s) atTop atTop := hw.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hXt.eventually_ge_atTop (X t))
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := t) (b := max N t)).exists_isMinOn
    ⟨_, le_rfl, le_max_right _ _⟩ X.continuous.continuousOn
  have hall : ∀ s, t ≤ s → X m ≤ X s := by
    intro s hs
    rcases le_total s (max N t) with h | h
    · exact isMinOn_iff.1 hmin s ⟨hs, h⟩
    · exact (isMinOn_iff.1 hmin _ ⟨le_rfl, le_max_right _ _⟩).trans
        (hN _ ((le_max_left _ _).trans h))
  have hbdd : BddBelow (range fun r : ℚ≥0 => X (max t r)) :=
    ⟨X m, by rintro _ ⟨r, rfl⟩; exact hall _ (le_max_left _ _)⟩
  have hJ : J d t w = X m := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
      (le_ciInf fun r => hall _ (le_max_left _ _))
    rcases eq_or_lt_of_le hm.1 with h | h
    · have : J d t w ≤ X m := by
        refine (ciInf_le hbdd 0).trans (le_of_eq ?_)
        simp [← h]
      linarith
    have hU : IsOpen {s | X s < X m + ε} := isOpen_lt X.continuous continuous_const
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds
      (hU.mem_nhds (show X m < X m + ε by linarith)) ⟨t, h⟩
    obtain ⟨r, hr1, hr2⟩ := rat_btwn_nnreal (max_lt hl h)
    refine (ciInf_le hbdd r).trans_lt ?_
    rw [max_eq_right ((le_max_right _ _).trans hr1.le)]
    exact hsub ⟨(le_max_left _ _).trans_lt hr1, hr2.le⟩
  exact ⟨m, hm.1, hJ, fun s hs => hJ ▸ hall s hs⟩

theorem J_zero_nonpos {w : HalfPath} (hw : Up d w) : J d 0 w ≤ 0 := by
  obtain ⟨m, _, _, h⟩ := J_spec hw 0
  simpa [driftP, hw.1] using h 0 le_rfl

theorem J_mono {w : HalfPath} (hw : Up d w) : J d 0 w ≤ J d 1 w := by
  obtain ⟨m, _, hm, _⟩ := J_spec hw 1
  obtain ⟨_, _, _, h⟩ := J_spec hw 0
  exact hm ▸ h m zero_le

/-- The path after time one, started again at zero. -/
def theta1 (w : HalfPath) : HalfPath :=
  ⟨fun t => w (1 + t) - w 1, (w.continuous.comp (by fun_prop)).sub continuous_const⟩

theorem measurable_theta1 : Measurable theta1 :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

theorem measurePreserving_theta1 : MeasurePreserving theta1 wiener wiener :=
  ⟨measurable_theta1, map_eq_wiener measurable_theta1.aemeasurable (pre_wiener.shift 1)⟩

theorem J_one {w : HalfPath} (hw : Up d w) (hθ : Up d (theta1 w)) :
    J d 1 w = J d 0 (theta1 w) + (w 1 + d) := by
  have e (s : ℝ≥0) : driftP d w (1 + s) = driftP d (theta1 w) s + (w 1 + d) := by
    simp [driftP, theta1]
    ring
  obtain ⟨m, hm1, hm, hmin⟩ := J_spec hw 1
  obtain ⟨n, _, hn, hnin⟩ := J_spec hθ 0
  refine le_antisymm ?_ ?_
  · have := hmin (1 + n) le_self_add
    rwa [e, ← hn] at this
  · have := hnin (m - 1) zero_le
    have e' := e (m - 1)
    rw [add_tsub_cancel_of_le hm1] at e'
    rw [hm, e']
    linarith

theorem integrable_eval (t : ℝ≥0) : Integrable (fun w : HalfPath => w t) wiener :=
  (pre_wiener.isGaussianProcess.hasGaussianLaw_eval t).integrable

/-- The increase of the future minimum between times `0` and `1` has mean `d`. -/
theorem lintegral_J (hd : 0 < d) :
    ∫⁻ w, ENNReal.ofReal (J d 1 w - J d 0 w) ∂wiener = ENNReal.ofReal d := by
  have hup := ae_up hd
  have hθ : ∀ᵐ w ∂wiener, Up d (theta1 w) :=
    measurePreserving_theta1.quasiMeasurePreserving.ae hup
  set φ : ℕ → ℝ → ℝ := fun K x => max x (-(K : ℝ)) with hφ
  have hφm (K : ℕ) : Measurable (φ K) := measurable_id.max measurable_const
  set Zf : HalfPath → ℝ := fun w => w 1 + d with hZ
  have hZi : Integrable Zf wiener := (integrable_eval 1).add (integrable_const d)
  have hZint : ∫ w, Zf w ∂wiener = d := by
    rw [integral_add (integrable_eval 1) (integrable_const d), pre_wiener.integral_eval]
    simp
  set g : ℕ → HalfPath → ℝ := fun K w => φ K (J d 1 w) - φ K (J d 0 w) with hg
  have hgm (K : ℕ) : Measurable (g K) :=
    ((hφm K).comp (measurable_J d 1)).sub ((hφm K).comp (measurable_J d 0))
  have hg0 : ∀ᵐ w ∂wiener, ∀ K, 0 ≤ g K w := by
    filter_upwards [hup] with w hw K
    exact sub_nonneg.2 (max_le_max (J_mono hw) le_rfl)
  have hgmono : ∀ᵐ w ∂wiener, Monotone fun K => g K w := by
    filter_upwards [hup] with w hw K L hKL
    have h := J_mono hw
    have hc : -(L : ℝ) ≤ -(K : ℝ) := neg_le_neg (Nat.cast_le.2 hKL)
    simp only [hg, hφ]
    rcases le_total (J d 0 w) (-(K : ℝ)) with h1 | h1 <;>
      rcases le_total (J d 1 w) (-(K : ℝ)) with h2 | h2 <;>
      rcases le_total (J d 0 w) (-(L : ℝ)) with h3 | h3 <;>
      rcases le_total (J d 1 w) (-(L : ℝ)) with h4 | h4 <;>
      simp only [max_eq_left, max_eq_right, h1, h2, h3, h4] <;> linarith
  have hglim : ∀ᵐ w ∂wiener, ∀ᶠ K : ℕ in atTop, g K w = J d 1 w - J d 0 w := by
    filter_upwards [hup] with w hw
    have h := J_mono hw
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-(J d 0 w))] with K hK
    simp only [hg, hφ]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  -- the integrals of the truncations converge to `d`
  have hint0 (K : ℕ) : Integrable (fun w => φ K (J d 0 w)) wiener := by
    refine Integrable.of_bound ((hφm K).comp (measurable_J d 0)).aestronglyMeasurable K ?_
    filter_upwards [hup] with w hw
    have h := J_zero_nonpos hw
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_right _ _, max_le (h.trans (Nat.cast_nonneg _))
      (neg_le_self (Nat.cast_nonneg _))⟩
  have hinc (K : ℕ) : ∀ᵐ w ∂wiener, ‖φ K (J d 0 (theta1 w) + Zf w) - φ K (J d 0 (theta1 w))‖
      ≤ ‖Zf w‖ := by
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq (by rw [add_sub_cancel_left]))
  have hmeasθ (K : ℕ) : Measurable fun w =>
      φ K (J d 0 (theta1 w) + Zf w) - φ K (J d 0 (theta1 w)) := by
    have h1 := (measurable_J d 0).comp measurable_theta1
    exact ((hφm K).comp (h1.add ((ContinuousMap.measurable_eval 1).add_const d))).sub
      ((hφm K).comp h1)
  have hgint (K : ℕ) : Integrable (g K) wiener ∧ ∫ w, g K w ∂wiener =
      ∫ w, (φ K (J d 0 (theta1 w) + Zf w) - φ K (J d 0 (theta1 w))) ∂wiener := by
    have h2 : Integrable (fun w => φ K (J d 0 (theta1 w))) wiener :=
      (measurePreserving_theta1.integrable_comp (hint0 K).aestronglyMeasurable).2 (hint0 K)
    have h3 : Integrable (fun w => φ K (J d 0 (theta1 w) + Zf w) - φ K (J d 0 (theta1 w)))
        wiener := hZi.mono (hmeasθ K).aestronglyMeasurable (hinc K)
    have h1 : Integrable (fun w => φ K (J d 1 w)) wiener := by
      refine (h3.add h2).congr ?_
      filter_upwards [hup, hθ] with w hw hw'
      simp only [Pi.add_apply, J_one hw hw', hZ, sub_add_cancel]
    refine ⟨h1.sub (hint0 K), ?_⟩
    have e0 : ∫ w, φ K (J d 0 w) ∂wiener = ∫ w, φ K (J d 0 (theta1 w)) ∂wiener := by
      conv_lhs => rw [← measurePreserving_theta1.map_eq]
      exact integral_map measurable_theta1.aemeasurable
        ((hφm K).comp (measurable_J d 0)).aestronglyMeasurable
    simp only [hg]
    rw [integral_sub h1 (hint0 K), e0, ← integral_sub h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [hup, hθ] with w hw hw'
    simp only [J_one hw hw', hZ]
  have hlim : Tendsto (fun K => ∫ w, g K w ∂wiener) atTop (𝓝 d) := by
    have h : Tendsto (fun K => ∫ w, (φ K (J d 0 (theta1 w) + Zf w) - φ K (J d 0 (theta1 w)))
        ∂wiener) atTop (𝓝 (∫ w, Zf w ∂wiener)) := by
      refine tendsto_integral_of_dominated_convergence (fun w => ‖Zf w‖)
        (fun K => (hmeasθ K).aestronglyMeasurable) hZi.norm hinc ?_
      refine Eventually.of_forall fun w => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (max (-(J d 0 (theta1 w))) (-(J d 0 (theta1 w) + Zf w)))] with K hK
      have h1 := (le_max_left _ _).trans hK
      have h2 := (le_max_right _ _).trans hK
      simp only [hφ]
      rw [max_eq_left (by linarith), max_eq_left (by linarith), add_sub_cancel_left]
    rw [hZint] at h
    exact h.congr fun K => (hgint K).2.symm
  have h1 : Tendsto (fun K => ∫⁻ w, ENNReal.ofReal (g K w) ∂wiener) atTop
      (𝓝 (∫⁻ w, ENNReal.ofReal (J d 1 w - J d 0 w) ∂wiener)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun K => (hgm K).ennreal_ofReal.aemeasurable) ?_ ?_
    · filter_upwards [hgmono] with w hw K L hKL
      exact ENNReal.ofReal_le_ofReal (hw hKL)
    · filter_upwards [hglim] with w hw
      exact tendsto_const_nhds.congr' (hw.mono fun K h => (congrArg ENNReal.ofReal h).symm)
  have h2 : Tendsto (fun K => ∫⁻ w, ENNReal.ofReal (g K w) ∂wiener) atTop
      (𝓝 (ENNReal.ofReal d)) := by
    refine (ENNReal.tendsto_ofReal hlim).congr fun K => ?_
    exact ofReal_integral_eq_lintegral_ofReal (hgint K).1 (hg0.mono fun w h => h K)
  exact tendsto_nhds_unique h1 h2

/-! ## The levels -/

/-- `u + w_t + d t`. -/
def Zp (d u : ℝ) (w : HalfPath) : HalfPath :=
  ⟨fun t => u + driftP d w t, continuous_const.add (driftP d w).continuous⟩

theorem measurable_Zp (d : ℝ) : Measurable fun p : ℝ × HalfPath => Zp d p.1 p.2 :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    measurable_fst.add
      ((ContinuousMap.measurable_eval t).comp ((measurable_driftP d).comp measurable_snd))

def Lz (x : HalfPath) : ℝ≥0 := (lastQ x).toNNReal

theorem measurable_Lz : Measurable Lz := measurable_lastQ.ennreal_toNNReal

/-- The levels with all zeros before time one, and the path after the last zero in `A`. -/
def E (d : ℝ) (A : Set HalfPath) : Set (ℝ × HalfPath) :=
  {p | J d 0 p.2 ≤ -p.1 ∧ -p.1 < J d 1 p.2 ∧ after (Lz (Zp d p.1 p.2)) (Zp d p.1 p.2) ∈ A}

theorem measurableSet_E (d : ℝ) {A : Set HalfPath} (hA : MeasurableSet A) :
    MeasurableSet (E d A) := by
  refine (measurableSet_le ((measurable_J d 0).comp measurable_snd) measurable_fst.neg).inter
    ((measurableSet_lt measurable_fst.neg ((measurable_J d 1).comp measurable_snd)).inter ?_)
  exact (measurable_after.comp
    ((measurable_Lz.comp (measurable_Zp d)).prodMk (measurable_Zp d))) hA

theorem lastVisit_eq_of {x : HalfPath} {z : ℝ≥0} (hz : x z = 0) (h : ∀ t, z < t → x t ≠ 0) :
    lastVisit x 0 = z :=
  IsGreatest.csSup_eq (s := {t | x t = 0}) ⟨hz, fun t ht => le_of_not_gt fun h' => h t h' ht⟩

/-- The event at one level, through the first hit and the path after it. -/
theorem mem_E {u : ℝ} {w : HalfPath} (hw : Up d w) (A : Set HalfPath) :
    (u, w) ∈ E d A ↔ w ∈ hits d (-u) ∧ hit d (-u) w + Lz (post d (-u) w) < 1 ∧
      after (Lz (post d (-u) w)) (post d (-u) w) ∈ A := by
  have hXt : Tendsto (fun s => driftP d w s) atTop atTop := hw.2
  have hJ0 : J d 0 w ≤ -u ↔ w ∈ hits d (-u) := by
    obtain ⟨m, _, hm, hmin⟩ := J_spec hw 0
    refine ⟨fun h => ?_, fun ⟨t, ht⟩ => ht ▸ hmin t zero_le⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hXt.eventually_ge_atTop (-u))
    obtain ⟨v, _, hv⟩ := intermediate_value_Icc (le_max_left m N)
      (driftP d w).continuous.continuousOn
      (show -u ∈ Icc (driftP d w m) (driftP d w (max m N)) from
        ⟨hm ▸ h, hN _ (le_max_right _ _)⟩)
    exact ⟨v, hv⟩
  by_cases hh : w ∈ hits d (-u)
  swap
  · exact ⟨fun h => absurd (hJ0.1 h.1) hh, fun h => absurd h.1 hh⟩
  set τ := hit d (-u) w with hτ
  set y := post d (-u) w with hy
  have hτm : driftP d w τ = -u := hit_mem hh
  have hy0 : y 0 = 0 := by
    change driftP d w (τ + 0) - -u = 0
    rw [add_zero, hτm, sub_self]
  have hyt : Tendsto (fun s => y s) atTop atTop := by
    change Tendsto (fun s => driftP d w (τ + s) - -u) atTop atTop
    refine tendsto_atTop_add_const_right _ _ (hXt.comp ?_)
    exact tendsto_atTop_mono (fun s => le_add_self) tendsto_id
  obtain ⟨hlz, hpos⟩ := last_spec ⟨0, hy0⟩ hyt
  have hL : Lz y = lastVisit y 0 := by
    unfold Lz
    rw [lastQ_eq ⟨0, hy0⟩ hyt, ENNReal.toNNReal_coe]
  have hZy (s : ℝ≥0) : Zp d u w (τ + s) = y s := by
    change u + driftP d w (τ + s) = driftP d w (τ + s) - -u
    ring
  have hz : Zp d u w (τ + Lz y) = 0 := by rw [hZy, hL, hlz]
  have hafter : ∀ t, τ + Lz y < t → 0 < Zp d u w t := by
    intro t ht
    have h1 : τ ≤ t := le_self_add.trans ht.le
    obtain ⟨s, rfl⟩ := exists_add_of_le h1
    rw [hZy]
    exact hpos s (hL ▸ lt_of_add_lt_add_left ht)
  have hZt : Tendsto (fun s => Zp d u w s) atTop atTop :=
    tendsto_atTop_add_const_left _ u hXt
  have hLZ : Lz (Zp d u w) = τ + Lz y := by
    unfold Lz
    rw [lastQ_eq ⟨_, hz⟩ hZt, ENNReal.toNNReal_coe,
      lastVisit_eq_of hz fun t ht => (hafter t ht).ne']
    rfl
  have haf : after (Lz (Zp d u w)) (Zp d u w) = after (Lz y) y := by
    ext s
    change Zp d u w (Lz (Zp d u w) + s) = y (Lz y + s)
    rw [hLZ, add_assoc, hZy]
  have hJ1 : -u < J d 1 w ↔ τ + Lz y < 1 := by
    obtain ⟨m, hm1, hm, hmin⟩ := J_spec hw 1
    constructor
    · intro h
      by_contra hle
      push Not at hle
      have := hmin _ hle
      have e : driftP d w (τ + Lz y) = -u := by
        have h0 : u + driftP d w (τ + Lz y) = 0 := hz
        linarith
      linarith
    · intro h
      have := hafter m (h.trans_le hm1)
      change 0 < u + driftP d w m at this
      rw [hm]
      linarith
  show (J d 0 w ≤ -u ∧ -u < J d 1 w ∧ after (Lz (Zp d u w)) (Zp d u w) ∈ A) ↔ _
  rw [hJ0, hJ1, haf]

theorem wiener_E (hd : 0 < d) (u : ℝ) {A : Set HalfPath} (hA : MeasurableSet A) :
    wiener (Prod.mk u ⁻¹' E d A) = wiener (Prod.mk u ⁻¹' E d univ) * R d A := by
  set V : Set HalfPath → Set (ℝ≥0 × HalfPath) := fun B =>
    {q | q.1 + Lz q.2 < 1 ∧ after (Lz q.2) q.2 ∈ B} with hV
  have hVm (B : Set HalfPath) (hB : MeasurableSet B) : MeasurableSet (V B) := by
    refine (measurableSet_lt (measurable_fst.add (measurable_Lz.comp measurable_snd))
      measurable_const).inter ?_
    exact (measurable_after.comp
      ((measurable_Lz.comp measurable_snd).prodMk measurable_snd)) hB
  have hm := (measurable_hit d (-u)).prodMk (measurable_post d (-u))
  have e (B : Set HalfPath) (hB : MeasurableSet B) : wiener (Prod.mk u ⁻¹' E d B) =
      ((wiener.restrict (hits d (-u))).map (hit d (-u))).prod (D d) (V B) := by
    rw [← map_hit_post, Measure.map_apply hm (hVm B hB), Measure.restrict_apply (hm (hVm B hB))]
    refine measure_congr ?_
    filter_upwards [ae_up hd] with w hw
    refine propext ((mem_E hw B).trans ?_)
    exact and_comm
  have hsec (τ : ℝ≥0) (B : Set HalfPath) (hB : MeasurableSet B) :
      D d (Prod.mk τ ⁻¹' V B) = D d (Prod.mk τ ⁻¹' V univ) * R d B := by
    have eL : ∀ᵐ x : HalfPath ∂D d, lastVisit x 0 = Lz x := by
      filter_upwards [ae_D hd] with x h
      unfold Lz
      rw [lastQ_eq ⟨0, h.1⟩ h.2, ENNReal.toNNReal_coe]
    have key (C : Set HalfPath) : D d (Prod.mk τ ⁻¹' V C) =
        D d {x : HalfPath | lastVisit x 0 ∈ Iio (1 - τ) ∧ after (lastVisit x 0) x ∈ C} := by
      refine measure_congr ?_
      filter_upwards [eL] with x hx
      change (τ + Lz x < 1 ∧ after (Lz x) x ∈ C) =
        (lastVisit x 0 < 1 - τ ∧ after (lastVisit x 0) x ∈ C)
      rw [hx, lt_tsub_iff_left]
    have key' : D d (Prod.mk τ ⁻¹' V univ) =
        D d {x : HalfPath | lastVisit x 0 ∈ Iio (1 - τ)} := by
      rw [key]
      simp
    rw [key, key', last_after hd measurableSet_Iio hB]
  rw [e A hA, e univ .univ, Measure.prod_apply (hVm A hA), Measure.prod_apply (hVm univ .univ),
    ← lintegral_mul_const _ (measurable_measure_prodMk_left (hVm univ .univ))]
  exact lintegral_congr fun τ => hsec τ A hA

/-- The levels have mean measure `d`, and at them the path after the last zero is conditioned. -/
theorem measure_E (hd : 0 < d) {A : Set HalfPath} (hA : MeasurableSet A) :
    (volume.prod wiener) (E d A) = ENNReal.ofReal d * R d A := by
  have h1 : (volume.prod wiener) (E d univ) = ENNReal.ofReal d := by
    rw [Measure.prod_apply_symm (measurableSet_E d .univ), ← lintegral_J hd]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_up hd] with w hw
    have : (fun u : ℝ => (u, w)) ⁻¹' E d univ = Ioc (-J d 1 w) (-J d 0 w) := by
      ext u
      simp only [E, mem_preimage, mem_ofPred_eq, mem_univ, and_true, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this, Real.volume_Ioc]
    congr 1
    ring
  rw [← h1, Measure.prod_apply (measurableSet_E d hA), Measure.prod_apply (measurableSet_E d .univ),
    ← lintegral_mul_const _ (measurable_measure_prodMk_left (measurableSet_E d .univ))]
  exact lintegral_congr fun u => wiener_E hd u hA

/-! ## The path before the first hit -/

/-- The value of `u` at `s`, read by countably many values. -/
def evQ (u : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  limsup (fun n : ℕ => u (⌊s * (n + 1)⌋₊ / (n + 1))) atTop

theorem evQ_eq {u : ℝ≥0 → ℝ} (hu : Continuous u) (s : ℝ≥0) : evQ u s = u s := by
  have h : Tendsto (fun n : ℕ => (⌊s * (n + 1)⌋₊ : ℝ≥0) / (n + 1)) atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine ((tendsto_nat_floor_mul_div_atTop (R := ℝ) s.2).comp h1).congr fun n => ?_
    simp only [Function.comp_apply, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one]
    congr 2
  exact ((hu.tendsto s).comp h).limsup_eq

theorem measurable_evQ {α : Type*} [MeasurableSpace α] {u : α → ℝ≥0 → ℝ} {s : α → ℝ≥0}
    (hu : Measurable u) (hs : Measurable s) : Measurable fun a => evQ (u a) (s a) := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : α × ℕ => u p.1 (p.2 / (n + 1)) :=
    measurable_from_prod_countable_left fun k => by
      exact (measurable_pi_apply ((k : ℝ≥0) / (n + 1))).comp hu
  exact h.comp (measurable_id.prodMk
    (Nat.measurable_floor.comp (hs.mul_const ((n : ℝ≥0) + 1))))

/-- The path of the two-sided motion before its first zero, read backwards. -/
def past (d c : ℝ) (q2 w : HalfPath) : HalfPath :=
  ⟨fun t => -(c + driftP d w (hit d (-c) w - t) +
    (q2 (t - hit d (-c) w) - d * ((t - hit d (-c) w : ℝ≥0) : ℝ))), by
    have h1 : Continuous fun t : ℝ≥0 => driftP d w (hit d (-c) w - t) :=
      (driftP d w).continuous.comp (by fun_prop)
    have h2 : Continuous fun t : ℝ≥0 => q2 (t - hit d (-c) w) := q2.continuous.comp (by fun_prop)
    fun_prop⟩

/-- At a fixed level, the past up to the first hit and the path after it are independent. -/
theorem past_post (d c : ℝ) (q2 : HalfPath) {A G : Set HalfPath} (hA : MeasurableSet A)
    (hG : MeasurableSet G) :
    wiener {w | w ∈ hits d (-c) ∧ hit d (-c) w ≤ 1 ∧ past d c q2 w ∈ A ∧ post d (-c) w ∈ G} =
      wiener {w | w ∈ hits d (-c) ∧ hit d (-c) w ≤ 1 ∧ past d c q2 w ∈ A} * D d G := by
  have hA' : MeasurableSet[MeasurableSpace.comap (fun (f : HalfPath) (t : ℝ≥0) => f t)
      MeasurableSpace.pi] A := by
    rw [← comap_coe_halfPath]; exact hA
  obtain ⟨A', hA'm, hAA⟩ := hA'
  set τ : (ℝ≥0 → ℝ) → ℝ≥0 := fun u => (tauQ (-c) u).toNNReal with hτ
  have hτm : Measurable τ := (measurable_tauQ _).ennreal_toNNReal
  set V : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun u t =>
    -(c + evQ u (τ u - t) + (q2 (t - τ u) - d * ((t - τ u : ℝ≥0) : ℝ))) with hV
  have hVm : Measurable V := by
    refine measurable_pi_iff.2 fun t => ?_
    have h1 : Measurable fun u => t - τ u := measurable_const.sub hτm
    have h2 := measurable_evQ measurable_id (hτm.sub measurable_const : Measurable fun u => τ u - t)
    exact ((h2.const_add c).add ((q2.continuous.measurable.comp h1).sub
      (h1.coe_nnreal_real.const_mul d))).neg
  set S : Set (ℝ≥0 → ℝ) := {u | τ u ≤ 1} ∩ V ⁻¹' A' with hS
  have hSm : MeasurableSet S := (measurableSet_le hτm measurable_const).inter (hVm hA'm)
  have key := strong_markov d (-c) (A := S.indicator 1) (measurable_one.indicator hSm) hG
  have hmem : ∀ w ∈ hits d (-c), (stop d (-c) w ∈ S ↔
      hit d (-c) w ≤ 1 ∧ past d c q2 w ∈ A) := by
    intro w hw
    have e1 : τ (stop d (-c) w) = hit d (-c) w := by
      simp only [hτ, tauQ_stop hw, ENNReal.toNNReal_coe]
    have hc : Continuous (stop d (-c) w) :=
      (driftP d w).continuous.comp (continuous_id.min continuous_const)
    have e2 : V (stop d (-c) w) = fun t => past d c q2 w t := by
      funext t
      simp only [hV, e1, evQ_eq hc]
      change -(c + driftP d w (min (hit d (-c) w - t) (hit d (-c) w)) + _) = _
      rw [min_eq_left tsub_le_self]
      rfl
    simp only [hS, mem_inter_iff, mem_ofPred_eq, mem_preimage, e1, e2, ← hAA]
  have hsm : Measurable (stop d (-c)) := by
    refine measurable_pi_iff.2 fun t => ?_
    exact measurable_eval_path.comp
      ((measurable_driftP d).prodMk (measurable_const.min (measurable_hit d (-c))))
  have hTm : MeasurableSet (stop d (-c) ⁻¹' S) := hsm hSm
  have e1 : ∫⁻ w in hits d (-c), S.indicator 1 (stop d (-c) w) ∂wiener =
      wiener (stop d (-c) ⁻¹' S ∩ hits d (-c)) := by
    rw [← Measure.restrict_apply hTm, ← lintegral_indicator_one hTm]
    rfl
  have e2 : ∫⁻ w in hits d (-c), S.indicator 1 (stop d (-c) w) * G.indicator 1 (post d (-c) w)
      ∂wiener = wiener (stop d (-c) ⁻¹' S ∩ post d (-c) ⁻¹' G ∩ hits d (-c)) := by
    have hm := hTm.inter (measurable_post d (-c) hG)
    rw [← Measure.restrict_apply hm, ← lintegral_indicator_one hm]
    refine lintegral_congr fun w => ?_
    by_cases h1 : stop d (-c) w ∈ S <;> by_cases h2 : post d (-c) w ∈ G <;>
      simp [indicator, h1, h2]
  rw [e1, e2] at key
  have s1 : {w | w ∈ hits d (-c) ∧ hit d (-c) w ≤ 1 ∧ past d c q2 w ∈ A} =
      stop d (-c) ⁻¹' S ∩ hits d (-c) := by
    ext w
    exact ⟨fun h => ⟨(hmem w h.1).2 h.2, h.1⟩, fun h => ⟨h.2, (hmem w h.2).1 h.1⟩⟩
  have s2 : {w | w ∈ hits d (-c) ∧ hit d (-c) w ≤ 1 ∧ past d c q2 w ∈ A ∧ post d (-c) w ∈ G} =
      stop d (-c) ⁻¹' S ∩ post d (-c) ⁻¹' G ∩ hits d (-c) := by
    ext w
    exact ⟨fun ⟨h, h1, h2, h3⟩ => ⟨⟨(hmem w h).2 ⟨h1, h2⟩, h3⟩, h⟩,
      fun ⟨⟨h1, h3⟩, h⟩ => ⟨h, ((hmem w h).1 h1).1, ((hmem w h).1 h1).2, h3⟩⟩
  rw [s1, s2, key]

end MoT.Pf.S17_N17_5c
