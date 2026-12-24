import MoT.Pf.S22_G2a

/-!
# Two bounds for two real gaps

The gap `D = g_t x - g_t (-x)` reaches `c` before `±x` are swallowed with probability of order
`(2x/c)^(κ/2-2)`, and with the driver away from both images with at least that order. The test
functions and the stopped flow are in `MoT.Pf.S22_G2a`.
-/

namespace MoT.Pf.S22_G2

open QuantumZipper QuantumZipper.RS InteractingSLE MoT.Pf.S22_G2a
open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Topology Complex

/-! ### The two bounds -/

universe u

/-- The driver may be taken to start at `0`. -/
theorem exists_start_zero {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (κ : ℝ) :
    ∃ B' : ℝ≥0 → Ω → ℝ, IsPreBrownianReal B' P ∧ (∀ t, Measurable (B' t)) ∧
      (∀ ω, Continuous (B' · ω)) ∧ (∀ ω, B' 0 ω = 0) ∧
      ∀ᵐ ω ∂P, drive κ B ω = sDrive (√κ) B' ω := by
  have h0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  refine ⟨fun t ω => B t ω - B 0 ω, ?_, fun t => (hBm t).sub (hBm 0),
    fun ω => (hBc ω).sub continuous_const, fun ω => sub_self _, ?_⟩
  · refine hB.toIsPreBrownianReal.congr fun t => ?_
    filter_upwards [h0] with ω hω
    rw [hω, sub_zero]
  · filter_upwards [h0] with ω hω
    funext t
    simp [drive, sDrive, hω]

/-- l:jac, upper bound: the gap `D = g(x) - g(-x)` reaches `c` before a hit with probability
`≤ C (2x/c)^{α q}`. -/
theorem two_gaps_upper {κ : ℝ} (hκ : 4 < κ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → (∀ t, Measurable (B t)) → (∀ ω, Continuous (B · ω)) →
      ∀ x c : ℝ, 0 < x → 2 * x < c →
        P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < swallowTime (drive κ B ω) (x : ℂ) ∧
          ENNReal.ofReal t < swallowTime (drive κ B ω) ((-x : ℝ) : ℂ) ∧
          c ≤ (fwdMap (drive κ B ω) t (x : ℂ)).re - (fwdMap (drive κ B ω) t ((-x : ℝ) : ℂ)).re}
          ≤ C * (2 * x / c) ^ (α * (κ / 2 - 2)) := by
  obtain ⟨b, ε, hb, hε, hsup⟩ := exists_super hκ hα hα1
  set β := α * (κ / 2 - 2) with hβ
  have hβ0 : 0 < β := mul_pos hα (by linarith)
  have h4 : (0 : ℝ) < (1 / 4) ^ b := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨((1 / 4) ^ b + ε) / ε, by positivity, ?_⟩
  intro Ω _ P B hB hBm hBc x c hx hxc
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hc : 0 < c := by linarith
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hs : √κ * √κ = κ := Real.mul_self_sqrt hκ0.le
  obtain ⟨B', hB', hB'm, hB'c, hB'0, hdr⟩ := exists_start_zero hB hBm hBc κ
  set F : ℝ × ℝ → ℝ := fun y => mono β b y + ε * mono β 0 y with hF
  have hFd : ContDiffOn ℝ 3 F dom :=
    (contDiffOn_mono β b).add (contDiffOn_const.mul (contDiffOn_mono β 0))
  have hFm : Measurable F := (measurable_mono β b).add ((measurable_mono β 0).const_mul ε)
  set δ : ℕ → ℝ := fun n => x / (n + 2) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by simp only [hδ]; positivity
  have hsetup : ∀ n, Setup B' x (δ n) c := fun n =>
    ⟨hB'c, hB'm, hB'0, hδpos n, div_le_self hx.le (by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n); linarith), hxc⟩
  set R : ℕ → Set Ω := fun n => {ω | c ≤ (stopped B' (√κ) x (δ n) c ω).1 +
    (stopped B' (√κ) x (δ n) c ω).2} with hR
  set C := ((1 / 4) ^ b + ε) / ε * (2 * x / c) ^ β with hC
  have hC0 : 0 ≤ C := by positivity
  have hRle : ∀ n, P.real (R n) ≤ C := by
    intro n
    have h := hsetup n
    have hint := h.integrable_stopped (P := P) (√κ) hFm hFd.continuousOn
    have hle := h.integral_stopped_le hB' (√κ) hFd fun q hq =>
      hsup _ _ hs q (box_subset_dom h.δpos hq) (by linarith [hq.1, h.δpos])
        (by linarith [hq.2.1, h.δpos])
    have hnonneg : ∀ ω, 0 ≤ F (stopped B' (√κ) x (δ n) c ω) := fun ω => by
      have hd := box_subset_dom h.δpos (h.stopped_mem_box (√κ) ω)
      have hD := (add_pos hd.1 hd.2).le
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg hD _) (Real.rpow_nonneg (pp_pos hd).le _))
        (mul_nonneg hε.le (mul_nonneg (Real.rpow_nonneg hD _)
          (Real.rpow_nonneg (pp_pos hd).le _)))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ hnonneg) hint
      (c ^ β * ε)
    have hsub : R n ⊆ {ω | c ^ β * ε ≤ F (stopped B' (√κ) x (δ n) c ω)} := by
      intro ω hω
      have hbox := h.stopped_mem_box (√κ) ω
      have hd := box_subset_dom h.δpos hbox
      have hD : (stopped B' (√κ) x (δ n) c ω).1 + (stopped B' (√κ) x (δ n) c ω).2 = c :=
        le_antisymm hbox.2.2 hω
      simp only [mem_ofPred_eq, hF, mono, hD, Real.rpow_zero, mul_one]
      have h0 : 0 ≤ c ^ β * pp (stopped B' (√κ) x (δ n) c ω) ^ b :=
        mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (pp_pos hd).le _)
      linarith [mul_comm ε (c ^ β)]
    have hF0 : F (x, x) = (2 * x) ^ β * ((1 / 4) ^ b + ε) := by
      simp only [hF, mono_diag hx, Real.rpow_zero]; ring
    have hle2 : (c ^ β * ε) * P.real (R n) ≤ (2 * x) ^ β * ((1 / 4) ^ b + ε) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
        (mul_nonneg (Real.rpow_nonneg hc.le _) hε.le)).trans (hmarkov.trans (hle.trans_eq hF0))
    have hcβ : 0 < c ^ β := Real.rpow_pos_of_pos hc _
    rw [hC, Real.div_rpow (by positivity) hc.le, div_mul_div_comm,
      le_div_iff₀ (mul_pos hε hcβ)]
    linarith
  -- the event is in the lower limit of the `R n`
  set A : Set Ω := {ω | ∃ t : ℝ, 0 ≤ t ∧
    ENNReal.ofReal t < swallowTime (sDrive (√κ) B' ω) (x : ℂ) ∧
    ENNReal.ofReal t < swallowTime (sDrive (√κ) B' ω) ((-x : ℝ) : ℂ) ∧
    c ≤ (fwdMap (sDrive (√κ) B' ω) t (x : ℂ)).re -
      (fwdMap (sDrive (√κ) B' ω) t ((-x : ℝ) : ℂ)).re} with hA
  have hAsub : A ⊆ ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), R n := by
    rintro ω ⟨t, ht, h1, h2, hD⟩
    have hev := tamed_eventually (s := √κ) hB'c (hB'0 ω) hx (t := t) ⟨ht, h1, h2⟩
    have hδt : Tendsto δ atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδpos⟩
      exact (tendsto_const_div_atTop_nhds_zero_nat x).comp (tendsto_add_atTop_nat 2)
        |>.congr fun n => by simp [hδ]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hδt.eventually hev)
    refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ?_⟩
    have h := hsetup n
    have hδn := hN n hn
    set τ := stopTime B' (√κ) x (δ n) c ω with hτ
    set tn := t.toNNReal with htn
    have htnc : (tn : ℝ) = t := Real.coe_toNNReal _ ht
    obtain ⟨g1, g2, g3, g4⟩ := hδn t ⟨ht, le_rfl⟩
    have hstop : flow B' (√κ) (δ n / 2) x tn ω ∈ stopSet (δ n) c := by
      refine Or.inr (Or.inr ?_)
      simp only [flow, htnc]
      rw [g3, g4] at hD
      linarith
    have hτt : τ ≤ tn := by
      rcases le_or_gt tn (c ^ 2).toNNReal with h' | h'
      · exact hittingBtwn_le_of_mem zero_le h' hstop
      · exact (hittingBtwn_le ω).trans h'.le
    have hτt' : (τ : ℝ) ≤ t := htnc ▸ NNReal.coe_le_coe.2 hτt
    obtain ⟨k1, k2, -, -⟩ := hδn τ ⟨τ.coe_nonneg, hτt'⟩
    rcases h.stopped_mem_stopSet (√κ) ω with h3 | h3 | h3
    · exact absurd h3 (not_le.2 k1)
    · exact absurd h3 (not_le.2 k2)
    · exact h3
  have hAle : P.real A ≤ C := by
    have hmono : Monotone fun N : ℕ => ⋂ n : ℕ, ⋂ (_ : N ≤ n), R n := fun N M hNM =>
      subset_iInter₂ fun n hn => iInter₂_subset n (hNM.trans hn)
    have hbound : P (⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), R n) ≤ ENNReal.ofReal C := by
      refine le_of_tendsto' (tendsto_measure_iUnion_atTop hmono) fun N => ?_
      refine (measure_mono (iInter₂_subset N le_rfl)).trans ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hRle N)
    exact ENNReal.toReal_le_of_le_ofReal hC0 ((measure_mono hAsub).trans hbound)
  refine le_of_eq_of_le (measureReal_congr ?_) hAle
  filter_upwards [hdr] with ω hω
  refine propext ?_
  show (∃ t : ℝ, _) ↔ ∃ t : ℝ, _
  rw [hω]

/-- l:jac, lower bound: with probability `≥ C (2x/c)^q` the gap reaches `c` while the driver is
still at distance at least `ε₀ c` from both images (`fwdMap` is centred at the driver). -/
theorem two_gaps_lower {κ : ℝ} (hκ : 4 < κ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → (∀ t, Measurable (B t)) → (∀ ω, Continuous (B · ω)) →
      ∀ x c : ℝ, 0 < x → 2 * x < c →
        C * (2 * x / c) ^ (κ / 2 - 2) ≤
          P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < swallowTime (drive κ B ω) (x : ℂ) ∧
            ENNReal.ofReal t < swallowTime (drive κ B ω) ((-x : ℝ) : ℂ) ∧
            (fwdMap (drive κ B ω) t (x : ℂ)).re - (fwdMap (drive κ B ω) t ((-x : ℝ) : ℂ)).re = c ∧
            ε₀ * c ≤ (fwdMap (drive κ B ω) t (x : ℂ)).re ∧
            ε₀ * c ≤ -(fwdMap (drive κ B ω) t ((-x : ℝ) : ℂ)).re} := by
  set q := κ / 2 - 2 with hq
  set a := 1 - 4 / κ with ha
  set l := 5 * κ / 2 - 4 with hl
  set m := (κ / 2 - 1) / l with hm
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hq0 : 0 < q := by rw [hq]; linarith
  have ha0 : 0 < a := by
    have : 4 / κ < 1 := (div_lt_one hκ0).2 hκ
    linarith
  have hl0 : 0 < l := by rw [hl]; linarith
  have hm0 : 0 < m := div_pos (by linarith) hl0
  have hm4 : m < 1 / 4 := by
    rw [hm, div_lt_iff₀ hl0, hl]; linarith
  have hqa : 0 < q - a := by
    have : q - a = (κ - 2) * (κ - 4) / (2 * κ) := by
      rw [hq, ha]; field_simp; ring
    rw [this]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  refine ⟨m / 2, 2 * m, half_pos hm0, by positivity, ?_⟩
  intro Ω _ P B hB hBm hBc x c hx hxc
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hc : 0 < c := by linarith
  have hs : √κ * √κ = κ := Real.mul_self_sqrt hκ0.le
  obtain ⟨B', hB', hB'm, hB'c, hB'0, hdr⟩ := exists_start_zero hB hBm hBc κ
  set F1 : ℝ × ℝ → ℝ := mono q a with hF1
  set F2 : ℝ × ℝ → ℝ := fun y => mono (q + l) (a + 1) y + (-m) * mono (q + l) a y with hF2
  have hF1d : ContDiffOn ℝ 3 F1 dom := contDiffOn_mono q a
  have hF2d : ContDiffOn ℝ 3 F2 dom :=
    (contDiffOn_mono _ _).add (contDiffOn_const.mul (contDiffOn_mono _ _))
  have hF1m : Measurable F1 := measurable_mono q a
  have hF2m : Measurable F2 := (measurable_mono _ _).add ((measurable_mono _ _).const_mul _)
  set δ : ℕ → ℝ := fun n => x / (n + 2) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by simp only [hδ]; positivity
  have hsetup : ∀ n, Setup B' x (δ n) c := fun n =>
    ⟨hB'c, hB'm, hB'0, hδpos n, div_le_self hx.le (by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n); linarith), hxc⟩
  set G : Set Ω := {ω | ∃ t : ℝ, 0 ≤ t ∧
    ENNReal.ofReal t < swallowTime (sDrive (√κ) B' ω) (x : ℂ) ∧
    ENNReal.ofReal t < swallowTime (sDrive (√κ) B' ω) ((-x : ℝ) : ℂ) ∧
    (fwdMap (sDrive (√κ) B' ω) t (x : ℂ)).re -
      (fwdMap (sDrive (√κ) B' ω) t ((-x : ℝ) : ℂ)).re = c ∧
    m / 2 * c ≤ (fwdMap (sDrive (√κ) B' ω) t (x : ℂ)).re ∧
    m / 2 * c ≤ -(fwdMap (sDrive (√κ) B' ω) t ((-x : ℝ) : ℂ)).re} with hG
  set h0 : ℝ := (1 / 4) ^ a with hh0
  have hh00 : 0 < h0 := Real.rpow_pos_of_pos (by norm_num) _
  have hbound : ∀ n, m / 2 * ((2 * x) ^ q * h0) ≤
      c ^ q * h0 / 4 * P.real G + 2 * c ^ (q - a) * δ n ^ a := by
    intro n
    have h := hsetup n
    set V := stopped B' (√κ) x (δ n) c with hV
    have hdom : ∀ ω, V ω ∈ dom := fun ω => box_subset_dom h.δpos (h.stopped_mem_box (√κ) ω)
    have hc0 : ∀ ω, δ n / 2 ≤ (V ω).1 ∧ δ n / 2 ≤ (V ω).2 := fun ω => by
      have := h.stopped_mem_box (√κ) ω
      exact ⟨by linarith [this.1, h.δpos], by linarith [this.2.1, h.δpos]⟩
    have hI1 := h.integrable_stopped (P := P) (√κ) hF1m hF1d.continuousOn
    have hI2 := h.integrable_stopped (P := P) (√κ) hF2m hF2d.continuousOn
    have hE1 : ∫ ω, F1 (V ω) ∂P = (2 * x) ^ q * h0 := by
      rw [h.integral_stopped_eq hB' (√κ) hF1d fun y hy =>
        dynkinGen_local hκ hs (box_subset_dom h.δpos hy) (by linarith [hy.1, h.δpos])
          (by linarith [hy.2.1, h.δpos]), hF1, mono_diag hx]
    have hE2 : 0 ≤ ∫ ω, F2 (V ω) ∂P := by
      rw [h.integral_stopped_eq hB' (√κ) hF2d fun y hy =>
        dynkinGen_moment hκ hs (box_subset_dom h.δpos hy) (by linarith [hy.1, h.δpos])
          (by linarith [hy.2.1, h.δpos])]
      simp only [hF2, mono_diag hx]
      rw [Real.rpow_add_one (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      have : 0 ≤ (2 * x) ^ (q + l) * h0 * (1 / 4 - m) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hh00.le) (by linarith)
      rw [← hh0]
      linarith [show (2 * x) ^ (q + l) * (h0 * (1 / 4)) + -m * ((2 * x) ^ (q + l) * h0)
        = (2 * x) ^ (q + l) * h0 * (1 / 4 - m) by ring]
    set S := toMeasurable P G with hS
    have hcl : 0 < c ^ l := Real.rpow_pos_of_pos hc _
    have hpt : ∀ ω, (c ^ l)⁻¹ * F2 (V ω) + m / 2 * F1 (V ω) ≤
        S.indicator (fun _ => c ^ q * h0 / 4) ω + 2 * c ^ (q - a) * δ n ^ a := by
      intro ω
      have hd := hdom ω
      have hbox := h.stopped_mem_box (√κ) ω
      have hp := pp_pos hd
      have hp4 := pp_le (V ω)
      have hD0 : 0 < (V ω).1 + (V ω).2 := add_pos hd.1 hd.2
      have hind : 0 ≤ S.indicator (fun _ => c ^ q * h0 / 4) ω :=
        indicator_nonneg (fun _ _ => by
          have := Real.rpow_nonneg hc.le q
          positivity) _
      have herr : 0 ≤ 2 * c ^ (q - a) * δ n ^ a := by
        have := Real.rpow_nonneg hc.le (q - a)
        have := Real.rpow_nonneg h.δpos.le a
        positivity
      have hF1p : 0 ≤ F1 (V ω) :=
        mul_nonneg (Real.rpow_nonneg hD0.le _) (Real.rpow_nonneg hp.le _)
      have hF2e : F2 (V ω) = ((V ω).1 + (V ω).2) ^ l * F1 (V ω) * (pp (V ω) - m) := by
        simp only [hF2, hF1, mono]
        rw [Real.rpow_add hD0, Real.rpow_add_one hp.ne']
        ring
      rcases le_or_gt c ((V ω).1 + (V ω).2) with hD | hD
      · have hDc : (V ω).1 + (V ω).2 = c := le_antisymm hbox.2.2 hD
        have hF1v : F1 (V ω) = c ^ q * pp (V ω) ^ a := by simp only [hF1, mono, hDc]
        have e : (c ^ l)⁻¹ * F2 (V ω) + m / 2 * F1 (V ω) =
            c ^ q * pp (V ω) ^ a * (pp (V ω) - m / 2) := by
          rw [hF2e, hDc, hF1v]; field_simp; ring
        rw [e]
        refine le_trans ?_ (le_add_of_nonneg_right herr)
        have hpa : 0 ≤ c ^ q * pp (V ω) ^ a :=
          mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hp.le _)
        rcases lt_or_ge (pp (V ω)) (m / 2) with hsm | hbig
        · exact (mul_nonpos_of_nonneg_of_nonpos hpa (by linarith)).trans hind
        · have hωG : ω ∈ G := by
            obtain ⟨t, ⟨ht, k1, k2⟩, e1, e2⟩ := gaps_of_stopped (s := √κ) h ω
            have hratio : ∀ y z : ℝ, 0 < y → 0 < z → y + z = c → m / 2 ≤ y * z / (y + z) ^ 2 →
                m / 2 * c ≤ y := by
              intro y z hy hz hyz hr
              rw [hyz, le_div_iff₀ (by positivity)] at hr
              have : y * z ≤ y * c := mul_le_mul_of_nonneg_left (by linarith) hy.le
              have h2 : m / 2 * c * c ≤ y * c := by nlinarith
              exact le_of_mul_le_mul_right h2 hc
            refine ⟨t, ht, k1, k2, ?_, ?_, ?_⟩
            · rw [e1, e2, sub_neg_eq_add]; exact hDc
            · rw [e1]; exact hratio _ _ hd.1 hd.2 hDc hbig
            · rw [e2, neg_neg]
              refine hratio _ _ hd.2 hd.1 ((add_comm _ _).trans hDc) ?_
              rw [mul_comm, add_comm]; exact hbig
          rw [indicator_of_mem (subset_toMeasurable P G hωG)]
          have hpa4 : pp (V ω) ^ a ≤ h0 := Real.rpow_le_rpow hp.le hp4 ha0.le
          calc c ^ q * pp (V ω) ^ a * (pp (V ω) - m / 2) ≤ c ^ q * h0 * (1 / 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpa4 (Real.rpow_nonneg hc.le _))
                  (by linarith) (by linarith) (mul_nonneg (Real.rpow_nonneg hc.le _) hh00.le)
            _ = c ^ q * h0 / 4 := by ring
      · have hstop := h.stopped_mem_stopSet (√κ) ω
        have hsmall : ∀ y z : ℝ, y = δ n → 0 < z → y + z = (V ω).1 + (V ω).2 →
            pp (V ω) ≤ δ n / ((V ω).1 + (V ω).2) → F1 (V ω) ≤ c ^ (q - a) * δ n ^ a := by
          intro _ _ _ _ _ hpd
          have h1 : pp (V ω) ^ a ≤ (δ n / ((V ω).1 + (V ω).2)) ^ a :=
            Real.rpow_le_rpow hp.le hpd ha0.le
          calc F1 (V ω) ≤ ((V ω).1 + (V ω).2) ^ q * (δ n / ((V ω).1 + (V ω).2)) ^ a :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hD0.le _)
            _ = ((V ω).1 + (V ω).2) ^ (q - a) * δ n ^ a := by
                rw [Real.div_rpow h.δpos.le hD0.le, Real.rpow_sub hD0 q a, mul_div_assoc', div_mul_eq_mul_div]
            _ ≤ c ^ (q - a) * δ n ^ a :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hD0.le hD.le hqa.le)
                  (Real.rpow_nonneg h.δpos.le _)
        have hppd : (V ω).1 = δ n ∨ (V ω).2 = δ n := by
          rcases hstop with h3 | h3 | h3
          · exact Or.inl (le_antisymm h3 hbox.1)
          · exact Or.inr (le_antisymm h3 hbox.2.1)
          · exact absurd h3 (not_le.2 hD)
        have hF1s : F1 (V ω) ≤ c ^ (q - a) * δ n ^ a := by
          rcases hppd with h3 | h3
          · refine hsmall _ _ h3 hd.2 rfl ?_
            unfold pp
            rw [h3, sq, div_le_div_iff₀ (by have := h.δpos; have := hd.2; positivity)
              (by have := h.δpos; have := hd.2; positivity)]
            have hz := hd.2
            have hδn := h.δpos
            nlinarith only [mul_nonneg (mul_nonneg hδn.le hδn.le) (add_pos hδn hz).le]
          · refine hsmall _ (V ω).1 h3 hd.1 (add_comm _ _) ?_
            unfold pp
            rw [h3, sq, div_le_div_iff₀ (by have := h.δpos; have := hd.1; positivity)
              (by have := h.δpos; have := hd.1; positivity)]
            have hz := hd.1
            have hδn := h.δpos
            nlinarith only [mul_nonneg (mul_nonneg hδn.le hδn.le) (add_pos hz hδn).le]
        have hDl : ((V ω).1 + (V ω).2) ^ l ≤ c ^ l := Real.rpow_le_rpow hD0.le hD.le hl0.le
        have hF2le : (c ^ l)⁻¹ * F2 (V ω) ≤ F1 (V ω) := by
          rw [inv_mul_le_iff₀ hcl, hF2e]
          have h1 : ((V ω).1 + (V ω).2) ^ l * F1 (V ω) * (pp (V ω) - m) ≤
              ((V ω).1 + (V ω).2) ^ l * F1 (V ω) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg (Real.rpow_nonneg hD0.le _) hF1p)
          rw [mul_one] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hDl hF1p)
        have hmF : m / 2 * F1 (V ω) ≤ F1 (V ω) := mul_le_of_le_one_left hF1p (by linarith)
        linarith
    have hSm : MeasurableSet S := measurableSet_toMeasurable P G
    have hIl : Integrable (fun ω => (c ^ l)⁻¹ * F2 (V ω) + m / 2 * F1 (V ω)) P :=
      (hI2.const_mul _).add (hI1.const_mul _)
    have hIr : Integrable (fun ω => S.indicator (fun _ => c ^ q * h0 / 4) ω +
        2 * c ^ (q - a) * δ n ^ a) P :=
      ((integrable_const _).indicator hSm).add (integrable_const _)
    have hmono := integral_mono hIl hIr hpt
    rw [integral_add (hI2.const_mul _) (hI1.const_mul _), integral_const_mul,
      integral_const_mul, integral_add ((integrable_const _).indicator hSm) (integrable_const _),
      integral_indicator_const _ hSm, integral_const, hE1] at hmono
    have hSG : P.real S = P.real G := by
      rw [measureReal_def, measureReal_def, hS, measure_toMeasurable]
    rw [hSG, probReal_univ, smul_eq_mul, one_smul] at hmono
    have h2 : 0 ≤ (c ^ l)⁻¹ * ∫ ω, F2 (V ω) ∂P := mul_nonneg (inv_nonneg.2 hcl.le) hE2
    linarith [mul_comm (P.real G) (c ^ q * h0 / 4)]
  have hlim : Tendsto (fun n => c ^ q * h0 / 4 * P.real G + 2 * c ^ (q - a) * δ n ^ a) atTop
      (𝓝 (c ^ q * h0 / 4 * P.real G + 2 * c ^ (q - a) * 0)) := by
    have hδt : Tendsto δ atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat x).comp (tendsto_add_atTop_nat 2)
        |>.congr fun n => by simp [hδ]
    have hpow := hδt.rpow_const (p := a) (Or.inr ha0.le)
    rw [Real.zero_rpow ha0.ne'] at hpow
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  have hfin := ge_of_tendsto' hlim hbound
  rw [mul_zero, add_zero] at hfin
  have hGle : 2 * m * (2 * x / c) ^ q ≤ P.real G := by
    have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc _
    rw [Real.div_rpow (by positivity) hc.le, mul_div_assoc', div_le_iff₀ hcq]
    have h3 : (2 * m * (2 * x) ^ q) * h0 ≤ (P.real G * c ^ q) * h0 := by nlinarith
    exact le_of_mul_le_mul_right h3 hh00
  refine hGle.trans_eq (measureReal_congr ?_)
  filter_upwards [hdr] with ω hω
  refine propext ?_
  show (∃ t : ℝ, _) ↔ ∃ t : ℝ, _
  rw [hω]

end MoT.Pf.S22_G2
