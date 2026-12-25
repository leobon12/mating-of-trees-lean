import MoT.Num.N11_7Path
import MoT.Num.N11_7Gap
import MoT.Num.N11_7Ville
import MoT.Num.N11_7Ode
import InteractingSLE.Spec.Supplement.LP4HalfBallFuture
import InteractingSLE.Spec.Ito.Measurability
import MoT.Num.N11_7Small
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N4_6TipClass
import InteractingSLE.Spec.Supplement.CounterflowRange

/-!
# The behaviour of the two force points after time one, uniformly in the weight

With high probability, uniformly for `ρ` just above the critical weight, both gaps at time one are not small and both
ratios of the image derivative to the gap stay bounded after time one.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint InteractingSLE InteractingSLE.Ito
open InteractingSLE.Bessel (IsBesselPath besselProc)
open scoped NNReal ENNReal

noncomputable section

namespace MoT.Num.N11_7

/-- What is needed of one force point `F` of the driver `W` after time one. -/
structure Gap (σ x R c : ℝ) (W F : ℝ → ℝ) : Prop where
  cont : Continuous F
  pos : ∀ t, 1 ≤ t → 0 < σ * (W t - F t)
  deriv : ∀ t, 1 ≤ t → HasDerivWithinAt F (2 / (F t - W t)) (Ici 1) t
  start : x ≤ σ * (W 1 - F 1)
  bound : ∀ t, 0 ≤ t → quot (fun s => σ * (W (1 + max s 0) - F (1 + max s 0))) t ≤ R
  total : ∀ T, 0 ≤ T → ∫ s in (0 : ℝ)..T,
    quot (fun s => σ * (W (1 + max s 0) - F (1 + max s 0))) s
      / (σ * (W (1 + max s 0) - F (1 + max s 0))) ^ 2 ≤ R / c

/-- What a stage has to satisfy for the chord to be a simple Loewner curve in `ℍ` which leaves every compact set. -/
structure ChordFacts (a : Stage) : Prop where
  W0 : a.W 0 = 0
  trace : IsLoewnerTrace (fun t : ℝ => a.W t.toNNReal) (fun t : ℝ => a.η t.toNNReal)
  inj : InjOn (fun t : ℝ => a.η t.toNNReal) (Ici 0)
  inH : ∀ t : ℝ, 0 < t → a.η t.toNNReal ∈ H
  inf : Tendsto (fun t : ℝ => ‖a.η t.toNNReal‖) atTop atTop

theorem chordFacts_of {k ρ : ℝ} {a : Stage} {B : ℝ≥0 → ℝ} (hlife : a.life = ⊤) (hg : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (h0 : a.W 0 = 0)
    (hp : IsIntegratedSLEPath k (Word.adjacent ρ 0).xL (Word.adjacent ρ 0).xR (Word.adjacent ρ 0).ρL
      (Word.adjacent ρ 0).ρR a.W (fun i => a.toDrive.left (.adjacent ρ 0) i)
      (fun j => a.toDrive.right (.adjacent ρ 0) j) B a.life)
    (hpos : ∀ t : ℝ≥0, 0 < t → 0 < a.W t - a.V .left 0 t ∧ 0 < a.V .right 0 t - a.W t) : ChordFacts a := by
  have hη : IsGeneratingTrace a.W ⊤ a.η := hlife ▸ hg.1
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => hlife ▸ ENNReal.coe_lt_top
  refine ⟨h0, ⟨by simpa using hη.1, ?_, fun t ht => ?_⟩, ?_, fun t ht => ?_, ?_⟩
  · exact ((continuousOn_univ.1 (by simpa using hη.2.1) : Continuous a.η).comp continuous_real_toNNReal).continuousOn
  · have h := Theorem14.CounterflowRange.isLoewnerTraceLT_of_isGeneratingTrace
      (hη.mono_horizon le_top : IsGeneratingTrace a.W ((t.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) a.η)
    refine h.2.2 t ht ?_
    rw [NNReal.coe_add, Real.coe_toNNReal t ht, NNReal.coe_one]
    exact lt_add_one t
  · intro x hx y hy h
    have h1 := hs.1 (hlt x.toNNReal) (hlt y.toNNReal) h
    have h2 := congrArg NNReal.toReal h1
    rwa [Real.coe_toNNReal x hx, Real.coe_toNNReal y hy] at h2
  · set u := t.toNNReal with hu
    have hu0 : 0 < u := Real.toNNReal_pos.2 ht
    have him : 0 ≤ (a.η u).im := hg.2.1 u (hlt u).le
    refine lt_of_le_of_ne him fun hz => ?_
    obtain ⟨side, hrec⟩ := hs.2.1 u hu0 (hlt u) hz.symm
    cases side
    · set i : Fin (Word.adjacent ρ 0).left.length := ⟨0, by simp [Word.adjacent]⟩
      have hx : (a.η u).re ≤ (Word.adjacent ρ 0).xL i := by
        have : (a.η u).re < 0 := by simpa [Side.ray, Side.sign] using hrec.2.1
        exact this.le
      have h1 : a.V .left 0 u = a.W u := (IGBlueprint.Lib.N4_6TipClass.left_collision_iff hg hp (hlt u) hrec i).2 hx
      linarith [(hpos u hu0).1]
    · set j : Fin (Word.adjacent ρ 0).right.length := ⟨0, by simp [Word.adjacent]⟩
      have hx : (Word.adjacent ρ 0).xR j ≤ (a.η u).re := by
        have : 0 < (a.η u).re := by simpa [Side.ray, Side.sign] using hrec.2.1
        exact this.le
      have h1 : a.V .right 0 u = a.W u := (IGBlueprint.Lib.N4_6TipClass.right_collision_iff hg hp (hlt u) hrec j).2 hx
      linarith [(hpos u hu0).2]
  · refine tendsto_atTop.2 fun R => ?_
    have h1 : Tendsto (fun t : ℝ≥0 => pt (a.η t)) atTop (𝓝 pole) := hg.2.2.2 (hlife)
    have h2 : (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 R)ᶜ ∈ 𝓝 pole :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩).mem_nhds
        OnePoint.infty_notMem_image_coe
    filter_upwards [(h1.comp tendsto_real_toNNReal_atTop).eventually_mem h2] with t ht
    refine le_of_lt (lt_of_not_ge fun hle => ht ?_)
    exact ⟨a.η t.toNNReal, mem_closedBall_zero_iff.2 hle, rfl⟩

/-- While the noise is small, so are the driver and both force points. -/
theorem small_of {γ ρ m τ : ℝ} (hγ : 0 < γ) (hρ : -2 ≤ ρ) (hρ0 : ρ ≤ 0) {b W v p Z Z' : ℝ≥0 → ℝ}
    (h : Paths γ ρ b W v p) (hZ : IsBesselPath (1 / 2) 0 b Z) (hZ' : IsBesselPath (2 / γ ^ 2) 0 (-b) Z')
    (hg : ∀ t, γ * Z t ≤ W t - v t ∧ γ * Z' t ≤ p t - W t) (hτ : 0 < τ) (hτm : √τ ≤ m)
    (hm : ∀ t : ℝ≥0, (t : ℝ) ≤ τ → |b t| ≤ m) (t : ℝ≥0) (ht : (t : ℝ) ≤ τ) :
    |W t| ≤ (22 / γ + 6 * γ) * m ∧ |v t| ≤ (22 / γ + 6 * γ) * m ∧ |p t| ≤ (22 / γ + 6 * γ) * m := by
  set τ' : ℝ≥0 := τ.toNNReal with hτ'
  have hτ'0 : 0 < τ' := Real.toNNReal_pos.2 hτ
  have hτ'e : (τ' : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  have htτ : t ≤ τ' := NNReal.coe_le_coe.1 (hτ'e.symm ▸ ht)
  have hbm : ∀ s ≤ τ', |b s| ≤ m := fun s hs => hm s (hτ'e ▸ NNReal.coe_le_coe.2 hs)
  have hm0 : 0 ≤ m := (Real.sqrt_nonneg _).trans hτm
  have hc2 : (0 : ℝ) < 2 / γ ^ 2 := by positivity
  have hzt := bessel_le (c := 1 / 2) one_half_pos hZ hτ'0 hbm htτ
  have hzt' := bessel_le hc2 hZ' hτ'0 (fun s hs => by rw [Pi.neg_apply, abs_neg]; exact hbm s hs) htτ
  rw [hτ'e] at hzt hzt'
  have hz1 : Z t ≤ 9 / 2 * m := by linarith
  have hz2 : Z' t ≤ (4 + 2 / γ ^ 2) * m := by
    have := mul_le_mul_of_nonneg_left hτm (show (0 : ℝ) ≤ 1 + 2 / γ ^ 2 by positivity)
    linarith
  have hbt := abs_le.1 (hbm t htτ)
  -- the two force points against the two Bessel paths
  have key : ∀ (c : ℝ), 0 < c → ∀ (X Y : ℝ≥0 → ℝ), (∀ s, 0 ≤ X s) →
      volume {s : ℝ | 0 ≤ s ∧ X s.toNNReal = 0} = 0 →
      IntervalIntegrable (fun s : ℝ => (X s.toNNReal)⁻¹) volume 0 t →
      IntervalIntegrable (fun s : ℝ => (Y s.toNNReal)⁻¹) volume 0 t →
      (∀ s, γ * X s ≤ Y s) →
      0 ≤ ∫ r in (0 : ℝ)..t, 2 / Y r.toNNReal ∧
      ∫ r in (0 : ℝ)..t, 2 / Y r.toNNReal ≤ 2 / (γ * c) * ∫ r in (0 : ℝ)..t, c / X r.toNNReal := by
    intro c hc X Y hX hX0 hXi hYi hXY
    have hY0 : ∀ s, 0 ≤ Y s := fun s => (mul_nonneg hγ.le (hX s)).trans (hXY s)
    refine ⟨intervalIntegral.integral_nonneg t.coe_nonneg fun r _ => div_nonneg zero_le_two (hY0 _), ?_⟩
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict t.coe_nonneg ?_ ?_ ?_
    · simpa only [div_eq_mul_inv] using hYi.const_mul 2
    · have := (hXi.const_mul c).const_mul (2 / (γ * c))
      simpa only [div_eq_mul_inv] using this
    · have h1 : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) t), X r.toNNReal ≠ 0 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        refine (measure_eq_zero_iff_ae_notMem.1 hX0).mono fun r hr hr' h0 => hr ⟨hr'.1, h0⟩
      filter_upwards [h1] with r hr
      have hx : 0 < X r.toNNReal := lt_of_le_of_ne (hX _) hr.symm
      have e1 : 2 / (γ * c) * (c / X r.toNNReal) = 2 / (γ * X r.toNNReal) := by
        field_simp
      rw [e1]
      exact div_le_div_of_nonneg_left zero_le_two (mul_pos hγ hx) (hXY _)
  have hv : |v t| ≤ 22 / γ * m := by
    have h1 := h.left.force t
    have e1 : ∫ r in (0 : ℝ)..t, 2 / (v r.toNNReal - W r.toNNReal)
        = -∫ r in (0 : ℝ)..t, 2 / (W r.toNNReal - v r.toNNReal) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [← neg_sub (W r.toNNReal), div_neg]
    have h2 := key (1 / 2) one_half_pos Z (fun s => W s - v s) hZ.2.1 hZ.2.2.1 (hZ.2.2.2.1 t) (h.left.int t)
      fun s => (hg s).1
    have h3 := hZ.2.2.2.2 t
    have e2 : v t = -∫ r in (0 : ℝ)..t, 2 / (W r.toNNReal - v r.toNNReal) := h1.trans e1
    rw [e2, abs_neg, abs_of_nonneg h2.1]
    refine h2.2.trans ?_
    have e3 : ∫ r in (0 : ℝ)..t, (1 / 2 : ℝ) / Z r.toNNReal = Z t - b t := by linarith
    have e4 : 2 / (γ * (1 / 2)) = 4 / γ := by field_simp; ring
    rw [e3, e4]
    calc 4 / γ * (Z t - b t) ≤ 4 / γ * (11 / 2 * m) :=
          mul_le_mul_of_nonneg_left (by linarith [hbt.1]) (by positivity)
      _ = 22 / γ * m := by ring
  have hp : |p t| ≤ (5 * γ + 2 / γ) * m := by
    have h1 := h.force t
    have hint : IntervalIntegrable (fun s : ℝ => (p s.toNNReal - W s.toNNReal)⁻¹) volume 0 t := by
      refine (h.int t).neg.congr fun r _ => ?_
      simp only [Pi.neg_apply]
      rw [← inv_neg, neg_sub]
    have h2 := key (2 / γ ^ 2) hc2 Z' (fun s => p s - W s) hZ'.2.1 hZ'.2.2.1 (hZ'.2.2.2.1 t) hint
      fun s => (hg s).2
    have h3 := hZ'.2.2.2.2 t
    rw [Pi.neg_apply] at h3
    rw [h1, abs_of_nonneg h2.1]
    refine h2.2.trans ?_
    have e3 : ∫ r in (0 : ℝ)..t, (2 / γ ^ 2) / Z' r.toNNReal = Z' t + b t := by linarith
    have e4 : 2 / (γ * (2 / γ ^ 2)) = γ := by field_simp
    rw [e3, e4]
    calc γ * (Z' t + b t) ≤ γ * ((4 + 2 / γ ^ 2) * m + m) :=
          mul_le_mul_of_nonneg_left (by linarith [hbt.2]) hγ.le
      _ = (5 * γ + 2 / γ) * m := by field_simp; ring
  have hW : |W t| ≤ γ * m + 22 / γ * m := by
    have h1 := h.left.drive t
    have h2 := h.left.force t
    have e1 : ∫ r in (0 : ℝ)..t, ρ / (W r.toNNReal - v r.toNNReal) = -(ρ / 2) * v t := by
      rw [h2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [← neg_sub (W r.toNNReal), div_neg]
      ring
    have e2 : W t = γ * b t + -(ρ / 2) * v t := by rw [← e1]; exact h1
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left (hbm t htτ) hγ.le
    · rw [abs_mul]
      have hr : |-(ρ / 2)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      exact (mul_le_mul hr hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h22 : 0 ≤ 22 / γ * m := mul_nonneg (by positivity) hm0
  have h2g : 2 / γ * m ≤ 22 / γ * m := mul_le_mul_of_nonneg_right (by gcongr; norm_num) hm0
  have hgm : 0 ≤ γ * m := mul_nonneg hγ.le hm0
  have e : (22 / γ + 6 * γ) * m = 22 / γ * m + 6 * (γ * m) := by ring
  have e' : (5 * γ + 2 / γ) * m = 5 * (γ * m) + 2 / γ * m := by ring
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The good event for a stage: both force points behave after time one and solve the flow equation after time zero,
and the three processes are small up to time `τ`. -/
structure Good (γ x R τ d : ℝ) (a : Stage) : Prop where
  cont : Continuous a.W
  gapL : Gap 1 x R (2 - γ ^ 2 / 2) (fun t => a.W t.toNNReal) (fun t => a.V .left 0 t.toNNReal)
  gapR : Gap (-1) x R (2 - γ ^ 2 / 2) (fun t => a.W t.toNNReal) (fun t => a.V .right 0 t.toNNReal)
  forceL : Force 1 (fun t => a.W t.toNNReal) (fun t => a.V .left 0 t.toNNReal)
  forceR : Force (-1) (fun t => a.W t.toNNReal) (fun t => a.V .right 0 t.toNNReal)
  small : ∀ t : ℝ, t ∈ Icc 0 τ → |a.W t.toNNReal| ≤ d ∧ |a.V .left 0 t.toNNReal| ≤ d ∧
    |a.V .right 0 t.toNNReal| ≤ d
  curve : ChordFacts a

/-- A force point after time one, from the integral equation. -/
theorem force_deriv {W F : ℝ≥0 → ℝ} (hW : Continuous W) (hF : Continuous F)
    (hne : ∀ t : ℝ≥0, 1 ≤ t → F t - W t ≠ 0)
    (hint : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => 2 / (F r.toNNReal - W r.toNNReal)) volume 0 t)
    (heq : ∀ t : ℝ≥0, F t = ∫ r in (0 : ℝ)..t, 2 / (F r.toNNReal - W r.toNNReal)) :
    ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt (fun s : ℝ => F s.toNNReal)
      (2 / (F t.toNNReal - W t.toNNReal)) (Ici 1) t := by
  intro t ht
  set g : ℝ → ℝ := fun r => 2 / (F (max r 1).toNNReal - W (max r 1).toNNReal) with hg
  have h1m : ∀ r : ℝ, (1 : ℝ≥0) ≤ (max r 1).toNNReal := fun r => by
    rw [Real.le_toNNReal_iff_coe_le (le_trans zero_le_one (le_max_right _ _))]
    exact_mod_cast le_max_right r 1
  have hm : Continuous fun r : ℝ => (max r 1).toNNReal :=
    continuous_real_toNNReal.comp (continuous_id.max continuous_const)
  have hgc : Continuous g := continuous_const.div ((hF.comp hm).sub (hW.comp hm)) fun r => hne _ (h1m r)
  have key : ∀ s : ℝ, 1 ≤ s → F s.toNNReal = F 1 + ∫ r in (1 : ℝ)..s, g r := by
    intro s hs
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    have e1 := heq s.toNNReal
    have e2 := heq 1
    have i1 := hint s.toNNReal
    have i2 := hint 1
    rw [Real.coe_toNNReal s hs0] at e1 i1
    rw [NNReal.coe_one] at e2 i2
    have h3 := intervalIntegral.integral_interval_sub_left i1 i2
    have h4 : ∫ r in (1 : ℝ)..s, 2 / (F r.toNNReal - W r.toNNReal) = ∫ r in (1 : ℝ)..s, g r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs] at hr
      simp only [hg, max_eq_left hr.1]
    linarith
  have h1 := ((hgc.integral_hasStrictDerivAt 1 t).hasDerivAt.const_add (F 1)).hasDerivWithinAt (s := Ici 1)
  have h2 := h1.congr_of_mem (f₁ := fun s : ℝ => F s.toNNReal) (fun s hs => key s hs) ht
  refine h2.congr_deriv ?_
  simp only [hg, max_eq_left ht]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A gap after time one, extended off the good set by a deterministic solution. -/
def gapProc (G : Set Ω) [DecidablePred (· ∈ G)] (a : ℝ) (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then Y (1 + t) ω else Real.sqrt (1 + 2 * a * t)

/-- The two maximal inequalities for a gap. -/
theorem gap_ville {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ≥0 → Ω → ℝ} (hβ : IsFilteredBrownianReal 𝓕 β P)
    {κ k c R : ℝ} {X μ : ℝ≥0 → Ω → ℝ} (h : Diff 𝓕 β κ k X μ) (hc : 0 < c)
    (hd : ∀ t ω, c ≤ μ t ω * X t ω + 2 - κ) (hR : 0 < R) :
    P.real {ω | ∃ t, R ≤ ratio X t ω} ≤ 1 / R ∧
      P.real {ω | ∃ t : ℝ≥0, R ≤ c * ∫ r in (0 : ℝ)..t, ratio X r.toNNReal ω / X r.toNNReal ω ^ 2} ≤ 1 / R := by
  have hXr : ∀ ω, Continuous fun r : ℝ => X r.toNNReal ω := fun ω => (h.Xc ω).comp continuous_real_toNNReal
  have hf : ∀ ω, Continuous fun r : ℝ => ratio X r.toNNReal ω / X r.toNNReal ω ^ 2 := fun ω =>
    ((h.cont_ratio ω).comp continuous_real_toNNReal).div ((hXr ω).pow 2) fun r => (pow_pos (h.pos _ _) 2).ne'
  constructor
  · refine h.ville hβ (Q := ratio X) (fun t => h.ratio_meas t) (fun ω => h.cont_ratio ω) (fun t ω => ?_) hR
    exact le_add_of_nonneg_right (h.comp_nonneg t ω)
  refine h.ville hβ (Q := fun t ω => c * ∫ r in (0 : ℝ)..t, ratio X r.toNNReal ω / X r.toNNReal ω ^ 2)
    (fun s => ?_) (fun ω => ?_) (fun t ω => ?_) hR
  · refine Measurable.const_mul ?_ c
    refine @IGBlueprint.Lib.ExtZhan.measurable_integral_of_cont Ω (𝓕 s) (fun ω r =>
      ratio X r.toNNReal ω / X r.toNNReal ω ^ 2) s s.coe_nonneg (fun ω => (hf ω).continuousOn) fun r hr => ?_
    have hrs : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
    exact ((h.ratio_meas _).mono (𝓕.mono hrs) le_rfl).div (((h.Xm _).mono (𝓕.mono hrs) le_rfl).pow_const 2)
  · exact continuous_const.mul ((intervalIntegral.continuous_primitive
      (fun a b => (hf ω).intervalIntegrable a b) 0).comp NNReal.continuous_coe)
  · refine le_trans ?_ (le_add_of_nonneg_left (h.ratio_nonneg t ω))
    rw [MoT.Num.N11_7.comp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on t.coe_nonneg (((hf ω).const_mul c).intervalIntegrable _ _)
      ((h.cont_integrand ω).intervalIntegrable _ _) fun r _ => ?_
    rw [mul_comm c, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd _ _) (h.ratio_nonneg _ _)) (sq_nonneg _)

/-- A gap on the good set gives a positive diffusion. -/
theorem mkDiff {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ≥0 → Ω → ℝ} {G : Set Ω} [DecidablePred (· ∈ G)]
    (hG : MeasurableSet[𝓕 0] G) {a κ k : ℝ} (ha : 0 < a) (hk : k ^ 2 = κ) (hβ0 : ∀ ω, β 0 ω = 0)
    (hβc : ∀ ω, Continuous (β · ω)) (hβG : ∀ ω ∉ G, ∀ t, β t ω = 0)
    {Y ν μ : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, Measurable[𝓕 t] (fun ω => if ω ∈ G then Y (1 + t) ω else 0))
    (hYc : ∀ ω ∈ G, Continuous (Y · ω)) (hYpos : ∀ ω ∈ G, ∀ t : ℝ≥0, 0 < Y (1 + t) ω)
    (hμ : ∀ t ω, μ t ω = if ω ∈ G then ν t ω else a / Real.sqrt (1 + 2 * a * t))
    (hμm : ∀ t, Measurable[𝓕 t] (μ t)) (hνc : ∀ ω ∈ G, Continuous (ν · ω))
    (heq : ∀ ω ∈ G, ∀ t : ℝ≥0, Y (1 + t) ω = Y 1 ω + (∫ r in (0 : ℝ)..t, ν r.toNNReal ω) + k * β t ω)
    (hd : ∀ ω ∈ G, ∀ t, 0 ≤ ν t ω * Y (1 + t) ω + 2 - κ) (hda : 0 ≤ a + 2 - κ) :
    Diff 𝓕 β κ k (gapProc G a Y) μ := by
  have hsq : ∀ t : ℝ, 0 ≤ t → 0 < 1 + 2 * a * t := fun t ht => by positivity
  have hsqc : Continuous fun t : ℝ≥0 => Real.sqrt (1 + 2 * a * t) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul NNReal.continuous_coe))
  have hdc : Continuous fun t : ℝ≥0 => a / Real.sqrt (1 + 2 * a * t) :=
    continuous_const.div hsqc fun t => (Real.sqrt_pos.2 (hsq _ t.coe_nonneg)).ne'
  refine ⟨hk, hβ0, hβc, fun t => ?_, fun ω => ?_, fun t ω => ?_, hμm, fun ω => ?_, fun ω t => ?_, fun t ω => ?_⟩
  · have e : gapProc G a Y t = fun ω => if ω ∈ G then (if ω ∈ G then Y (1 + t) ω else 0)
        else Real.sqrt (1 + 2 * a * t) := by
      funext ω; unfold gapProc; split <;> rfl
    rw [e]
    exact Measurable.ite (𝓕.mono zero_le _ hG) (hYm t) measurable_const
  · unfold gapProc
    by_cases hω : ω ∈ G
    · simp only [if_pos hω]
      exact (hYc ω hω).comp (continuous_const.add continuous_id)
    · simp only [if_neg hω]
      exact hsqc
  · unfold gapProc
    split
    · next hω => exact hYpos ω hω t
    · exact Real.sqrt_pos.2 (hsq _ t.coe_nonneg)
  · simp only [hμ]
    by_cases hω : ω ∈ G
    · simp only [if_pos hω]
      exact hνc ω hω
    · simp only [if_neg hω]
      exact hdc
  · by_cases hω : ω ∈ G
    · simp only [gapProc, hμ, if_pos hω, add_zero]
      exact heq ω hω t
    · simp only [gapProc, hμ, if_neg hω, hβG ω hω, mul_zero, add_zero, NNReal.coe_zero, Real.sqrt_one]
      have hd' : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r => Real.sqrt (1 + 2 * a * r))
          (a / Real.sqrt (1 + 2 * a * (r.toNNReal : ℝ))) r := by
        intro r hr
        rw [uIcc_of_le t.coe_nonneg] at hr
        have h1 := (((hasDerivAt_id r).const_mul (2 * a)).const_add 1).sqrt (hsq r hr.1).ne'
        refine h1.congr_deriv ?_
        rw [Real.coe_toNNReal r hr.1]
        simp only [id_eq, mul_one]
        rw [mul_div_mul_left _ _ two_ne_zero]
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
        ((hdc.comp continuous_real_toNNReal).intervalIntegrable _ _)
      rw [hi]
      simp
  · by_cases hω : ω ∈ G
    · simp only [gapProc, hμ, if_pos hω]
      exact hd ω hω t
    · simp only [gapProc, hμ, if_neg hω]
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 (hsq _ t.coe_nonneg)).ne']
      exact hda

/-- Turning the maximal inequalities into the properties of the path. -/
theorem gap_of {G : Set Ω} [DecidablePred (· ∈ G)] {ω : Ω} (hω : ω ∈ G) {a σ x R c : ℝ} (hc : 0 < c)
    {Y : ℝ≥0 → Ω → ℝ} {W F : ℝ≥0 → ℝ} (hW : Continuous W) (hF : Continuous F)
    (hY : ∀ t, Y t ω = σ * (W t - F t)) (hpos : ∀ t : ℝ≥0, 0 < t → 0 < σ * (W t - F t))
    (hne : ∀ t : ℝ≥0, 1 ≤ t → F t - W t ≠ 0)
    (hint : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => 2 / (F r.toNNReal - W r.toNNReal)) volume 0 t)
    (heq : ∀ t : ℝ≥0, F t = ∫ r in (0 : ℝ)..t, 2 / (F r.toNNReal - W r.toNNReal))
    (hstart : x ≤ σ * (W 1 - F 1))
    (hA : ∀ t, ratio (gapProc G a Y) t ω < R)
    (hI : ∀ t : ℝ≥0, c * ∫ r in (0 : ℝ)..t,
      ratio (gapProc G a Y) r.toNNReal ω / gapProc G a Y r.toNNReal ω ^ 2 < R) :
    Gap σ x R c (fun t => W t.toNNReal) (fun t => F t.toNNReal) := by
  have hX : ∀ s : ℝ, σ * (W (1 + max s 0).toNNReal - F (1 + max s 0).toNNReal)
      = gapProc G a Y s.toNNReal ω := by
    intro s
    have e : (1 + max s 0).toNNReal = 1 + s.toNNReal := by
      rw [Real.toNNReal_add zero_le_one (le_max_right _ _), Real.toNNReal_one]
      congr 1
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal']
    rw [e, gapProc, if_pos hω, hY]
  have hq : ∀ t : ℝ, 0 ≤ t → quot (fun s => σ * (W (1 + max s 0).toNNReal - F (1 + max s 0).toNNReal)) t
      = ratio (gapProc G a Y) t.toNNReal ω := by
    intro t ht
    simp only [quot, ratio, ell, hX, Real.toNNReal_zero, Real.coe_toNNReal t ht]
  refine ⟨hF.comp continuous_real_toNNReal, fun t ht => ?_, force_deriv hW hF hne hint heq, ?_, fun t ht => ?_,
    fun T hT => ?_⟩
  · exact hpos _ (lt_of_lt_of_le one_pos (by
      rw [Real.le_toNNReal_iff_coe_le (zero_le_one.trans ht)]; exact_mod_cast ht))
  · simpa only [Real.toNNReal_one] using hstart
  · rw [hq t ht]
    exact (hA _).le
  · have e : ∫ s in (0 : ℝ)..T,
        quot (fun s => σ * (W (1 + max s 0).toNNReal - F (1 + max s 0).toNNReal)) s
          / (σ * (W (1 + max s 0).toNNReal - F (1 + max s 0).toNNReal)) ^ 2
        = ∫ r in (0 : ℝ)..T, ratio (gapProc G a Y) r.toNNReal ω / gapProc G a Y r.toNNReal ω ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hT] at hs
      rw [hq s hs.1, hX s]
    rw [e, le_div_iff₀ hc, mul_comm]
    have := hI T.toNNReal
    rw [Real.coe_toNNReal T hT] at this
    exact this.le

/-- The good event has high probability, uniformly in the weight. -/
theorem good_stage {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ d : ℝ, 0 < d → ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ ρ ∈ Icc (γ ^ 2 / 2 - 2) 0,
      ∃ (e : Experiment) (X : e.space → Stage), Runs (γ ^ 2) (.adjacent ρ 0) e.law X ∧
        HasLawOn e.law X (stageLaw (γ ^ 2) (.adjacent ρ 0)) ∧
        e.law.real {ω | ¬ Good γ x R τ d (X ω)} ≤ ε := by
  have hγ0 := hγ.1
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ0 2
  have hγ4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hc' : (0 : ℝ) < 2 / γ ^ 2 := div_pos two_pos hγ2
  obtain ⟨x0, hx0, hs0⟩ := bessel_small (c := 1 / 2) one_half_pos (ε := ε / 8) (by positivity)
  obtain ⟨x1, hx1, hs1⟩ := bessel_small hc' (ε := ε / 8) (by positivity)
  set x : ℝ := γ * min x0 x1 with hx
  set R : ℝ := max 1 (8 / ε) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hRε : 1 / R ≤ ε / 8 := by
    rw [div_le_iff₀ hR0]
    have h1 := (div_le_iff₀ hε).1 (le_max_right 1 (8 / ε))
    rw [← hR] at h1
    linarith
  refine ⟨x, mul_pos hγ0 (lt_min hx0 hx1), R, hR1, fun d hd => ?_⟩
  set K : ℝ := 22 / γ + 6 * γ with hK
  have hK0 : 0 < K := by positivity
  set m : ℝ := d / K / 2 with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨τ0, hτ0, hbm⟩ := bm_small hm0 (ε := ε / 4) (by positivity)
  set τ : ℝ := min (min τ0 (1 / 2)) (m ^ 2) with hτdef
  have hτ : 0 < τ := lt_min (lt_min hτ0 one_half_pos) (pow_pos hm0 2)
  have hτ1 : τ < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) one_half_lt_one
  have hsτ : √τ ≤ m := by
    have h := Real.sqrt_le_sqrt (show τ ≤ m ^ 2 from min_le_right _ _)
    rwa [Real.sqrt_sq hm0.le] at h
  refine ⟨τ, hτ, hτ1, fun ρ hρ => ?_⟩
  have hρ2 : -2 < ρ := by
    have := pow_pos hγ0 2
    linarith [hρ.1]
  have hk : ordinary (γ ^ 2) := ⟨hγ2, hγ4.le⟩
  obtain ⟨hst, hae⟩ := stage_facts hk hρ2 (by norm_num : (-2 : ℝ) < 0)
  obtain ⟨e, Xs, hruns, hlaw⟩ := hst
  refine ⟨e, Xs, hruns, hlaw, ?_⟩
  have hlife : ∀ᵐ ω ∂e.law, (Xs ω).life = ⊤ := by
    have h1 := hae
    rw [← hlaw.2] at h1
    exact (ae_of_ae_map hlaw.1 h1).mono fun ω h => h.1
  have hsimp : ∀ᵐ ω ∂e.law, (Xs ω).generated ∧ IGBlueprint.Lib.N2_8.SimpleStage (Xs ω) ∧ (Xs ω).W 0 = 0 := by
    have h1 := IGBlueprint.Lib.N7_2Fin.ae_facts hk
      (IGBlueprint.Lib.N5_2.ready_of_legal (IGBlueprint.Lib.N7_1.legal_adj hρ2 (by norm_num : (-2 : ℝ) < 0)))
    rw [← hlaw.2] at h1
    exact (ae_of_ae_map hlaw.1 h1).mono fun ω h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨-, ⟨F, B, hP, hev⟩, hfr⟩ := hruns
  have : IsProbabilityMeasure e.law := hP
  obtain ⟨hBm, hWa, hLa, hRa, hpath⟩ := hev
  set P := e.law
  set w : Word := .adjacent ρ 0 with hw
  set il : Fin w.left.length := ⟨0, by simp [hw, Word.adjacent]⟩ with hil
  set ir : Fin w.right.length := ⟨0, by simp [hw, Word.adjacent]⟩ with hir
  set W : ℝ≥0 → e.space → ℝ := fun t ω => (Xs ω).W t with hWd
  set V : ℝ≥0 → e.space → ℝ := fun t ω => (Xs ω).V .left 0 t with hVd
  set U : ℝ≥0 → e.space → ℝ := fun t ω => (Xs ω).V .right 0 t with hUd
  have hBr := hBm.1
  have hAl : ∀ (B0 : ℝ≥0 → e.space → ℝ), IsBrownianReal B0 P → ∀ᵐ ω ∂P, Alive (fun t => -B0 t ω) := by
    intro B0 hB0
    filter_upwards [QuantumZipper.F1.ae_shift_alive_all 4 (by norm_num) le_rfl P B0 hB0] with ω h s y hy T hT
    obtain ⟨u, hu⟩ := h s s.coe_nonneg y hy.ne' T hT
    have e2 : (fun r : ℝ => -2 * ((fun t => -B0 t ω) (s + r.toNNReal) - (fun t => -B0 t ω) s)) =
        fun r : ℝ => QuantumZipper.drive 4 B0 ω ((s : ℝ) + max r 0) - QuantumZipper.drive 4 B0 ω s := by
      funext r
      have e1 : ((s : ℝ) + max r 0).toNNReal = s + r.toNNReal := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg (le_max_right _ _)), NNReal.coe_add, Real.coe_toNNReal']
      have e4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      simp only [QuantumZipper.drive, e1, e4, Real.toNNReal_coe]
      ring
    exact ⟨u, e2 ▸ hu⟩
  have hBc : ∀ᵐ ω ∂P, Continuous (B · ω) := hBr.cont
  have hA1 := hAl B hBr
  have hA2 := hAl (-B) hBr.neg
  have hgood : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ Alive (fun t => B t ω) ∧ Alive (fun t => -B t ω) ∧
      IsIntegratedSLEPath (γ ^ 2) w.xL w.xR w.ρL w.ρR (fun t => W t ω) (fun i t => (Xs ω).toDrive.left w i t)
        (fun i t => (Xs ω).toDrive.right w i t) (fun t => B t ω) ⊤ ∧ (Xs ω).toDrive.frozen w := by
    filter_upwards [hBc, hA1, hA2, hpath, hfr, hlife] with ω h1 h2 h3 h4 h5 h6
    refine ⟨h1, ?_, h2, ?_, h5.1⟩
    · simpa only [Pi.neg_apply, neg_neg] using h3
    · change IsIntegratedSLEPath _ _ _ _ _ _ _ _ _ (Xs ω).life at h4
      rw [h6] at h4
      exact h4
  set G : Set e.space := (toMeasurable P {ω | ¬ (Continuous (B · ω) ∧ Alive (fun t => B t ω) ∧
      Alive (fun t => -B t ω) ∧ IsIntegratedSLEPath (γ ^ 2) w.xL w.xR w.ρL w.ρR (fun t => W t ω)
        (fun i t => (Xs ω).toDrive.left w i t) (fun i t => (Xs ω).toDrive.right w i t) (fun t => B t ω) ⊤ ∧
      (Xs ω).toDrive.frozen w ∧ (Xs ω).life = ⊤)})ᶜ with hGd
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGc : P Gᶜ = 0 := by
    rw [hGd, compl_compl, measure_toMeasurable]
    refine ae_iff.1 ?_
    filter_upwards [hgood, hlife] with ω h h6
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h6⟩
  have hGg : ∀ ω ∈ G, Continuous (B · ω) ∧ Alive (fun t => B t ω) ∧ Alive (fun t => -B t ω) ∧
      IsIntegratedSLEPath (γ ^ 2) w.xL w.xR w.ρL w.ρR (fun t => W t ω) (fun i t => (Xs ω).toDrive.left w i t)
        (fun i t => (Xs ω).toDrive.right w i t) (fun t => B t ω) ⊤ ∧ (Xs ω).toDrive.frozen w ∧
      (Xs ω).life = ⊤ := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  classical
  obtain ⟨B', hB', hB'c, hB'e⟩ : ∃ B' : ℝ≥0 → e.space → ℝ, IsFilteredBrownianReal (nullAugmented F P) B' P ∧
      (∀ ω, Continuous fun t => B' t ω) ∧ ∀ ω ∈ G, ∀ t, B' t ω = B t ω := by
    have hm := isFilteredBrownianReal_modify hBm hGm hGc fun ω hω => (hGg ω hω).1
    exact ⟨_, hm.1, hm.2, fun ω hω t => if_pos hω⟩
  have hB'G : ∀ ω ∈ G, (fun t => B' t ω) = fun t => B t ω := fun ω hω => funext (hB'e ω hω)
  have hB'r := hB'.1
  have hB'm : ∀ t, Measurable (B' t) := fun t => (hB'.2.1 t).mono ((nullAugmented F P).le t) le_rfl
  -- the two comparison Bessel paths
  have hZ := InteractingSLE.Bessel.ae_isBesselPath hB'r.toIsPreBrownianReal hB'c hB'm
    (one_half_pos (α := ℝ)) (le_refl (0 : ℝ))
  have hnc : ∀ ω, Continuous ((-B') · ω) := fun ω => (hB'c ω).neg
  have hnm : ∀ t, Measurable ((-B') t) := fun t => (hB'm t).neg
  have hZ' := InteractingSLE.Bessel.ae_isBesselPath hB'r.neg.toIsPreBrownianReal hnc hnm hc' (le_refl (0 : ℝ))
  have hsmall0 := hs0 e.space P B' hB'r.toIsPreBrownianReal hB'm hB'c
  have hsmall1 := hs1 e.space P (-B') hB'r.neg.toIsPreBrownianReal hnm hnc
  set Z := besselProc (1 / 2) 0 B' with hZd
  set Z' := besselProc (2 / γ ^ 2) 0 (-B') with hZ'd
  set G2 : Set e.space := G ∩ (toMeasurable P {ω | ¬ (IsBesselPath (1 / 2) 0 (fun t => B' t ω) (fun t => Z t ω) ∧
    IsBesselPath (2 / γ ^ 2) 0 (fun t => (-B') t ω) (fun t => Z' t ω))})ᶜ with hG2d
  have hG2m : MeasurableSet G2 := hGm.inter (measurableSet_toMeasurable _ _).compl
  have hG2c : P G2ᶜ = 0 := by
    rw [hG2d, compl_inter]
    refine measure_union_null hGc ?_
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 (hZ.and hZ')
  have hG2G : ∀ ω ∈ G2, ω ∈ G := fun ω h => h.1
  have hG2Z : ∀ ω ∈ G2, IsBesselPath (1 / 2) 0 (fun t => B' t ω) (fun t => Z t ω) ∧
      IsBesselPath (2 / γ ^ 2) 0 (fun t => (-B') t ω) (fun t => Z' t ω) := fun ω h => by
    by_contra h'
    exact h.2 (subset_toMeasurable P _ h')
  -- the equations on the good set
  have hfacts : ∀ ω ∈ G2, Paths γ ρ (fun t => B t ω) (fun t => W t ω) (fun t => V t ω) (fun t => U t ω) := by
    intro ω hω
    obtain ⟨-, -, -, h, hf, -⟩ := hGg ω (hG2G ω hω)
    obtain ⟨h0, hL0, hR0, -, -, -, -, hLW, hWR, -, hiL, hiR, hW', hL, hR', hnL, hnR, -⟩ := h
    simp only [ENNReal.coe_lt_top, forall_true_left, true_and, Real.sqrt_sq hγ0.le] at hLW hWR hiL hiR hW' hL hR' hnL hnR
    have hWc : Continuous fun t => W t ω := hf.1
    have hVc : Continuous fun t => V t ω := hf.2.1 _ _
    have hUc : Continuous fun t => U t ω := hf.2.1 _ _
    have h00 : W 0 ω = 0 := h0
    refine ⟨⟨hWc, hVc, ⟨h00, hL0 il⟩, fun t => ?_, fun t => hiL t il, fun t => ?_, fun t => ?_, hnL il⟩,
      hUc, hR0 ir, fun t => hWR t ir, fun t => hiR t ir, fun t => ?_, hnR ir⟩
    · have h1 : V t ω ≤ W t ω := hLW t il
      simp only [Side.sign]; linarith
    · refine (hW' t).trans ?_
      have e1 : (∑ j : Fin w.left.length, ∫ r in (0 : ℝ)..t,
          w.ρL j / (W r.toNNReal ω - (Xs ω).toDrive.left w j r.toNNReal)) =
          ∫ r in (0 : ℝ)..t, ρ / (W r.toNNReal ω - V r.toNNReal ω) := Fin.sum_univ_one _
      have e2 : (∑ j : Fin w.right.length, ∫ r in (0 : ℝ)..t,
          w.ρR j / (W r.toNNReal ω - (Xs ω).toDrive.right w j r.toNNReal)) =
          ∫ r in (0 : ℝ)..t, (0 : ℝ) / (W r.toNNReal ω - U r.toNNReal ω) := Fin.sum_univ_one _
      rw [e1, e2]
      simp only [zero_div, intervalIntegral.integral_zero, add_zero]
    · refine (hL t il).trans ?_
      change (0 : ℝ) + _ = _
      rw [zero_add]
      rfl
    · refine (hR' t ir).trans ?_
      change (0 : ℝ) + _ = _
      rw [zero_add]
      rfl
  have hgaps : ∀ ω ∈ G2, ∀ t : ℝ≥0, γ * Z t ω ≤ W t ω - V t ω ∧ γ * Z' t ω ≤ U t ω - W t ω := by
    intro ω hω t
    have h2 := hG2Z ω hω
    rw [hB'G ω (hG2G ω hω)] at h2
    have e3 : (fun t => (-B') t ω) = -(fun t => B t ω) := by
      funext s
      simp only [Pi.neg_apply, hB'e ω (hG2G ω hω)]
    rw [e3] at h2
    exact gap_ge hγ hρ (hfacts ω hω) h2.1 h2.2 t
  have hposg : ∀ ω ∈ G2, ∀ t : ℝ≥0, 0 < t → 0 < W t ω - V t ω ∧ 0 < U t ω - W t ω := by
    intro ω hω t ht
    have h2 := hG2Z ω hω
    have hg := hGg ω (hG2G ω hω)
    have e1 : (fun t => B' t ω) = fun t => B t ω := hB'G ω (hG2G ω hω)
    have e3 : (fun t => (-B') t ω) = fun t => -B t ω := by
      funext s
      simp only [Pi.neg_apply, hB'e ω (hG2G ω hω)]
    rw [e1, e3] at h2
    have p1 := bessel_pos (le_refl (1 / 2 : ℝ)) hg.1 h2.1 hg.2.1 ht
    have hc2 : (1 : ℝ) / 2 ≤ 2 / γ ^ 2 := by
      rw [le_div_iff₀ hγ2]; linarith
    have p2 := bessel_pos hc2 hg.1.neg h2.2 hg.2.2.1 ht
    exact ⟨(mul_pos hγ0 p1).trans_le (hgaps ω hω t).1, (mul_pos hγ0 p2).trans_le (hgaps ω hω t).2⟩
  -- the diffusions after time one
  set 𝓖 := nullAugmented F P with h𝓖
  set 𝓕 := InteractingSLE.LP.LP4HB.shiftFiltration 𝓖 1 with h𝓕
  set β : ℝ≥0 → e.space → ℝ := fun t ω => B' (1 + t) ω - B' 1 ω with hβd
  have hβ : IsFilteredBrownianReal 𝓕 β P := InteractingSLE.LP.LP4HB.isFilteredBrownianReal_shift hB' 1
  have hβ0 : ∀ ω, β 0 ω = 0 := fun ω => by simp only [hβd, add_zero, sub_self]
  have hβc : ∀ ω, Continuous (β · ω) := fun ω =>
    ((hB'c ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hG2n : ∀ t, MeasurableSet[𝓖 t] G2 := fun t => by
    have h1 : MeasurableSet[𝓖 t] G2ᶜ := measurableSet_nullAugmented_of_null hG2m.compl hG2c t
    exact (compl_compl G2) ▸ h1.compl
  have hG2F : MeasurableSet[𝓕 0] G2 := hG2n _
  obtain ⟨β2, hβ2, hβ2c, hβ2e, hβ2n⟩ : ∃ β2 : ℝ≥0 → e.space → ℝ, IsFilteredBrownianReal (nullAugmented 𝓕 P) β2 P ∧
      (∀ ω, Continuous fun t => β2 t ω) ∧ (∀ ω ∈ G2, ∀ t, β2 t ω = β t ω) ∧ ∀ ω ∉ G2, ∀ t, β2 t ω = 0 := by
    have hm := isFilteredBrownianReal_modify hβ hG2m hG2c fun ω _ => hβc ω
    exact ⟨_, hm.1, hm.2, fun ω hω t => if_pos hω, fun ω hω t => if_neg hω⟩
  have hβ20 : ∀ ω, β2 0 ω = 0 := fun ω => by
    by_cases h : ω ∈ G2
    · rw [hβ2e ω h, hβ0]
    · exact hβ2n ω h 0
  set 𝓗 := nullAugmented 𝓕 P with h𝓗
  have hFH : ∀ t, 𝓕 t ≤ 𝓗 t := le_nullAugmented 𝓕 P
  have hG2H : MeasurableSet[𝓗 0] G2 := hFH 0 _ hG2F
  have hmeasG : ∀ (Y : ℝ≥0 → e.space → ℝ), AdaptedBefore F (Drive.life ∘ (Stage.toDrive ∘ Xs)) Y → ∀ t,
      Measurable[𝓗 t] (fun ω => if ω ∈ G2 then Y (1 + t) ω else 0) := by
    intro Y hY t A hA
    have h1 : MeasurableSet[𝓗 t] G2 := 𝓗.mono zero_le _ hG2H
    have h2 : MeasurableSet[𝓗 t] {ω | ((1 + t : ℝ≥0) : ℝ≥0∞) < (Xs ω).life ∧ Y (1 + t) ω ∈ A} :=
      hFH t _ (le_nullAugmented F P (1 + t) _ (hY (1 + t) A hA))
    have e1 : (fun ω => if ω ∈ G2 then Y (1 + t) ω else 0) ⁻¹' A =
        (G2 ∩ {ω | ((1 + t : ℝ≥0) : ℝ≥0∞) < (Xs ω).life ∧ Y (1 + t) ω ∈ A}) ∪
          (G2ᶜ ∩ {_ω | (0 : ℝ) ∈ A}) := by
      ext ω
      by_cases hω : ω ∈ G2
      · have hl := (hGg ω (hG2G ω hω)).2.2.2.2.2
        simp [hω, hl]
      · simp [hω]
    rw [e1]
    exact (h1.inter h2).union (h1.compl.inter (MeasurableSet.const _))
  have hWm := hmeasG W hWa
  have hVm := hmeasG V (hLa il)
  have hUm := hmeasG U (hRa ir)
  have hdm : ∀ (a : ℝ) (t : ℝ≥0), Measurable[𝓗 t] fun _ : e.space => a / Real.sqrt (1 + 2 * a * t) :=
    fun _ _ => measurable_const
  -- the left gap
  set YL : ℝ≥0 → e.space → ℝ := fun t ω => W t ω - V t ω with hYL
  set YR : ℝ≥0 → e.space → ℝ := fun t ω => U t ω - W t ω with hYR
  have hYLm : ∀ t, Measurable[𝓗 t] (fun ω => if ω ∈ G2 then YL (1 + t) ω else 0) := fun t => by
    have e1 : (fun ω => if ω ∈ G2 then YL (1 + t) ω else 0) = fun ω =>
        (if ω ∈ G2 then W (1 + t) ω else 0) - (if ω ∈ G2 then V (1 + t) ω else 0) := by
      funext ω; split <;> simp [hYL]
    rw [e1]; exact (hWm t).sub (hVm t)
  have hYRm : ∀ t, Measurable[𝓗 t] (fun ω => if ω ∈ G2 then YR (1 + t) ω else 0) := fun t => by
    have e1 : (fun ω => if ω ∈ G2 then YR (1 + t) ω else 0) = fun ω =>
        (if ω ∈ G2 then U (1 + t) ω else 0) - (if ω ∈ G2 then W (1 + t) ω else 0) := by
      funext ω; split <;> simp [hYR]
    rw [e1]; exact (hUm t).sub (hWm t)
  have hcont : ∀ ω ∈ G2, Continuous (W · ω) ∧ Continuous (V · ω) ∧ Continuous (U · ω) := fun ω hω =>
    ⟨(hfacts ω hω).left.contW, (hfacts ω hω).left.contO, (hfacts ω hω).contp⟩
  have h1pos : ∀ t : ℝ≥0, (0 : ℝ≥0) < 1 + t := fun t => lt_of_lt_of_le one_pos le_self_add
  have hshift : ∀ t : ℝ≥0, ∀ f : ℝ≥0 → ℝ,
      IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume 0 ((1 + t : ℝ≥0) : ℝ) →
      IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume 0 1 →
      (∫ r in (0 : ℝ)..((1 + t : ℝ≥0) : ℝ), f r.toNNReal) - (∫ r in (0 : ℝ)..1, f r.toNNReal)
        = ∫ r in (0 : ℝ)..t, f (1 + r.toNNReal) := by
    intro t f i1 i2
    rw [intervalIntegral.integral_interval_sub_left i1 i2]
    have h1 := intervalIntegral.integral_comp_add_left (a := 0) (b := (t : ℝ)) (fun r : ℝ => f r.toNNReal) 1
    rw [add_zero] at h1
    rw [NNReal.coe_add, NNReal.coe_one, ← h1]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [Real.toNNReal_add zero_le_one hr.1, Real.toNNReal_one]
  -- integrability of the two reciprocal gaps
  have hiV : ∀ ω ∈ G2, ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => (W r.toNNReal ω - V r.toNNReal ω)⁻¹) volume 0 t :=
    fun ω hω t => (hfacts ω hω).left.int t
  have hiU : ∀ ω ∈ G2, ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => (W r.toNNReal ω - U r.toNNReal ω)⁻¹) volume 0 t :=
    fun ω hω t => (hfacts ω hω).int t
  have hiLf : ∀ ω ∈ G2, ∀ (c : ℝ) (t : ℝ≥0),
      IntervalIntegrable (fun r : ℝ => c / YL r.toNNReal ω) volume 0 t := fun ω hω c t => by
    refine ((hiV ω hω t).const_mul c).congr fun r _ => ?_
    simp only [hYL, div_eq_mul_inv]
  have hiRf : ∀ ω ∈ G2, ∀ (c : ℝ) (t : ℝ≥0),
      IntervalIntegrable (fun r : ℝ => c / YR r.toNNReal ω) volume 0 t := fun ω hω c t => by
    refine ((hiU ω hω t).const_mul (-c)).congr fun r _ => ?_
    simp only [hYR, div_eq_mul_inv]
    rw [← neg_sub (U r.toNNReal ω) (W r.toNNReal ω), inv_neg]
    ring
  have hβ2G : ∀ ω ∈ G2, ∀ t, β2 t ω = B (1 + t) ω - B 1 ω := fun ω hω t => by
    rw [hβ2e ω hω]
    simp only [hβd, hB'e ω (hG2G ω hω)]
  have haL : 0 < ρ + 2 := by linarith
  set νL : ℝ≥0 → e.space → ℝ := fun t ω => (ρ + 2) / YL (1 + t) ω with hνL
  set μL : ℝ≥0 → e.space → ℝ := fun t ω =>
    if ω ∈ G2 then νL t ω else (ρ + 2) / Real.sqrt (1 + 2 * (ρ + 2) * t) with hμL
  set μR : ℝ≥0 → e.space → ℝ := fun t ω =>
    if ω ∈ G2 then 2 / YR (1 + t) ω - ρ / YL (1 + t) ω else 2 / Real.sqrt (1 + 2 * 2 * t) with hμR
  have hμLm : ∀ t, Measurable[𝓗 t] (μL t) := fun t => by
    have e1 : μL t = fun ω => if ω ∈ G2 then (ρ + 2) / (if ω ∈ G2 then YL (1 + t) ω else 0)
        else (ρ + 2) / Real.sqrt (1 + 2 * (ρ + 2) * t) := by
      funext ω; simp only [hμL, hνL]; split <;> rfl
    rw [e1]
    exact Measurable.ite (𝓗.mono zero_le _ hG2H) (measurable_const.div (hYLm t)) measurable_const
  have hμRm : ∀ t, Measurable[𝓗 t] (μR t) := fun t => by
    have e1 : μR t = fun ω => if ω ∈ G2 then 2 / (if ω ∈ G2 then YR (1 + t) ω else 0)
          - ρ / (if ω ∈ G2 then YL (1 + t) ω else 0)
        else 2 / Real.sqrt (1 + 2 * 2 * t) := by
      funext ω; simp only [hμR]; split <;> rfl
    rw [e1]
    exact Measurable.ite (𝓗.mono zero_le _ hG2H)
      ((measurable_const.div (hYRm t)).sub (measurable_const.div (hYLm t))) measurable_const
  have hYLc : ∀ ω ∈ G2, Continuous (YL · ω) := fun ω hω => (hcont ω hω).1.sub (hcont ω hω).2.1
  have hYRc : ∀ ω ∈ G2, Continuous (YR · ω) := fun ω hω => (hcont ω hω).2.2.sub (hcont ω hω).1
  have hYLp : ∀ ω ∈ G2, ∀ t : ℝ≥0, 0 < YL (1 + t) ω := fun ω hω t => (hposg ω hω _ (h1pos t)).1
  have hYRp : ∀ ω ∈ G2, ∀ t : ℝ≥0, 0 < YR (1 + t) ω := fun ω hω t => (hposg ω hω _ (h1pos t)).2
  have hsh : Continuous fun t : ℝ≥0 => 1 + t := continuous_const.add continuous_id
  have hDL : Diff 𝓗 β2 (γ ^ 2) γ (gapProc G2 (ρ + 2) YL) μL := by
    refine mkDiff (a := ρ + 2) (ν := νL) hG2H haL rfl hβ20 hβ2c hβ2n hYLm hYLc hYLp (fun t ω => rfl) hμLm
      (fun ω hω => continuous_const.div ((hYLc ω hω).comp hsh) fun t => (hYLp ω hω t).ne') (fun ω hω t => ?_)
      (fun ω hω t => ?_) (by linarith [hρ.1])
    · have h1 := (hfacts ω hω).left.drive
      have h2 := (hfacts ω hω).left.force
      have key : ∀ s : ℝ≥0, YL s ω = γ * B s ω + ∫ r in (0 : ℝ)..s, (ρ + 2) / YL r.toNNReal ω := by
        intro s
        have e1 := h1 s
        have e2 := h2 s
        have e3 : ∫ r in (0 : ℝ)..s, 2 / (V r.toNNReal ω - W r.toNNReal ω)
            = -∫ r in (0 : ℝ)..s, 2 / YL r.toNNReal ω := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun r _ => ?_
          simp only [hYL]
          rw [← neg_sub (W r.toNNReal ω), div_neg]
        have e4 : ∫ r in (0 : ℝ)..s, (ρ + 2) / YL r.toNNReal ω
            = (∫ r in (0 : ℝ)..s, ρ / YL r.toNNReal ω) + ∫ r in (0 : ℝ)..s, 2 / YL r.toNNReal ω := by
          rw [← intervalIntegral.integral_add (hiLf ω hω ρ s) (hiLf ω hω 2 s)]
          refine intervalIntegral.integral_congr fun r _ => ?_
          exact add_div _ _ _
        have e5 : ∫ r in (0 : ℝ)..s, ρ / (W r.toNNReal ω - V r.toNNReal ω)
            = ∫ r in (0 : ℝ)..s, ρ / YL r.toNNReal ω := rfl
        rw [e5] at e1
        rw [e3] at e2
        rw [e4]
        change W s ω - V s ω = _
        linarith
      have h3 := hshift t (fun s => (ρ + 2) / YL s ω) (hiLf ω hω _ _) (by
        simpa only [NNReal.coe_one] using hiLf ω hω (ρ + 2) 1)
      have k1 := key (1 + t)
      have k2 := key 1
      rw [NNReal.coe_one] at k2
      rw [hβ2G ω hω]
      simp only [hνL]
      linarith
    · simp only [hνL]
      rw [div_mul_cancel₀ _ (hYLp ω hω t).ne']
      linarith [hρ.1]
  have hDR : Diff 𝓗 β2 (γ ^ 2) (-γ) (gapProc G2 2 YR) μR := by
    refine mkDiff (a := 2) (ν := fun t ω => 2 / YR (1 + t) ω - ρ / YL (1 + t) ω) hG2H two_pos (neg_sq γ)
      hβ20 hβ2c hβ2n hYRm hYRc hYRp
      (fun t ω => rfl) hμRm
      (fun ω hω => (continuous_const.div ((hYRc ω hω).comp hsh) fun t => (hYRp ω hω t).ne').sub
        (continuous_const.div ((hYLc ω hω).comp hsh) fun t => (hYLp ω hω t).ne'))
      (fun ω hω t => ?_) (fun ω hω t => ?_) (by linarith)
    · have h1 := (hfacts ω hω).left.drive
      have h2 := (hfacts ω hω).force
      have key : ∀ s : ℝ≥0, YR s ω = -γ * B s ω
          + ∫ r in (0 : ℝ)..s, (2 / YR r.toNNReal ω - ρ / YL r.toNNReal ω) := by
        intro s
        have e1 := h1 s
        have e2 := h2 s
        rw [intervalIntegral.integral_sub (hiRf ω hω 2 s) (hiLf ω hω ρ s)]
        have e5 : ∫ r in (0 : ℝ)..s, ρ / (W r.toNNReal ω - V r.toNNReal ω)
            = ∫ r in (0 : ℝ)..s, ρ / YL r.toNNReal ω := rfl
        have e6 : ∫ r in (0 : ℝ)..s, 2 / (U r.toNNReal ω - W r.toNNReal ω)
            = ∫ r in (0 : ℝ)..s, 2 / YR r.toNNReal ω := rfl
        rw [e5] at e1
        rw [e6] at e2
        change U s ω - W s ω = _
        linarith
      have i0 : ∀ s : ℝ≥0, IntervalIntegrable
          (fun r : ℝ => 2 / YR r.toNNReal ω - ρ / YL r.toNNReal ω) volume 0 s := fun s =>
        (hiRf ω hω 2 s).sub (hiLf ω hω ρ s)
      have h3 := hshift t (fun s => 2 / YR s ω - ρ / YL s ω) (i0 _) (by simpa only [NNReal.coe_one] using i0 1)
      have k1 := key (1 + t)
      have k2 := key 1
      rw [NNReal.coe_one] at k2
      rw [hβ2G ω hω]
      linarith
    · have p1 := hYRp ω hω t
      have p2 := hYLp ω hω t
      have e1 : (2 / YR (1 + t) ω - ρ / YL (1 + t) ω) * YR (1 + t) ω
          = 2 + -ρ * (YR (1 + t) ω / YL (1 + t) ω) := by
        field_simp
        ring
      rw [e1]
      have : 0 ≤ -ρ * (YR (1 + t) ω / YL (1 + t) ω) := mul_nonneg (neg_nonneg.2 hρ.2) (div_pos p1 p2).le
      linarith
  -- the maximal inequalities
  set c : ℝ := 2 - γ ^ 2 / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hdL : ∀ t ω, c ≤ μL t ω * gapProc G2 (ρ + 2) YL t ω + 2 - γ ^ 2 := by
    intro t ω
    have e1 : μL t ω * gapProc G2 (ρ + 2) YL t ω = ρ + 2 := by
      by_cases hω : ω ∈ G2
      · simp only [hμL, hνL, gapProc, if_pos hω]
        rw [div_mul_cancel₀ _ (hYLp ω hω t).ne']
      · simp only [hμL, gapProc, if_neg hω]
        rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 (by positivity)).ne']
    rw [e1, hc]
    linarith [hρ.1]
  have hdR : ∀ t ω, c ≤ μR t ω * gapProc G2 2 YR t ω + 2 - γ ^ 2 := by
    intro t ω
    have e1 : 2 ≤ μR t ω * gapProc G2 2 YR t ω := by
      by_cases hω : ω ∈ G2
      · have p1 := hYRp ω hω t
        have p2 := hYLp ω hω t
        have e2 : (2 / YR (1 + t) ω - ρ / YL (1 + t) ω) * YR (1 + t) ω
            = 2 + -ρ * (YR (1 + t) ω / YL (1 + t) ω) := by
          field_simp
          ring
        simp only [hμR, gapProc, if_pos hω]
        rw [e2]
        exact le_add_of_nonneg_right (mul_nonneg (neg_nonneg.2 hρ.2) (div_pos p1 p2).le)
      · simp only [hμR, gapProc, if_neg hω]
        rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 (by positivity)).ne']
    rw [hc]
    linarith
  have vL := gap_ville hβ2 hDL hc0 hdL hR0
  have vR := gap_ville hβ2 hDR hc0 hdR hR0
  -- the union bound
  set E0 := {ω | Z 1 ω ≤ x0}
  set E1 := {ω | Z' 1 ω ≤ x1}
  set E2 := {ω | ∃ t, R ≤ ratio (gapProc G2 (ρ + 2) YL) t ω}
  set E3 := {ω | ∃ t : ℝ≥0, R ≤ c * ∫ r in (0 : ℝ)..t,
    ratio (gapProc G2 (ρ + 2) YL) r.toNNReal ω / gapProc G2 (ρ + 2) YL r.toNNReal ω ^ 2}
  set E4 := {ω | ∃ t, R ≤ ratio (gapProc G2 2 YR) t ω}
  set E5 := {ω | ∃ t : ℝ≥0, R ≤ c * ∫ r in (0 : ℝ)..t,
    ratio (gapProc G2 2 YR) r.toNNReal ω / gapProc G2 2 YR r.toNNReal ω ^ 2}
  set E6 := {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ τ0 ∧ m < |B' t ω|}
  set N := {ω | ¬ ((Xs ω).generated ∧ IGBlueprint.Lib.N2_8.SimpleStage (Xs ω) ∧ (Xs ω).W 0 = 0)}
  have hsub : {ω | ¬ Good γ x R τ d (Xs ω)} ⊆ G2ᶜ ∪ E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 ∪ N := by
    intro ω hbad
    by_contra h
    simp only [mem_union, not_or, mem_compl_iff, not_not] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hω, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hN⟩ := h
    simp only [E6, mem_setOf_eq, not_exists, not_and, not_lt] at h6
    have hsω : (Xs ω).generated ∧ IGBlueprint.Lib.N2_8.SimpleStage (Xs ω) ∧ (Xs ω).W 0 = 0 := not_not.1 hN
    simp only [E0, E1, E2, E3, E4, E5, mem_setOf_eq, not_le, not_exists] at h0 h1 h2 h3 h4 h5
    have hP := hfacts ω hω
    have hforceL : Force 1 (fun t => (Xs ω).W t.toNNReal) (fun t => (Xs ω).V .left 0 t.toNNReal) := by
      refine force_of_integral (W := fun t => W t ω) (F := fun t => V t ω) hP.left.contW hP.left.contO
        (fun t ht => by rw [one_mul]; exact (hposg ω hω t ht).1) (fun t => ?_) hP.left.force
      refine ((hiV ω hω t).const_mul (-2)).congr fun r _ => ?_
      rw [← neg_sub (W r.toNNReal ω) (V r.toNNReal ω), div_neg, neg_mul, ← div_eq_mul_inv]
    have hforceR : Force (-1) (fun t => (Xs ω).W t.toNNReal) (fun t => (Xs ω).V .right 0 t.toNNReal) := by
      refine force_of_integral (W := fun t => W t ω) (F := fun t => U t ω) hP.left.contW hP.contp
        (fun t ht => by linarith [(hposg ω hω t ht).2]) (fun t => ?_) hP.force
      refine ((hiU ω hω t).const_mul (-2)).congr fun r _ => ?_
      rw [← neg_sub (U r.toNNReal ω) (W r.toNNReal ω), inv_neg, neg_mul_neg, ← div_eq_mul_inv]
    have hsm : ∀ t : ℝ, t ∈ Icc 0 τ → |(Xs ω).W t.toNNReal| ≤ d ∧ |(Xs ω).V .left 0 t.toNNReal| ≤ d ∧
        |(Xs ω).V .right 0 t.toNNReal| ≤ d := by
      intro t ht
      have h2Z := hG2Z ω hω
      rw [hB'G ω (hG2G ω hω)] at h2Z
      have e3 : (fun t => (-B') t ω) = -(fun t => B t ω) := by
        funext s
        simp only [Pi.neg_apply, hB'e ω (hG2G ω hω)]
      rw [e3] at h2Z
      have hb : ∀ s : ℝ≥0, (s : ℝ) ≤ τ → |B s ω| ≤ m := fun s hs => by
        rw [← hB'e ω (hG2G ω hω)]
        exact h6 s (hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
      have ht' : ((t.toNNReal : ℝ≥0) : ℝ) ≤ τ := by
        rw [Real.coe_toNNReal t ht.1]; exact ht.2
      have h7 := small_of hγ0 hρ2.le hρ.2 hP h2Z.1 h2Z.2 (hgaps ω hω) hτ hsτ hb t.toNNReal ht'
      have hKm : (22 / γ + 6 * γ) * m ≤ d := by
        rw [← hK, hm]
        have : K * (d / K / 2) = d / 2 := by field_simp
        rw [this]
        linarith
      exact ⟨h7.1.trans hKm, h7.2.1.trans hKm, h7.2.2.trans hKm⟩
    have hchord : ChordFacts (Xs ω) := by
      have hg := hGg ω (hG2G ω hω)
      refine chordFacts_of (k := γ ^ 2) (ρ := ρ) (B := fun t => B t ω) hg.2.2.2.2.2 hsω.1 hsω.2.1 hsω.2.2 ?_
        (hposg ω hω)
      rw [hg.2.2.2.2.2]
      exact hg.2.2.2.1
    refine hbad ⟨hP.left.contW, ?_, ?_, hforceL, hforceR, hsm, hchord⟩
    · refine gap_of (G := G2) (ω := ω) hω (a := ρ + 2) (Y := YL) hc0 hP.left.contW hP.left.contO
        (fun t => (one_mul _).symm) (fun t ht => by rw [one_mul]; exact (hposg ω hω t ht).1)
        (fun t ht => ?_) (fun t => ?_) hP.left.force ?_ h2 h3
      · have := (hposg ω hω t (lt_of_lt_of_le one_pos ht)).1
        exact (sub_neg.2 (sub_pos.1 this)).ne
      · refine (hiLf ω hω (-2) t).congr fun r _ => ?_
        simp only [hYL]
        rw [← neg_sub (W r.toNNReal ω) (V r.toNNReal ω), div_neg, neg_div]
      · rw [one_mul]
        calc x = γ * min x0 x1 := hx
          _ ≤ γ * Z 1 ω := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h0.le) hγ0.le
          _ ≤ _ := (hgaps ω hω 1).1
    · refine gap_of (G := G2) (ω := ω) hω (a := 2) (Y := YR) hc0 hP.left.contW hP.contp
        (fun t => by simp only [hYR]; ring) (fun t ht => ?_)
        (fun t ht => ?_) (fun t => hiRf ω hω 2 t) hP.force ?_ h4 h5
      · have := (hposg ω hω t ht).2
        linarith
      · exact (hposg ω hω t (lt_of_lt_of_le one_pos ht)).2.ne'
      · have h6 := (hgaps ω hω 1).2
        have h7 : γ * min x0 x1 ≤ γ * Z' 1 ω :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h1.le) hγ0.le
        change γ * min x0 x1 ≤ _
        linarith
  have hG2r : P.real G2ᶜ = 0 := by rw [measureReal_def, hG2c, ENNReal.toReal_zero]
  have hE0 : P.real E0 ≤ ε / 8 := hsmall0
  have hE1 : P.real E1 ≤ ε / 8 := hsmall1
  have hE6 : P.real E6 ≤ ε / 4 := hbm e.space P B' hB'r.toIsPreBrownianReal hB'm hB'c
  have hN : P.real N = 0 := by rw [measureReal_def, ae_iff.1 hsimp, ENNReal.toReal_zero]
  have hE2 : P.real E2 ≤ ε / 8 := vL.1.trans hRε
  have hE3 : P.real E3 ≤ ε / 8 := vL.2.trans hRε
  have hE4 : P.real E4 ≤ ε / 8 := vR.1.trans hRε
  have hE5 : P.real E5 ≤ ε / 8 := vR.2.trans hRε
  refine (measureReal_mono hsub).trans ?_
  have u7 := measureReal_union_le (μ := P) (G2ᶜ ∪ E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6) N
  have u8 := measureReal_union_le (μ := P) (G2ᶜ ∪ E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) E6
  have u1 := measureReal_union_le (μ := P) (G2ᶜ ∪ E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4) E5
  have u2 := measureReal_union_le (μ := P) (G2ᶜ ∪ E0 ∪ E1 ∪ E2 ∪ E3) E4
  have u3 := measureReal_union_le (μ := P) (G2ᶜ ∪ E0 ∪ E1 ∪ E2) E3
  have u4 := measureReal_union_le (μ := P) (G2ᶜ ∪ E0 ∪ E1) E2
  have u5 := measureReal_union_le (μ := P) (G2ᶜ ∪ E0) E1
  have u6 := measureReal_union_le (μ := P) G2ᶜ E0
  linarith

end MoT.Num.N11_7
