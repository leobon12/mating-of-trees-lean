import MoT.S32L4G
import MoT.S32L4H
import MoT.S32L4I

/-!
# 32.L4, part J: the discount goes to zero

With the discount `q` the two sides differ by the factor `(1 - e^{-q^β}) q^{-β}`, `β = 1 - 1/p`, which tends to `1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

/-- The rates which go to zero. -/
def rate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem rate_tendsto : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem rate_anti : Antitone rate := fun m n h => by
  unfold rate
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

/-- `e^{-q t}` increases to `1`. -/
theorem disc_mono (t : ℝ≥0) : Monotone fun n => ENNReal.ofReal (Real.exp (-rate n * t)) := fun m n h => by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_right (rate_anti h) t.coe_nonneg
  linarith

theorem disc_tendsto (t : ℝ≥0) : Tendsto (fun n => ENNReal.ofReal (Real.exp (-rate n * t))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => Real.exp (-rate n * t)) atTop (𝓝 (Real.exp (-0 * t))) :=
    (Real.continuous_exp.tendsto _).comp (rate_tendsto.neg.mul_const _)
  have h2 := ENNReal.tendsto_ofReal h1
  simpa using h2

/-- The factor. -/
def fac (p q : ℝ) : ℝ := (1 - Real.exp (-(q ^ (1 - 1 / p)))) * q ^ (1 / p) / q

theorem fac_tendsto {p : ℝ} (hp : 1 < p) : Tendsto (fun n => fac p (rate n)) atTop (𝓝 1) := by
  have hβ : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one (by linarith)).2 hp
    linarith
  have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    have h := ((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1
    simpa using h
  have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have h2 : Tendsto (fun n => rate n ^ (1 - 1 / p)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => (Real.rpow_pos_of_pos (rate_pos n) _).ne'⟩
    have := rate_tendsto.rpow_const (p := 1 - 1 / p) (Or.inr hβ.le)
    rwa [Real.zero_rpow hβ.ne'] at this
  refine (h1.comp h2).congr fun n => ?_
  have hr := rate_pos n
  have h3 : rate n ^ (1 / p) / rate n = (rate n ^ (1 - 1 / p))⁻¹ := by
    rw [← Real.rpow_neg hr.le, neg_sub, Real.rpow_sub hr, Real.rpow_one]
  simp only [Function.comp, zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul]
  rw [fac, mul_div_assoc, h3, mul_comm]

instance sfinite_leb : SFinite leb := by unfold leb; infer_instance

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

omit [IsProbabilityMeasure P] in
theorem region [SFinite P] {S : Ω → ℝ≥0} (hS : Measurable S) {f : Ω × ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ t in Iio (S ω), f (ω, t) ∂leb ∂P = ∫⁻ r in {r : Ω × ℝ≥0 | r.2 < S r.1}, f r ∂P.prod leb := by
  have hE : MeasurableSet {r : Ω × ℝ≥0 | r.2 < S r.1} := measurableSet_lt measurable_snd (hS.comp measurable_fst)
  rw [← lintegral_indicator hE, lintegral_prod _ (hf.indicator hE).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr fun t => ?_
  by_cases ht : t < S ω <;> simp [indicator, ht]

/-- **The identity for a process whose paths are all good**, with a stopping time `S` in the zero set at which it restarts. -/
theorem core {p : ℝ} (hp : 1 < p) (h : ∀ q, 0 < q → Proc 𝓕 Y P q (q ^ (1 / p))) (hi : HasIndepIncrements Y P)
    (hs : ∀ s t, s ≤ t → IdentDistrib (fun ω => Y t ω - Y s ω) (Y (t - s)) P P) {S : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (hSF : ∀ᵐ ω ∂P, S ω ∈ infSet (path Y ω))
    (hid : IdentDistrib (fun ω (u : ℝ≥0) => Y (S ω + u) ω - Y (S ω) ω) (path Y) P P)
    (hind : Indep hS.measurableSpace
      (MeasurableSpace.comap (fun ω (u : ℝ≥0) => Y (S ω + u) ω - Y (S ω) ω) MeasurableSpace.pi) P)
    (hSl : ∀ q, 0 < q → ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * S ω)) ∂P = ENNReal.ofReal (Real.exp (-(q ^ (1 - 1 / p)))))
    {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ t in Iio (S ω), G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂leb ∂P =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ω, G (cut (path Y ω) a, a) ∂P := by
  have h1 := h 1 one_pos
  have hg := h1.good
  have hm := h1.meas
  have hSm : Measurable S := by
    refine measurable_of_Iic fun c => ?_
    have h1 := (𝓕.le c) _ (hS c)
    simp only [WithTop.coe_le_coe] at h1
    exact h1
  set L : Ω × ℝ≥0 → (ℝ≥0 → ℝ) × ℝ := fun r => (backAt (path Y r.1) r.2, aboveInf (path Y r.1) r.2) with hL
  set R : ℝ × Ω → (ℝ≥0 → ℝ) × ℝ := fun r => (cut (path Y r.2) r.1, r.1) with hR
  have hZ1 : ∀ u, Measurable fun r : Ω × ℝ≥0 => path Y r.1 u := fun u => (hm u).comp measurable_fst
  have hZ2 : ∀ u, Measurable fun r : ℝ × Ω => path Y r.2 u := fun u => (hm u).comp measurable_snd
  have hLm : Measurable L := (meas_backAt hZ1 (fun r => (hg r.1).cad) (fun r => (hg r.1).nice) measurable_snd).prodMk
    (meas_aboveInf hZ1 (fun r => (hg r.1).cad) measurable_snd)
  have hRm : Measurable R := (meas_cut hZ2 (fun r => (hg r.2).cad) measurable_fst).prodMk measurable_fst
  set μ := (P.prod leb).restrict {r : Ω × ℝ≥0 | r.2 < S r.1} with hμ
  set ν := (volume.restrict (Ioi (0 : ℝ))).prod P with hν
  -- the identity with a discount
  have star : ∀ (G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞), Measurable G → (∀ x, G x ≤ (1 : ℝ≥0)) → ∀ q, 0 < q →
      ∫⁻ r, ENNReal.ofReal (Real.exp (-q * r.2)) * G (L r) ∂μ =
        ENNReal.ofReal (fac p q) * ∫⁻ r, disc q (path Y r.2) r.1 * G (R r) ∂ν := by
    intro G hG hG1 q hq
    have hl : 0 < q ^ (1 / p) := Real.rpow_pos_of_pos hq _
    have hrp := rho_prob hq
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
    have e1 : ∫⁻ ω, ∫⁻ t in Iio (S ω), G (L (ω, t)) ∂rho q ∂P =
        ENNReal.ofReal q * ∫⁻ r, ENNReal.ofReal (Real.exp (-q * r.2)) * G (L r) ∂μ := by
      have hw : Measurable fun r : Ω × ℝ≥0 => ENNReal.ofReal (Real.exp (-q * r.2)) * G (L r) := by
        have := hG.comp hLm
        exact Measurable.mul (by fun_prop) this
      rw [hμ, ← region hSm hw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rho q (f := fun t => G (L (ω, t))) ((hG.comp hLm).comp measurable_prodMk_left) _ measurableSet_Iio]
      refine lintegral_congr fun t => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hq.le]
    have e2 := before_stop hq hg hm hS hSF hid hind hG hG1
    have e3 : ∫⁻ ω, ∫⁻ t, G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂rho q ∂P =
        ENNReal.ofReal (q ^ (1 / p)) * ∫⁻ r, disc q (path Y r.2) r.1 * G (R r) ∂ν := by
      have hw : Measurable fun r : ℝ × Ω => disc q (path Y r.2) r.1 * G (R r) :=
        (meas_disc hq hZ2 (fun r => (hg r.2).cad) measurable_fst).mul (hG.comp hRm)
      rw [backAt_law hq hm (fun ω => (hg ω).cad) (fun ω => (hg ω).nice) hG, hν, lintegral_prod _ hw.aemeasurable,
        ← (h q hq).forward hG, lintegral_lintegral_swap]
      · exact lintegral_congr fun t => back0_law hm (fun ω => (hg ω).cad) (.of_forall fun ω => (hg ω).zero) hi hs hG t
      · have hZc : ∀ r : Ω × ℝ≥0, IsCadlag (path Y r.1) := fun r => (hg r.1).cad
        have hI := meas_infOn hZ1 hZc (measurable_const (a := (0 : ℝ≥0))) measurable_snd fun _ => zero_le
        refine (hG.comp ((measurable_pi_iff.2 fun s => ?_).prodMk (meas_aboveInf hZ1 hZc measurable_snd))).aemeasurable
        exact Measurable.ite (measurableSet_lt hI (meas_infOn hZ1 hZc (measurable_snd.sub_const s) measurable_snd fun _ => tsub_le_self))
          ((meas_eval hZ1 hZc (measurable_snd.sub_const s)).sub hI) measurable_const
    have e4 : ENNReal.ofReal q * ∫⁻ r, ENNReal.ofReal (Real.exp (-q * r.2)) * G (L r) ∂μ =
        ENNReal.ofReal q * (ENNReal.ofReal (fac p q) * ∫⁻ r, disc q (path Y r.2) r.1 * G (R r) ∂ν) := by
      have hx : 0 ≤ 1 - Real.exp (-(q ^ (1 - 1 / p))) := by
        have := Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg hq.le (1 - 1 / p)))
        linarith
      rw [← e1]
      refine e2.trans ?_
      rw [e3, hSl q hq, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul hq.le, fac]
      congr 2
      field_simp
    exact (ENNReal.mul_right_inj hq0 ENNReal.ofReal_ne_top).1 e4
  -- bounded functions
  have bdd : ∀ (G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞), Measurable G → (∀ x, G x ≤ (1 : ℝ≥0)) → ∫⁻ r, G (L r) ∂μ = ∫⁻ r, G (R r) ∂ν := by
    intro G hG hG1
    have t1 : Tendsto (fun n => ∫⁻ r, ENNReal.ofReal (Real.exp (-rate n * r.2)) * G (L r) ∂μ) atTop (𝓝 (∫⁻ r, G (L r) ∂μ)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) (.of_forall fun r m n hmn => ?_) (.of_forall fun r => ?_)
      · exact (Measurable.mul (by fun_prop) (hG.comp hLm)).aemeasurable
      · exact mul_le_mul_left (disc_mono r.2 hmn) _
      · have := ENNReal.Tendsto.mul_const (disc_tendsto r.2) (b := G (L r)) (Or.inl one_ne_zero)
        rwa [one_mul] at this
    have t2 : Tendsto (fun n => ∫⁻ r, disc (rate n) (path Y r.2) r.1 * G (R r) ∂ν) atTop (𝓝 (∫⁻ r, G (R r) ∂ν)) := by
      have hd : ∀ n (r : ℝ × Ω), disc (rate n) (path Y r.2) r.1 =
          ENNReal.ofReal (Real.exp (-rate n * (lineTime (fun t => -path Y r.2 t) r.1 : ℝ≥0))) := fun n r =>
        rho_passage (hg r.2) (rate_pos n) r.1
      refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) (.of_forall fun r m n hmn => ?_) (.of_forall fun r => ?_)
      · exact ((meas_disc (rate_pos n) hZ2 (fun r => (hg r.2).cad) measurable_fst).mul (hG.comp hRm)).aemeasurable
      · dsimp only
        rw [hd, hd]
        exact mul_le_mul_left (disc_mono _ hmn) _
      · simp only [hd]
        have := ENNReal.Tendsto.mul_const (disc_tendsto (lineTime (fun t => -path Y r.2 t) r.1)) (b := G (R r)) (Or.inl one_ne_zero)
        rwa [one_mul] at this
    have t3 : Tendsto (fun n => ENNReal.ofReal (fac p (rate n))) atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal (fac_tendsto hp)
    have t4 := ENNReal.Tendsto.mul t3 (Or.inl one_ne_zero) t2 (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at t4
    exact tendsto_nhds_unique t1 (t4.congr fun n => (star G hG hG1 _ (rate_pos n)).symm)
  have hmap : μ.map L = ν.map R := by
    refine Measure.ext fun A hA => ?_
    have := bdd (A.indicator fun _ => 1) (measurable_const.indicator hA) fun x => by
      by_cases hx : x ∈ A <;> simp [hx]
    rwa [← lintegral_map (measurable_const.indicator hA) hLm, ← lintegral_map (measurable_const.indicator hA) hRm,
      lintegral_indicator_const hA, lintegral_indicator_const hA, one_mul, one_mul] at this
  have r1 := region (P := P) hSm (f := fun r => G (L r)) (hG.comp hLm)
  refine r1.trans ?_
  rw [← lintegral_prod (fun r : ℝ × Ω => G (R r)) (hG.comp hRm).aemeasurable, ← lintegral_map hG hLm, ← lintegral_map hG hRm]
  exact congrArg (fun m => ∫⁻ x, G x ∂m) hmap

end MoT.S32L4
