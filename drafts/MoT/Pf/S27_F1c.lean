import MoT.Pf.S27_F1b

/-!
# Section 27, piece F1, helper c: the compensated Poisson sum is the stable process

`Phi c p (N ω)` is a Lévy process with right continuity and left limits, and `E e^{-λX_t} = e^{c t λ^p}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Pf.S27_F1

/-! ## The exponent -/

/-- `e^{-lz} - 1 + lz = l² ∫_0^z (z-r) e^{-lr} dr`. -/
lemma comp_eq {l z : ℝ} (hl : 0 < l) (hz : 0 ≤ z) :
    ∫ r in (0 : ℝ)..z, l ^ 2 * ((z - r) * Real.exp (-(l * r))) = Real.exp (-(l * z)) - 1 + l * z := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) z, HasDerivAt (fun r => -(l * (z - r)) * Real.exp (-(l * r)) + Real.exp (-(l * r)))
      (l ^ 2 * ((z - r) * Real.exp (-(l * r)))) r := by
    intro r _
    have h1 : HasDerivAt (fun r => -(l * r)) (-l) r := (((hasDerivAt_id' r).const_mul l).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun r => -(l * (z - r))) l r :=
      ((((hasDerivAt_id' r).const_sub z).const_mul l).neg).congr_deriv (by ring)
    exact ((h2.mul h1.exp).add h1.exp).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, neg_zero, zero_mul, zero_add, sub_zero, Real.exp_zero, mul_one]
  ring

lemma comp_nonneg (x : ℝ) : 0 ≤ Real.exp (-x) - 1 + x := by
  linarith [Real.add_one_le_exp (-x)]

lemma inner_int {c p : ℝ} (hc : 0 < c) (hp : 1 < p ∧ p < 2) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in Ioi r, ENNReal.ofReal (c * cStable p * z ^ (-1 - p)) * ENNReal.ofReal (z - r) =
      ENNReal.ofReal (c * cStable p * r ^ (1 - p) / (p * (p - 1))) := by
  have hcp := cStable_pos hp
  have h1 : -p < -1 := by linarith [hp.1]
  have h2 : -1 - p < -1 := by linarith [hp.1]
  have i1 : IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioi r) := integrableOn_Ioi_rpow_of_lt h1 hr
  have i2 : IntegrableOn (fun x : ℝ => x ^ (-1 - p)) (Ioi r) := integrableOn_Ioi_rpow_of_lt h2 hr
  have hi : IntegrableOn (fun x : ℝ => c * cStable p * (x ^ (-p) - r * x ^ (-1 - p))) (Ioi r) :=
    (i1.sub (i2.const_mul r)).const_mul _
  have h3 : ∫⁻ z in Ioi r, ENNReal.ofReal (c * cStable p * z ^ (-1 - p)) * ENNReal.ofReal (z - r) =
      ∫⁻ z in Ioi r, ENNReal.ofReal (c * cStable p * (z ^ (-p) - r * z ^ (-1 - p))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz0 : 0 < z := hr.trans hz
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc.le hcp.le) (Real.rpow_nonneg hz0.le _))]
    congr 1
    have : z ^ (-p) = z ^ (-1 - p) * z := by
      conv_rhs => arg 2; rw [← Real.rpow_one z]
      rw [← Real.rpow_add hz0]
      congr 1
      ring
    rw [this]
    ring
  rw [h3, ← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_const_mul, integral_sub i1 (i2.const_mul r), integral_const_mul, integral_Ioi_rpow_of_lt h1 hr,
      integral_Ioi_rpow_of_lt h2 hr, show -p + 1 = 1 - p by ring, show -1 - p + 1 = -p by ring]
    have : r ^ (1 - p) = r * r ^ (-p) := by
      conv_rhs => arg 1; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr, sub_eq_add_neg]
    rw [this]
    have h4 : p ≠ 0 := by linarith [hp.1]
    have h5 : p - 1 ≠ 0 := by linarith [hp.1]
    have h6 : 1 - p ≠ 0 := by linarith [hp.1]
    field_simp
    ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hr.trans hx
    refine mul_nonneg (mul_nonneg hc.le hcp.le) (sub_nonneg.2 ?_)
    have : x ^ (-p) = x ^ (-1 - p) * x := by
      conv_rhs => arg 2; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    rw [this, mul_comm r]
    exact mul_le_mul_of_nonneg_left (le_of_lt hx) (Real.rpow_nonneg hx0.le _)

/-- The exponent over the sizes larger than `u`. -/
def bet (c p l u : ℝ) : ℝ≥0∞ := ∫⁻ z in Ioi u, ENNReal.ofReal (Real.exp (-(l * z)) - 1 + l * z) ∂PiSt c p

/-- `∫_{z>0} (e^{-lz} - 1 + lz) c c_p z^{-1-p} dz = c l^p`. -/
lemma bet_zero {c p : ℝ} (hc : 0 < c) (hp : 1 < p ∧ p < 2) {l : ℝ} (hl : 0 ≤ l) : bet c p l 0 = ENNReal.ofReal (c * l ^ p) := by
  rcases hl.eq_or_lt with rfl | hl
  · simp [bet, Real.zero_rpow (by linarith [hp.1] : p ≠ 0)]
  have hcp := cStable_pos hp
  set g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (c * cStable p * z ^ (-1 - p)) with hg
  set e : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (l ^ 2 * Real.exp (-(l * r))) with he
  set d : ℝ → ℝ → ℝ≥0∞ := fun z r => ENNReal.ofReal (z - r) with hd
  have hgm : Measurable g := by fun_prop
  have hem : Measurable e := by fun_prop
  unfold bet
  rw [setLIntegral_PiSt c p measurableSet_Ioi subset_rfl (by fun_prop)]
  have hexp : ∀ z : ℝ, 0 < z → ENNReal.ofReal (Real.exp (-(l * z)) - 1 + l * z) =
      ∫⁻ r in Ioi (0 : ℝ), (Iio z).indicator (fun r => e r * d z r) r := by
    intro z hz
    rw [setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi]
    have hi : IntegrableOn (fun r : ℝ => l ^ 2 * ((z - r) * Real.exp (-(l * r)))) (Ioo 0 z) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    have h1 : ∫⁻ r in Ioo 0 z, e r * d z r = ∫⁻ r in Ioo 0 z, ENNReal.ofReal (l ^ 2 * ((z - r) * Real.exp (-(l * r)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simp only [he, hd]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hi]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le, comp_eq hl hz.le]
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun r hr => ?_)
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hr.2.le) (Real.exp_pos _).le)
  have hswap : ∫⁻ z in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), g z * (Iio z).indicator (fun r => e r * d z r) r =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), g z * (Iio z).indicator (fun r => e r * d z r) r := by
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    have h1 : Measurable fun q : ℝ × ℝ => {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q => e q.2 * d q.1 q.2) q :=
      ((hem.comp measurable_snd).mul (measurable_fst.sub measurable_snd).ennreal_ofReal).indicator
        (measurableSet_lt measurable_snd measurable_fst)
    exact (hgm.comp measurable_fst).mul h1
  calc ∫⁻ z in Ioi (0 : ℝ), g z * ENNReal.ofReal (Real.exp (-(l * z)) - 1 + l * z)
      = ∫⁻ z in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), g z * (Iio z).indicator (fun r => e r * d z r) r := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
        have hm : Measurable fun r => e r * d z r := hem.mul (measurable_const.sub measurable_id).ennreal_ofReal
        rw [hexp z hz, lintegral_const_mul _ (hm.indicator measurableSet_Iio)]
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), g z * (Iio z).indicator (fun r => e r * d z r) r := hswap
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable p * l ^ 2 / (p * (p - 1)) *
          (r ^ ((2 - p) - 1) * Real.exp (-(l * r)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have h1 : ∀ z, g z * (Iio z).indicator (fun r => e r * d z r) r = (Ioi r).indicator (fun z => g z * d z r) z * e r := by
          intro z
          by_cases h : r < z
          · rw [indicator_of_mem (show r ∈ Iio z from h), indicator_of_mem (show z ∈ Ioi r from h)]
            ring
          · rw [indicator_of_notMem (show r ∉ Iio z from h), indicator_of_notMem (show z ∉ Ioi r from h), mul_zero, zero_mul]
        have hm : Measurable fun z => g z * d z r := hgm.mul (measurable_id.sub_const r).ennreal_ofReal
        simp_rw [h1]
        rw [lintegral_mul_const _ (hm.indicator measurableSet_Ioi), setLIntegral_indicator measurableSet_Ioi,
          Ioi_inter_Ioi, sup_of_le_left (le_of_lt hr), show ∫⁻ z in Ioi r, g z * d z r = _ from inner_int hc hp hr, he,
          ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (mul_nonneg hc.le hcp.le) (Real.rpow_nonneg (le_of_lt hr) _))
            (mul_nonneg (by linarith [hp.1]) (by linarith [hp.1])))]
        congr 1
        rw [show (2 - p) - 1 = 1 - p by ring]
        ring
    _ = ENNReal.ofReal (c * l ^ p) := by
        have h2p : (0 : ℝ) < 2 - p := by linarith [hp.2]
        have hG : 0 < Real.Gamma (2 - p) := Real.Gamma_pos_of_pos h2p
        have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi h2p hl
        have hpos : 0 < (1 / l) ^ (2 - p) * Real.Gamma (2 - p) := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hG
        have hi : IntegrableOn (fun r : ℝ => r ^ ((2 - p) - 1) * Real.exp (-(l * r))) (Ioi 0) := by
          by_contra h
          rw [integral_undef h] at hval
          exact hpos.ne hval
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)]
        · congr 1
          rw [integral_const_mul, hval, one_div, Real.inv_rpow hl.le, ← Real.rpow_neg hl.le]
          have h3 : l ^ 2 * l ^ (-(2 - p)) = l ^ p := by
            rw [← Real.rpow_natCast l 2, ← Real.rpow_add hl]
            congr 1
            push_cast
            ring
          have h4 : p ≠ 0 := by linarith [hp.1]
          have h5 : p - 1 ≠ 0 := by linarith [hp.1]
          rw [← h3]
          unfold cStable
          field_simp
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
          exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hc.le hcp.le) (sq_nonneg _))
            (mul_nonneg (by linarith [hp.1]) (by linarith [hp.1])))
            (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)

lemma bet_le {c p : ℝ} (hc : 0 < c) (hp : 1 < p ∧ p < 2) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    bet c p l u ≤ ENNReal.ofReal (c * l ^ p) := by
  rw [← bet_zero hc hp hl]
  exact lintegral_mono' (Measure.restrict_mono (Ioi_subset_Ioi hu) le_rfl) le_rfl

lemma tendsto_bet {c p : ℝ} (hc : 0 < c) (hp : 1 < p ∧ p < 2) {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun n => bet c p l (un n)) atTop (𝓝 (ENNReal.ofReal (c * l ^ p))) := by
  rw [← bet_zero hc hp hl]
  have hm : Monotone fun n => Ioi (un n) := fun m n h => Ioi_subset_Ioi (un_anti h)
  have hU : ⋃ n, Ioi (un n) = Ioi (0 : ℝ) := by
    refine Set.Subset.antisymm (iUnion_subset fun n => Ioi_subset_Ioi (un_pos n).le) fun z hz => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < z from hz) (show (1 / 2 : ℝ) < 1 by norm_num)
    exact mem_iUnion.2 ⟨n, hn⟩
  set f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-(l * z)) - 1 + l * z) with hf
  have h : ∀ s, MeasurableSet s → (PiSt c p).withDensity f s = ∫⁻ z in s, f z ∂PiSt c p := fun s hs => withDensity_apply _ hs
  have h1 := tendsto_measure_iUnion_atTop (μ := (PiSt c p).withDensity f) hm
  rw [hU, h _ measurableSet_Ioi] at h1
  exact h1.congr fun n => h _ measurableSet_Ioi

/-! ## The Laplace transform -/

/-- Convergence of means for nonnegative variables with bounded second moments. -/
lemma tendsto_integral_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    {Y : Ω → ℝ} {C : ℝ} (hZ : ∀ n, Measurable (Z n)) (h0 : ∀ n ω, 0 ≤ Z n ω)
    (hi : ∀ n, Integrable (fun ω => (Z n ω) ^ 2) P) (hC : ∀ n, ∫ ω, (Z n ω) ^ 2 ∂P ≤ C)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg _).trans (hC 0)
  have hY : AEStronglyMeasurable Y P := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hZ n).aestronglyMeasurable) h
  have hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω := h.mono fun ω hω => ge_of_tendsto' hω fun n => h0 n ω
  have hZi : ∀ n, Integrable (Z n) P := fun n =>
    ((memLp_two_iff_integrable_sq (hZ n).aestronglyMeasurable).2 (hi n)).integrable one_le_two
  -- the second moment of the limit
  have hF : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal C := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Z n ω ^ 2)) atTop ∂P := by
      refine lintegral_congr_ae (h.mono fun ω hω => ?_)
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq.symm
    rw [h1]
    refine (lintegral_liminf_le fun n => ((hZ n).pow_const 2).ennreal_ofReal).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hY2 : Integrable (fun ω => Y ω ^ 2) P := by
    refine ⟨hY.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω => sq_nonneg _)]
    exact hF.trans_lt ENNReal.ofReal_lt_top
  have hY2C : ∫ ω, Y ω ^ 2 ∂P ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => sq_nonneg _) (hY.pow 2)]
    exact ENNReal.toReal_le_of_le_ofReal hC0 hF
  have hYi : Integrable Y P := ((memLp_two_iff_integrable_sq hY).2 hY2).integrable one_le_two
  -- truncation
  have htr : ∀ (W : Ω → ℝ) (R : ℝ), 0 < R → Integrable W P → Integrable (fun ω => W ω ^ 2) P → (∀ᵐ ω ∂P, 0 ≤ W ω) →
      ∫ ω, W ω ^ 2 ∂P ≤ C → |∫ ω, W ω ∂P - ∫ ω, min (W ω) R ∂P| ≤ C / R := by
    intro W R hR hW hW2 hW0 hWC
    have hm : Integrable (fun ω => min (W ω) R) P := hW.inf (integrable_const R)
    rw [← integral_sub hW hm, abs_of_nonneg (integral_nonneg fun ω => sub_nonneg.2 (min_le_left _ _))]
    refine le_trans (integral_mono_ae (hW.sub hm) (hW2.div_const R) (hW0.mono fun ω hω => ?_)) ?_
    · change W ω - min (W ω) R ≤ W ω ^ 2 / R
      rw [le_div_iff₀ hR]
      rcases le_total (W ω) R with h | h
      · rw [min_eq_left h, sub_self, zero_mul]
        exact sq_nonneg _
      · rw [min_eq_right h]
        nlinarith
    · rw [integral_div]
      exact div_le_div_of_nonneg_right hWC hR.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := 3 * (C + 1) / ε with hR
  have hR0 : 0 < R := div_pos (by linarith) hε
  have hCR : C / R < ε / 3 := by
    rw [div_lt_iff₀ hR0, hR]
    have : ε / 3 * (3 * (C + 1) / ε) = C + 1 := by field_simp
    rw [this]
    linarith
  have hmin : Tendsto (fun n => ∫ ω, min (Z n ω) R ∂P) atTop (𝓝 (∫ ω, min (Y ω) R ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => R)
      (fun n => ((hZ n).min measurable_const).aestronglyMeasurable) (integrable_const _) (fun n => .of_forall fun ω => ?_)
      (h.mono fun ω hω => hω.min tendsto_const_nhds)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h0 n ω) hR0.le)]
    exact min_le_right _ _
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hmin (ε / 3) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := htr (Z n) R hR0 (hZi n) (hi n) (.of_forall fun ω => h0 n ω) (hC n)
  have h2 := htr Y R hR0 hYi hY2 hY0 hY2C
  have h3 := hn₀ n hn
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

section poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)} {c p : ℝ}

/-- `E e^{-l S_n(t)} = exp (t ∫_{z > 2^{-n}} (e^{-lz} - 1 + lz) Π(dz))`, with integrability. -/
lemma laplace_Sn (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) (n : ℕ) (t : ℝ≥0)
    {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun ω => Real.exp (-l * Sn c p (N ω) n t)) P ∧
      ∫ ω, Real.exp (-l * Sn c p (N ω) n t) ∂P = Real.exp (t * (bet c p l (un n)).toReal) := by
  have := MoT.POIA.isProbabilityMeasure hN
  set A : Set (ℝ≥0 × ℝ) := Iic t ×ˢ Ioi (un n) with hA
  have hAm : MeasurableSet A := measurableSet_Iic.prod measurableSet_Ioi
  set X : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in A, ENNReal.ofReal x.2 ∂N ω with hX
  have hXm : Measurable X := (measurable_setLInt hAm).comp hNm
  have hfin : ∀ᵐ ω ∂P, X ω ≠ ⊤ := (ae_fin hN hNm hc hp).mono fun ω h => h.1 n t
  -- the two parts of the exponent
  set al : ℝ≥0∞ := ∫⁻ z in Ioi (un n), ENNReal.ofReal (1 - Real.exp (-(l * z))) ∂PiSt c p with hal
  set m : ℝ := c * cStable p * un n ^ (1 - p) / (p - 1) with hm
  have hm0 : 0 ≤ m := div_nonneg (mul_nonneg (mul_nonneg hc.le (cStable_pos hp).le) (Real.rpow_nonneg (un_pos n).le _))
    (by linarith [hp.1])
  have hsum : al + bet c p l (un n) = ENNReal.ofReal (l * m) := by
    have h1 := tail_pow hc hp (un_pos n) 1 (by exact_mod_cast hp.1)
    simp only [pow_one, Nat.cast_one] at h1
    rw [ENNReal.ofReal_mul hl, hm, ← h1, ← lintegral_const_mul _ ENNReal.measurable_ofReal, hal, bet,
      ← lintegral_add_left (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz0 : 0 ≤ z := (un_pos n).le.trans (le_of_lt hz)
    have h2 : 0 ≤ 1 - Real.exp (-(l * z)) := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl hz0)))
    rw [← ENNReal.ofReal_add h2 (comp_nonneg _), ← ENNReal.ofReal_mul hl]
    congr 1
    ring
  have halfin : al ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsum ▸ le_self_add)
  have hbfin : bet c p l (un n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsum ▸ le_add_self)
  have hreal : al.toReal + (bet c p l (un n)).toReal = l * m := by
    rw [← ENNReal.toReal_add halfin hbfin, hsum, ENNReal.toReal_ofReal (mul_nonneg hl hm0)]
  -- the Laplace formula of the Poisson process
  set f : ℝ≥0 × ℝ → ℝ≥0∞ := A.indicator fun x => ENNReal.ofReal l * ENNReal.ofReal x.2 with hf
  have hfm : Measurable f := (measurable_size.const_mul _).indicator hAm
  have hlap := MoT.POIA.lap hN hfm
  have hL : ∀ᵐ ω ∂P, MoT.POIA.nexp (∫⁻ x, f x ∂N ω) = ENNReal.ofReal (Real.exp (-(l * (X ω).toReal))) := by
    refine hfin.mono fun ω h => ?_
    have h1 : ∫⁻ x, f x ∂N ω = ENNReal.ofReal l * X ω := by
      rw [hf, lintegral_indicator hAm, lintegral_const_mul _ measurable_size]
    rw [h1, MoT.POIA.nexp_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hl]
  have hR : ∫⁻ x, (1 - MoT.POIA.nexp (f x)) ∂IntSt c p = (t : ℝ≥0∞) * al := by
    have h1 : (fun x => 1 - MoT.POIA.nexp (f x)) =
        A.indicator fun x => ENNReal.ofReal (1 - Real.exp (-(l * x.2))) := by
      funext x
      by_cases hx : x ∈ A
      · have hz : 0 ≤ x.2 := (un_pos n).le.trans (le_of_lt hx.2)
        rw [hf, indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul hl,
          MoT.POIA.nexp_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg hl hz),
          ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
      · rw [hf, indicator_of_notMem hx, indicator_of_notMem hx, MoT.POIA.nexp_zero, tsub_self]
    have hg : Measurable fun x : ℝ≥0 × ℝ => ENNReal.ofReal (1 - Real.exp (-(l * x.2))) := by fun_prop
    rw [h1, lintegral_indicator hAm, hA, IntSt, ← Measure.prod_restrict, lintegral_prod _ hg.aemeasurable]
    simp only
    rw [lintegral_const, Measure.restrict_apply_univ, leb_Iic, mul_comm]
  rw [lintegral_congr_ae hL, hR] at hlap
  have htfin : (t : ℝ≥0∞) * al ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top halfin
  rw [MoT.POIA.nexp_of_ne_top htfin, ENNReal.toReal_mul, ENNReal.coe_toReal] at hlap
  have hgm : Measurable fun ω => Real.exp (-(l * (X ω).toReal)) := (hXm.ennreal_toReal.const_mul l).neg.exp
  have hint : Integrable (fun ω => Real.exp (-(l * (X ω).toReal))) P := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω => (Real.exp_pos _).le), hlap]
    exact ENNReal.ofReal_lt_top
  have hval : ∫ ω, Real.exp (-(l * (X ω).toReal)) ∂P = Real.exp (-((t : ℝ) * al.toReal)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => (Real.exp_pos _).le) hgm.aestronglyMeasurable, hlap,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have he : (fun ω => Real.exp (-l * Sn c p (N ω) n t)) =
      fun ω => Real.exp (-(l * (X ω).toReal)) * Real.exp (l * (t * m)) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    simp only [Sn, hX, hA, mm, hm]
    ring
  rw [he]
  refine ⟨hint.mul_const _, ?_⟩
  rw [integral_mul_const, hval, ← Real.exp_add]
  congr 1
  linear_combination (-(t : ℝ)) * hreal

/-- `E e^{-l X_t} = e^{c t l^p}`. -/
lemma laplace_Phi (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) (t : ℝ≥0)
    {l : ℝ} (hl : 0 ≤ l) : ∫ ω, Real.exp (-l * Phi c p (N ω) t) ∂P = Real.exp (c * t * l ^ p) := by
  have := MoT.POIA.isProbabilityMeasure hN
  have hZm : ∀ n, Measurable fun ω => Real.exp (-l * Sn c p (N ω) n t) := fun n =>
    (((measurable_Sn c p n t).comp hNm).const_mul _).exp
  have hsq : ∀ n, (fun ω => (Real.exp (-l * Sn c p (N ω) n t)) ^ 2) =
      fun ω => Real.exp (-(2 * l) * Sn c p (N ω) n t) := by
    intro n
    funext ω
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h2l : (0 : ℝ) ≤ 2 * l := by linarith
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => Real.exp (-l * Sn c p (N ω) n t)) atTop (𝓝 (Real.exp (-l * Phi c p (N ω) t))) := by
    refine (ae_uniform hN hNm hc hp).mono fun ω h => ?_
    exact ((h t).tendsto_at (mem_Iic.2 le_rfl)).const_mul (-l) |>.rexp
  have h1 := tendsto_integral_of_sq (C := Real.exp (t * (c * (2 * l) ^ p))) hZm (fun n ω => (Real.exp_pos _).le)
    (fun n => by rw [hsq]; exact (laplace_Sn hN hNm hc hp n t h2l).1)
    (fun n => by
      rw [hsq, (laplace_Sn hN hNm hc hp n t h2l).2]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ t.2)
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc.le (Real.rpow_nonneg h2l _))
        (bet_le hc hp h2l (un_pos n).le)) hae
  have h2 : Tendsto (fun n => ∫ ω, Real.exp (-l * Sn c p (N ω) n t) ∂P) atTop (𝓝 (Real.exp (t * (c * l ^ p)))) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (tendsto_bet hc hp hl)
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hl _))] at h3
    exact ((h3.const_mul (t : ℝ)).rexp).congr fun n => ((laplace_Sn hN hNm hc hp n t hl).2).symm
  rw [tendsto_nhds_unique h1 h2]
  congr 1
  ring

/-! ## Increments -/

/-- The sum of the sizes larger than `2^{-n}` in a time window. -/
lemma Sn_window {ν : Measure (ℝ≥0 × ℝ)} (hfin : ∀ (n : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν ≠ ⊤)
    (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    Sn c p ν n t - Sn c p ν n s =
      (∫⁻ x in Ioc s t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν).toReal - ((t - s : ℝ≥0) : ℝ) * mm c p n := by
  have h : ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν =
      (∫⁻ x in Iic s ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν) + ∫⁻ x in Ioc s t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν := by
    rw [← Iic_union_Ioc_eq_Iic hst, union_prod, lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)]
    exact Disjoint.set_prod_left (Iic_disjoint_Ioc le_rfl) _ _
  have h1 := hfin n t
  rw [h, ENNReal.add_ne_top] at h1
  unfold Sn
  rw [h, ENNReal.toReal_add h1.1 h1.2, NNReal.coe_sub hst]
  ring

lemma indep_Phi (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) :
    HasIndepIncrements (fun t ω => Phi c p (N ω) t) P := by
  intro k t ht
  set S : Fin k → Set (ℝ≥0 × ℝ) := fun i => Ioc (t i.castSucc) (t i.succ) ×ˢ univ with hS
  have hSm : ∀ i, MeasurableSet (S i) := fun i => measurableSet_Ioc.prod .univ
  have hd : Pairwise (Function.onFun Disjoint S) := by
    have key : ∀ i j : Fin k, i < j → Disjoint (S i) (S j) := fun i j hij => by
      refine disjoint_left.2 fun x hi hj => ?_
      have h1 : t i.succ ≤ t j.castSucc := ht (Fin.succ_le_castSucc_iff.2 hij)
      exact (hi.1.2.trans h1).not_gt hj.1.1
    intro i j hij
    rcases hij.lt_or_gt with h | h
    exacts [key i j h, (key j i h).symm]
  have hi := MoT.POIA.iIndepFun_restrict hN hNm.aemeasurable hSm hd
  set g : Fin k → Measure (ℝ≥0 × ℝ) → ℝ := fun i ν => limUnder atTop fun n =>
    (∫⁻ x in univ ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν).toReal - ((t i.succ - t i.castSucc : ℝ≥0) : ℝ) * mm c p n with hg
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (StronglyMeasurable.limUnder fun n =>
      (((measurable_setLInt (.prod .univ measurableSet_Ioi)).ennreal_toReal).sub_const _).stronglyMeasurable).measurable
  refine (hi.comp g hgm).congr fun i => ?_
  filter_upwards [ae_uniform hN hNm hc hp, ae_fin hN hNm hc hp] with ω hu hfin
  have h1 : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_lt_succ (i := i)).le
  have ha := (hu (t i.succ)).tendsto_at (mem_Iic.2 le_rfl)
  have hb := (hu (t i.castSucc)).tendsto_at (mem_Iic.2 le_rfl)
  have h2 : ∀ n, (∫⁻ x in univ ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂(N ω).restrict (S i)) =
      ∫⁻ x in Ioc (t i.castSucc) (t i.succ) ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂N ω := by
    intro n
    rw [Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioi), hS, prod_inter_prod, univ_inter, inter_univ]
  change g i ((N ω).restrict (S i)) = Phi c p (N ω) (t i.succ) - Phi c p (N ω) (t i.castSucc)
  refine ((ha.sub hb).congr fun n => ?_).limUnder_eq
  rw [h2, Sn_window hfin.1 n h1]

/-- The shift of the point measure in time. -/
def shiftM (s : ℝ≥0) (m : Measure (ℝ≥0 × ℝ)) : Measure (ℝ≥0 × ℝ) := (m.restrict (Ioi s ×ˢ univ)).map fun q => (q.1 - s, q.2)

lemma measurable_shift_point (s : ℝ≥0) : Measurable fun q : ℝ≥0 × ℝ => (q.1 - s, q.2) :=
  (measurable_fst.sub_const s).prodMk measurable_snd

lemma leb_shift (s : ℝ≥0) : (leb.restrict (Ioi s)).map (fun v => v - s) = leb := by
  have hsub : Measurable fun v : ℝ≥0 => v - s := measurable_id.sub_const s
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hsub hA, Measure.restrict_apply (hsub hA), leb_apply ((hsub hA).inter measurableSet_Ioi),
    leb_apply hA]
  have h : Real.toNNReal ⁻¹' ((fun v => v - s) ⁻¹' A ∩ Ioi s) ∩ Ici 0 =
      (fun x : ℝ => x - s) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ioi 0) := by
    have key : ∀ x : ℝ, (s : ℝ) < x → x.toNNReal - s = (x - s).toNNReal := fun x hx => by
      have h0 : 0 ≤ x := s.2.trans hx.le
      rw [← NNReal.coe_inj, NNReal.coe_sub ((Real.le_toNNReal_iff_coe_le h0).2 hx.le), Real.coe_toNNReal x h0,
        Real.coe_toNNReal _ (sub_nonneg.2 hx.le)]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ici]
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      have h3 : (s : ℝ) < x := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x h0] at h2
        exact h2
      exact ⟨by rwa [key x h3] at h1, sub_pos.2 h3⟩
    · rintro ⟨h1, h2⟩
      have h3 : (s : ℝ) < x := sub_pos.1 h2
      have h0 : 0 ≤ x := s.2.trans h3.le
      refine ⟨⟨by rwa [key x h3], ?_⟩, h0⟩
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x h0]
      exact h3
  rw [h]
  have h2 : (fun x : ℝ => x - s) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ioi 0) =
      (fun x : ℝ => x + -(s : ℝ)) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ioi 0) := by
    simp only [sub_eq_add_neg]
  rw [h2, measure_preimage_add_right]
  exact measure_congr (ae_eq_set_inter (ae_eq_refl _) Ioi_ae_eq_Ici)

lemma isPoisson_shiftM (hN : IsPoisson N (IntSt c p) P) (s : ℝ≥0) : IsPoisson (fun ω => shiftM s (N ω)) (IntSt c p) P := by
  have h := MoT.POIA.isPoisson_map (MoT.POIA.isPoisson_restrict hN (measurableSet_Ioi.prod .univ :
    MeasurableSet (Ioi s ×ˢ (univ : Set ℝ)))) (measurable_shift_point s)
  have he : ((IntSt c p).restrict (Ioi s ×ˢ univ)).map (fun q => (q.1 - s, q.2)) = IntSt c p := by
    have h1 : (IntSt c p).restrict (Ioi s ×ˢ univ) = (leb.restrict (Ioi s)).prod (PiSt c p) := by
      unfold IntSt
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have h2 : (fun q : ℝ≥0 × ℝ => (q.1 - s, q.2)) = Prod.map (fun v => v - s) id := rfl
    have h3 : Measurable fun v : ℝ≥0 => v - s := measurable_id.sub_const s
    rw [h1, h2]
    refine (Measure.map_prod_map _ _ h3 measurable_id).symm.trans ?_
    rw [leb_shift, Measure.map_id]
    rfl
  rwa [he] at h

lemma measurable_shiftM (s : ℝ≥0) : Measurable (shiftM s) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h : (fun m => shiftM s m A) = fun m => m ((fun q : ℝ≥0 × ℝ => (q.1 - s, q.2)) ⁻¹' A ∩ Ioi s ×ˢ univ) := by
    funext m
    rw [shiftM, Measure.map_apply (measurable_shift_point s) hA, Measure.restrict_apply (measurable_shift_point s hA)]
  rw [h]
  exact Measure.measurable_coe ((measurable_shift_point s hA).inter (measurableSet_Ioi.prod .univ))

lemma setLInt_shiftM (s u : ℝ≥0) (n : ℕ) (m : Measure (ℝ≥0 × ℝ)) :
    ∫⁻ x in Iic u ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂shiftM s m =
      ∫⁻ x in Ioc s (s + u) ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂m := by
  have h : (fun q : ℝ≥0 × ℝ => (q.1 - s, q.2)) ⁻¹' (Iic u ×ˢ Ioi (un n)) ∩ Ioi s ×ˢ univ =
      Ioc s (s + u) ×ˢ Ioi (un n) := by
    ext ⟨a, b⟩
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_univ, and_true, mem_Ioi, mem_Ioc]
    rw [tsub_le_iff_left]
    tauto
  have hm : MeasurableSet (Iic u ×ˢ Ioi (un n)) := measurableSet_Iic.prod measurableSet_Ioi
  rw [shiftM, setLIntegral_map hm measurable_size (measurable_shift_point s),
    Measure.restrict_restrict (measurable_shift_point s hm), h]

lemma stat_Phi (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) {s t : ℝ≥0}
    (hst : s ≤ t) :
    IdentDistrib (fun ω => Phi c p (N ω) t - Phi c p (N ω) s) (fun ω => Phi c p (N ω) (t - s)) P P := by
  have h := isPoisson_shiftM hN s
  have hm : Measurable fun ω => shiftM s (N ω) := (measurable_shiftM s).comp hNm
  have hi := (MoT.POIA.identDistrib h hN hm.aemeasurable hNm.aemeasurable).comp (measurable_Phi c p (t - s))
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq ?_ ?_).symm hi
  · exact ((measurable_Phi c p (t - s)).comp hm).aemeasurable
  filter_upwards [ae_uniform hN hNm hc hp, ae_fin hN hNm hc hp] with ω hu hfin
  have ha := (hu t).tendsto_at (mem_Iic.2 le_rfl)
  have hb := (hu s).tendsto_at (mem_Iic.2 le_rfl)
  change Phi c p (shiftM s (N ω)) (t - s) = Phi c p (N ω) t - Phi c p (N ω) s
  refine ((ha.sub hb).congr fun n => ?_).limUnder_eq
  rw [Sn_window hfin.1 n hst]
  unfold Sn
  rw [setLInt_shiftM, add_tsub_cancel_of_le hst]

/-! ## Regularity of the paths -/

/-- The sizes larger than `2^{-n}`, as a measure on the times. -/
def lab (ν : Measure (ℝ≥0 × ℝ)) (n : ℕ) : Measure ℝ≥0 :=
  ((ν.restrict (univ ×ˢ Ioi (un n))).withDensity fun x => ENNReal.ofReal x.2).map Prod.fst

lemma lab_apply (ν : Measure (ℝ≥0 × ℝ)) (n : ℕ) {I : Set ℝ≥0} (hI : MeasurableSet I) :
    lab ν n I = ∫⁻ x in I ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν := by
  rw [lab, Measure.map_apply measurable_fst hI, withDensity_apply _ (measurable_fst hI),
    Measure.restrict_restrict (measurable_fst hI)]
  congr 2
  ext ⟨a, b⟩
  simp

lemma Sn_lab (ν : Measure (ℝ≥0 × ℝ)) (n : ℕ) :
    (fun t => Sn c p ν n t) = fun t => (lab ν n (Iic t)).toReal - t * mm c p n := by
  funext t
  rw [lab_apply ν n measurableSet_Iic, Sn]

lemma cadlag_Sn {ν : Measure (ℝ≥0 × ℝ)} (hfin : ∀ (n : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν ≠ ⊤)
    (n : ℕ) : IsCadlag (fun t => Sn c p ν n t) := by
  have hF : ∀ t, lab ν n (Iic t) ≠ ⊤ := fun t => by
    rw [lab_apply ν n measurableSet_Iic]; exact hfin n t
  have hmono : Monotone fun t => (lab ν n (Iic t)).toReal := fun a b hab =>
    ENNReal.toReal_mono (hF b) (measure_mono (Iic_subset_Iic.2 hab))
  have hlin : Continuous fun t : ℝ≥0 => (t : ℝ) * mm c p n := by fun_prop
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h := tendsto_measure_biInter_gt (μ := lab ν n) (s := fun r : ℝ≥0 => Iic r) (a := a)
      (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ _ hij => Iic_subset_Iic.2 hij)
      ⟨a + 1, lt_add_one a, hF _⟩
    have h1 : ⋂ r > a, Iic r = Iic a := by
      ext x
      simp only [mem_iInter, mem_Iic]
      exact ⟨fun hx => le_of_forall_gt_imp_ge_of_dense hx, fun hx r hr => hx.trans hr.le⟩
    rw [h1] at h
    have h2 : ContinuousWithinAt (fun t => (lab ν n (Iic t)).toReal) (Ioi a) a :=
      (ENNReal.tendsto_toReal (hF a)).comp h
    rw [Sn_lab]
    exact h2.sub hlin.continuousWithinAt
  · rw [Sn_lab]
    exact ⟨_, (hmono.tendsto_leftLim a).sub (hlin.continuousWithinAt (s := Iio a) (x := a))⟩

/-- A function which is uniformly approximated, on every bounded set of times, by functions with right continuity and left
limits has the same property. -/
lemma cadlag_of_uniform {F : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} (hF : ∀ n, IsCadlag (F n))
    (hu : ∀ T : ℝ≥0, TendstoUniformlyOn F f atTop (Iic T)) : IsCadlag f := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 : ContinuousWithinAt f (Ioi a) a := by
      rw [Metric.continuousWithinAt_iff']
      intro ε hε
      obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 (hu (a + 1)) (ε / 3) (by positivity)).exists
      have h2 := Metric.tendsto_nhds.1 ((hF n).isRightContinuous a) (ε / 3) (by positivity)
      have h3 : ∀ᶠ x in 𝓝[>] a, x ∈ Iic (a + 1) := nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one a))
      filter_upwards [h2, h3] with x hx hx1
      have e1 := hn x hx1
      have e2 := hn a (mem_Iic.2 le_self_add)
      rw [Real.dist_eq] at e1 e2 hx ⊢
      rw [abs_lt] at e1 e2 hx ⊢
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hx.1, hx.2]
    exact h1
  · rcases eq_or_ne (𝓝[<] a) ⊥ with h0 | h0
    · exact ⟨f a, h0 ▸ tendsto_bot⟩
    have : (𝓝[<] a).NeBot := ⟨h0⟩
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 (hu a) (ε / 4) (by positivity)).exists
    obtain ⟨l, hl⟩ := (hF n).tendsto_nhdsLT a
    have h2 := Metric.tendsto_nhds.1 hl (ε / 8) (by positivity)
    have h3 : ∀ᶠ x in 𝓝[<] a, x ∈ Iic a := eventually_nhdsWithin_of_forall fun x hx => le_of_lt (α := ℝ≥0) hx
    refine ⟨f '' {x | dist (F n x) l < ε / 8 ∧ x ∈ Iic a}, image_mem_map (h2.and h3), ?_⟩
    rintro _ ⟨x, ⟨hx, hxa⟩, rfl⟩ _ ⟨y, ⟨hy, hya⟩, rfl⟩
    have e1 := hn x hxa
    have e2 := hn y hya
    rw [Real.dist_eq] at e1 e2 hx hy ⊢
    rw [abs_lt] at e1 e2 hx hy ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hx.1, hx.2, hy.1, hy.2]

lemma cadlag_Phi (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => Phi c p (N ω) t) := by
  filter_upwards [ae_uniform hN hNm hc hp, ae_fin hN hNm hc hp] with ω hu hfin
  exact cadlag_of_uniform (fun n => cadlag_Sn hfin.1 n) hu

/-- **The compensated Poisson sum is the spectrally positive strictly stable process.** -/
theorem posStable_Phi (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) :
    IsPosStable p c (fun t ω => Phi c p (N ω) t) P where
  meas t := ((measurable_Phi c p t).comp hNm).aemeasurable
  zero := by
    filter_upwards [ae_uniform hN hNm hc hp, ae_fin hN hNm hc hp] with ω hu hfin
    have h0 : ∀ n, Sn c p (N ω) n 0 = 0 := by
      intro n
      have : ∫⁻ x in Iic (0 : ℝ≥0) ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂N ω = 0 := by
        refine setLIntegral_measure_zero _ _ (measure_mono_null (fun x hx => ?_) (hfin.2 n))
        exact ⟨le_antisymm hx.1 zero_le, hx.2⟩
      simp [Sn, this]
    exact (tendsto_const_nhds.congr fun n => (h0 n).symm).limUnder_eq
  indep := indep_Phi hN hNm hc hp
  stat _ _ hst := stat_Phi hN hNm hc hp hst
  cadlag := cadlag_Phi hN hNm hc hp
  laplace t _ hl := laplace_Phi hN hNm hc hp t hl

end poisson

/-- **The stable process exists.** -/
theorem exists_posStable {p c : ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (X : ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P ∧ IsPosStable p c X P := by
  obtain ⟨Ω', m, P, N, hP, hNm, hN⟩ := MoT.POIA.exists_poisson_type (IntSt c p)
  exact ⟨Ω', m, P, fun t ω => Phi c p (N ω) t, hP, posStable_Phi hN hNm hc hp⟩

end MoT.Pf.S27_F1
