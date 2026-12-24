import InteractingSLE.Foundations.Brownian.Harmonic
import QuantumZipper.Proofs.Probability.TailTrivial
import QuantumZipper.Proofs.Thm18.G4CMeasLusin
import MoT.Sec02C8b
import MoT.Pf.S02_C0b
import MoT.Pf.S27_F1b

/-!
# 2.C9, part F: moments and end points of the gap measure

From 2.C8b (scaling and the density of the end point): `n(M² ∧ M) < ∞` for `M = sup|e|`, `1 < p < 2`, and the image of `n` under the
end point on one axis is the jump measure `PiSt c p` of a stable process, with the same `c` for both axes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.Pf.S27_F1 MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.S02C9

/-- The marks: path piece and lifetime. -/
abbrev Mk := C(ℝ≥0, ℝ × ℝ) × ℝ≥0

/-- `M = sup |e|`. -/
def supN (q : Mk) : ℝ≥0∞ := ⨆ u, ‖q.1 u‖ₑ

lemma measurable_supN : Measurable supN := by
  have : LowerSemicontinuous supN := lowerSemicontinuous_iSup fun u =>
    ((show Continuous fun q : Mk => q.1 u by fun_prop).enorm).lowerSemicontinuous
  exact this.measurable

lemma le_supN (q : Mk) (u : ℝ≥0) : ‖q.1 u‖ₑ ≤ supN q := le_iSup (fun u => ‖q.1 u‖ₑ) u

/-- The end point `J = e(ζ)`. -/
def endp (q : Mk) : ℝ × ℝ := q.1 q.2

lemma continuous_endp : Continuous endp := by unfold endp; fun_prop

lemma measurable_endp : Measurable endp := continuous_endp.measurable

/-- The intensity of a Poisson process of gaps is unique. -/
lemma gap_unique_measure {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × S)}
    [MeasurableSpace.CountablyGenerated S] {n n' : Measure S} [SigmaFinite n] [SigmaFinite n'] (h : IsPoisson N (leb.prod n) P)
    (h' : IsPoisson N (leb.prod n') P) : n = n' := by
  have hN := MoT.POIA.aemeasurable h
  refine Measure.ext fun A hA => ?_
  have key : ∀ ν : Measure S, SigmaFinite ν → IsPoisson N (leb.prod ν) P → ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P = ν A := by
    intro ν _ hν
    have hm : MeasurableSet (Ioc (0 : ℝ≥0) 1 ×ˢ A) := measurableSet_Ioc.prod hA
    have := mean_lintegral hν hN (f := (Ioc (0 : ℝ≥0) 1 ×ˢ A).indicator 1) (measurable_one.indicator hm)
    simp only [lintegral_indicator_one hm] at this
    rw [this, Measure.prod_prod, leb_Ioc]
    simp
  rw [← key n inferInstance h, ← key n' inferInstance h']

section scaling

variable {c : ℝ≥0}

lemma scaleMark_eq (c : ℝ≥0) (q : Mk) :
    scaleMark c q = ((c : ℝ) • q.1.comp ⟨fun t : ℝ≥0 => t / c ^ 2, by fun_prop⟩, c ^ 2 * q.2) := by
  have h : Continuous fun t : ℝ≥0 => (c : ℝ) • q.1 (t / c ^ 2) := by fun_prop
  refine Prod.ext ?_ rfl
  simp only [scaleMark, toC, dite_eq_left h]
  rfl

lemma measurable_scaleMark (c : ℝ≥0) : Measurable (scaleMark c) := by
  have : Continuous (scaleMark c) := by
    rw [funext (scaleMark_eq c)]
    exact (((ContinuousMap.continuous_precomp (⟨fun t : ℝ≥0 => t / c ^ 2, by fun_prop⟩ : C(ℝ≥0, ℝ≥0))).comp
      continuous_fst).const_smul (c : ℝ)).prodMk (continuous_const.mul continuous_snd)
  exact this.measurable

lemma supN_scale (hc : 0 < c) (q : Mk) : supN (scaleMark c q) = c * supN q := by
  have h1 : Function.Surjective fun t : ℝ≥0 => t / c ^ 2 := fun s =>
    ⟨s * c ^ 2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hc.ne')⟩
  rw [supN, scaleMark_eq, supN, ENNReal.mul_iSup, ← h1.iSup_comp (g := fun s => (c : ℝ≥0∞) * ‖q.1 s‖ₑ)]
  refine iSup_congr fun t => ?_
  simp only [ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, enorm_smul]
  congr 1
  simp

end scaling

variable {σ ρ : ℝ} {n : Measure Mk}

lemma tail_supN (h : IsGapMeasure σ ρ n) {r : ℝ} (hr : 0 < r) :
    n {q | ENNReal.ofReal r < supN q} = ENNReal.ofReal (r ^ (-expo ρ)) * n {q | 1 < supN q} := by
  set c : ℝ≥0 := ⟨r, hr.le⟩ with hc
  have hc0 : 0 < c := hr
  have h1 := congrArg (fun μ : Measure Mk => μ {q | ENNReal.ofReal r < supN q}) (h.scale c hc0)
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.map_apply (measurable_scaleMark c) (measurableSet_lt measurable_const measurable_supN)] at h1
  have h2 : scaleMark c ⁻¹' {q | ENNReal.ofReal r < supN q} = {q | 1 < supN q} := by
    ext q
    have e : ENNReal.ofReal r = (c : ℝ≥0∞) := by rw [ENNReal.ofReal, hc]; congr 1; exact Real.toNNReal_of_nonneg hr.le
    simp only [mem_preimage, mem_ofPred_eq, supN_scale hc0, e]
    have := ENNReal.mul_lt_mul_iff_right (a := (c : ℝ≥0∞)) (b := 1) (c := supN q) (ENNReal.coe_ne_zero.2 hc0.ne') ENNReal.coe_ne_top
    rwa [mul_one] at this
  rw [h2, show ((c : ℝ≥0) : ℝ) = r from rfl] at h1
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]

theorem moment_supN (h : IsGapMeasure σ ρ n) (hp : 1 < expo ρ ∧ expo ρ < 2) (hfin : n {q | 1 < supN q} < ⊤) :
    ∫⁻ q, min (supN q ^ 2) (supN q) ∂n < ⊤ := by
  set p := expo ρ with hpd
  set C := n {q | 1 < supN q} with hC
  have htop : ∀ᵐ q ∂n, supN q < ⊤ := by
    rw [ae_iff]
    refine le_antisymm ?_ zero_le
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (-p)) * C) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (b := C) (ENNReal.tendsto_ofReal (tendsto_rpow_neg_atTop (by linarith : 0 < p)))
        (Or.inr hfin.ne)
      simpa using this
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← tail_supN h hr]
    refine measure_mono fun q hq => ?_
    have : supN q = ⊤ := not_lt_top_iff.1 hq
    simp [this]
  set f : Mk → ℝ := fun q => (min (supN q ^ 2) (supN q)).toReal with hf
  have hfm : Measurable f := ((measurable_supN.pow_const 2).min measurable_supN).ennreal_toReal
  have e1 : ∫⁻ q, min (supN q ^ 2) (supN q) ∂n = ∫⁻ q, ENNReal.ofReal (f q) ∂n := by
    refine lintegral_congr_ae (htop.mono fun q hq => ?_)
    exact (ENNReal.ofReal_toReal (min_lt_of_right_lt hq).ne).symm
  have b1 : ∀ t : ℝ, 0 < t → n {q | t < f q} ≤ ENNReal.ofReal (t ^ (-p / 2)) * C := fun t ht => by
    have := tail_supN h (Real.sqrt_pos.2 ht)
    rw [← hpd, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, show 1 / 2 * -p = -p / 2 by ring, ← Real.sqrt_eq_rpow] at this
    rw [← this]
    refine measure_mono fun q hq => ?_
    have h2 : ENNReal.ofReal t < supN q ^ 2 := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top |>.2
      (by rwa [ENNReal.toReal_ofReal ht.le])).trans_le (ENNReal.ofReal_toReal_le.trans (min_le_left _ _))
    refine not_le.1 fun hle => not_le.2 h2 ((pow_le_pow_left' hle 2).trans ?_)
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ht.le]
  have b2 : ∀ t : ℝ, 0 < t → n {q | t < f q} ≤ ENNReal.ofReal (t ^ (-p)) * C := fun t ht => by
    rw [← tail_supN h ht]
    refine measure_mono fun q hq => ?_
    exact (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top |>.2
      (by rwa [ENNReal.toReal_ofReal ht.le])).trans_le (ENNReal.ofReal_toReal_le.trans (min_le_right _ _))
  rw [e1, lintegral_eq_lintegral_meas_lt n (Eventually.of_forall fun q => ENNReal.toReal_nonneg) hfm.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · have i1 : IntegrableOn (fun t : ℝ => t ^ (-p / 2)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith [hp.2])
    refine (setLIntegral_mono (by fun_prop) fun t ht => b1 t ht.1).trans_lt ?_
    rw [lintegral_mul_const _ (by fun_prop)]
    refine ENNReal.mul_lt_top ?_ hfin
    exact (lintegral_mono fun t => Real.ofReal_le_enorm _).trans_lt i1.2
  · have i2 : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith [hp.1]) one_pos
    refine (setLIntegral_mono (by fun_prop) fun t ht => b2 t (one_pos.trans ht)).trans_lt ?_
    rw [lintegral_mul_const _ (by fun_prop)]
    refine ENNReal.mul_lt_top ?_ hfin
    exact (lintegral_mono fun t => Real.ofReal_le_enorm _).trans_lt i2.2

/-- The marks whose end point is on the open axis `b`. -/
def Ax (b : Bool) : Set Mk := {q | 0 < cr b (endp q) ∧ cr (!b) (endp q) = 0}

lemma measurableSet_Ax (b : Bool) : MeasurableSet (Ax b) :=
  (measurableSet_lt measurable_const ((cr b).measurable.comp measurable_endp)).inter
    (((cr (!b)).measurable.comp measurable_endp) (measurableSet_singleton 0))

/-- The end points on each axis have the jump measure of a stable process, with one constant. -/
theorem exists_exit (h : IsGapMeasure σ ρ n) (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hp : 1 < expo ρ ∧ expo ρ < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ b, (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ) := by
  obtain ⟨H, hH, hex⟩ := h.exit
  set p := expo ρ with hpd
  set κ := ‖whiten σ ρ (1, 0)‖ with hκ
  have hsn := sin_angle_pos hρ
  have hκ0 : 0 < κ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have := congrArg Complex.re h0
    rw [whiten_re, Complex.zero_re] at this
    simp only [zero_mul, add_zero] at this
    exact (div_pos one_pos (mul_pos hσ hsn)).ne' this
  have hx1 : ∀ x : ℝ, 0 < x → ‖whiten σ ρ (x, 0)‖ = x * κ := fun x hx => by
    have : whiten σ ρ (x, 0) = (x : ℂ) * whiten σ ρ (1, 0) := by
      apply Complex.ext <;> simp [whiten, div_eq_mul_inv]
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hcs := cStable_pos hp
  set c := H * (p / Real.pi) * κ ^ (-p) / cStable p with hc
  have hc0 : 0 < c := by have := Real.pi_pos; have := hp.1; positivity
  have hdens : ∀ x : ℝ, 0 < x → H * exitVertex p (x * κ) * κ = c * cStable p * x ^ (-1 - p) := fun x hx => by
    rw [exitVertex, Real.mul_rpow hx.le hκ0.le, hc, div_mul_cancel₀ _ hcs.ne', show (-p - 1 : ℝ) = -1 - p by ring,
      show κ ^ (-1 - p) = κ ^ (-p) * κ⁻¹ by rw [← Real.rpow_neg_one κ, ← Real.rpow_add hκ0]; congr 1; ring]
    field_simp
  refine ⟨c, hc0, fun b => Measure.ext fun A hA => ?_⟩
  have hm : Measurable fun q => cr b (endp q) := (cr b).measurable.comp measurable_endp
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), PiSt, withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hA' : MeasurableSet (A ∩ Ioi 0) := hA.inter measurableSet_Ioi
  obtain ⟨e1, e2⟩ := hex (A ∩ Ioi 0) hA' inter_subset_right
  cases b
  · refine Eq.trans (congrArg n ?_) (e2.trans (setLIntegral_congr_fun hA' fun x hx => ?_))
    · ext q
      simp only [Ax, cr, endp, mem_inter_iff, mem_preimage, mem_ofPred_eq, Bool.cond_false, Bool.not_false, Bool.cond_true, mem_Ioi,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      tauto
    · rw [← norm_whiten_axes σ ρ x hρ, ← norm_whiten_axes σ ρ 1 hρ, hx1 x hx.2, hdens x hx.2]
  · refine Eq.trans (congrArg n ?_) (e1.trans (setLIntegral_congr_fun hA' fun x hx => ?_))
    · ext q
      simp only [Ax, cr, endp, mem_inter_iff, mem_preimage, mem_ofPred_eq, Bool.cond_false, Bool.not_true, Bool.cond_true, mem_Ioi,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      tauto
    · rw [hx1 x hx.2, hdens x hx.2]

end MoT.S02C9
