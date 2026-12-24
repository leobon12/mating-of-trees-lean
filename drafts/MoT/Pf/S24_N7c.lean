import MoT.Pf.S24_N7b
import QuantumZipper.Proofs.Probability.BMLLN

/-!
# 24.N7: the lifted measure is the integral of the shifted bead paths

The one input is `N7Split`: two independent copies of `R^{2,a}`, glued at an `Exp(a)` maximum, form a Brownian motion of variance
rate two with drift `-a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N7

/-! ## The input -/

/-- A function as a path on `[0, oo)`; junk: the zero path. -/
def toH (f : ℝ≥0 → ℝ) : HalfPath := if h : Continuous f then ⟨f, h⟩ else 0

/-- The last time at which `R^{2,a}` has the value `m`. -/
def lastAt (v d : ℝ) (b : Fin 3 → HalfPath) (m : ℝ) : ℝ≥0 := sSup {s | condPos v d b s = m}

/-- The glued path. -/
def splitPath (a : ℝ) (q : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ) : HalfPath :=
  toH fun t => if t ≤ lastAt 2 a q.1.1 q.2 then q.2 - condPos 2 a q.1.1 (lastAt 2 a q.1.1 q.2 - t)
    else q.2 - condPos 2 a q.1.2 (t - lastAt 2 a q.1.1 q.2)

/-- `t ↦ √2 w t - a t`. -/
def driftW (a : ℝ) (w : HalfPath) : HalfPath := ⟨fun t => √2 * w t - a * t, by fun_prop⟩

def pi3 : Measure (Fin 3 → HalfPath) := Measure.pi fun _ => wiener

def splitLaw (a : ℝ) : Measure (((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ) :=
  (pi3.prod pi3).prod ((maxInt 2 a).restrict (Ici 0))

def N7Split (a : ℝ) : Prop :=
  (∀ᵐ b ∂pi3, ∀ s : ℝ≥0, 0 < s → 0 < condPos 2 a b s) ∧ IdentDistrib (splitPath a) (driftW a) (splitLaw a) wiener

/-- The radial path of a bead, maximum chart. -/
def beadRad (a : ℝ) : Measure C(ℝ, ℝ) :=
  (twoSided.prod (maxInt 2 a)).map fun q => toR fun x => q.2 + hat 2 a q.1 x

instance : IsProbabilityMeasure pi3 := by unfold pi3; infer_instance

/-! ## Exponential integrals -/

theorem integrableOn_exp {a : ℝ} (ha : 0 < a) : IntegrableOn (fun m => a * Real.exp (-a * m)) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (exp_neg_integrableOn_Ioi 0 ha).const_mul a

theorem exp_Ici {a : ℝ} (ha : 0 < a) : ∫⁻ m in Ici (0 : ℝ), ENNReal.ofReal (a * Real.exp (-a * m)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp ha) (ae_of_all _ fun m => by positivity),
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith : -a < 0)]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div_cancel ha.ne', ENNReal.ofReal_one]

theorem exp_Ico {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    ∫⁻ m in Ico (0 : ℝ) x, ENNReal.ofReal (a * Real.exp (-a * m)) = ENNReal.ofReal (1 - Real.exp (-a * x)) := by
  have hi : IntegrableOn (fun m => a * Real.exp (-a * m)) (Ico 0 x) := (integrableOn_exp ha).mono_set Ico_subset_Ici_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun m => by positivity),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  have hd (m : ℝ) : HasDerivAt (fun m => -Real.exp (-a * m)) (a * Real.exp (-a * m)) m := by
    have := (((hasDerivAt_id m).const_mul (-a)).exp).neg
    simp only [id_eq, mul_one] at this
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun m _ => hd m)
    ((by fun_prop : Continuous fun m => a * Real.exp (-a * m)).intervalIntegrable _ _)]
  congr 1
  rw [mul_zero, Real.exp_zero]
  ring

theorem exp_abs : ∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (-|v|)) = 2 := by
  have h1 : ∫⁻ v in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-|v|)) = 1 := by
    have e : ∫⁻ v in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-|v|)) = ∫⁻ v in Iic (0 : ℝ), ENNReal.ofReal (Real.exp v) :=
      setLIntegral_congr_fun measurableSet_Iic fun v (hv : v ≤ 0) => by simp only [abs_of_nonpos hv, neg_neg]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic 0) (ae_of_all _ fun v => (Real.exp_pos v).le),
      integral_exp_Iic_zero, ENNReal.ofReal_one]
  have h2 : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-|v|)) = 1 := by
    have e : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-|v|)) =
        ∫⁻ v in Ici (0 : ℝ), ENNReal.ofReal (1 * Real.exp (-1 * v)) := by
      rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
      exact setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => by
        simp only [abs_of_pos hv, one_mul, neg_one_mul]
    rw [e, exp_Ici one_pos]
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := (0 : ℝ))), compl_Iic, h1, h2, one_add_one_eq_two]

/-! ## The path `R^{2,a}` -/

/-- What is used of the three motions behind `R^{2,a}`. -/
structure Gd (a : ℝ) (b : Fin 3 → HalfPath) : Prop where
  zero : ∀ i, b i 0 = 0
  lln : ∀ i, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * b i t) atTop (𝓝 0)
  pos : ∀ s : ℝ≥0, 0 < s → 0 < condPos 2 a b s

def cp (a : ℝ) (b : Fin 3 → HalfPath) : HalfPath := ⟨fun t => condPos 2 a b t, continuous_condPos 2 a b⟩

theorem cp_apply (a : ℝ) (b : Fin 3 → HalfPath) (t : ℝ≥0) : cp a b t = condPos 2 a b t := rfl

theorem meas_cp_t (a : ℝ) (t : ℝ≥0) : Measurable fun b => condPos 2 a b t :=
  (measurable_condPos 2 a).comp (measurable_id.prodMk measurable_const)

theorem meas_cp (a : ℝ) : Measurable (cp a) := by
  rw [ContinuousMap.measurable_iff_eval]
  exact fun t => meas_cp_t a t

variable {a : ℝ} {b b1 b2 : Fin 3 → HalfPath}

theorem cp_zero (h : ∀ i, b i 0 = 0) : condPos 2 a b 0 = 0 := by
  simp [condPos, h 0, h 1, h 2]

theorem cp_close (ha : 0 < a) (b : Fin 3 → HalfPath) (s : ℝ≥0) :
    |condPos 2 a b s - a * s| ≤ √2 * (|b 0 s| + |b 1 s| + |b 2 s|) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt h2
  have has : 0 ≤ a * s := mul_nonneg ha.le s.coe_nonneg
  have e0 : |√2 * b 0 s| = √2 * |b 0 s| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have up : condPos 2 a b s ≤ |√2 * b 0 s + a * s| + √2 * |b 1 s| + √2 * |b 2 s| := by
    unfold condPos
    rw [Real.sqrt_le_left (by positivity)]
    have p0 : 0 ≤ |√2 * b 0 s + a * s| := abs_nonneg _
    have p1 : 0 ≤ √2 * |b 1 s| := by positivity
    have p2 : 0 ≤ √2 * |b 2 s| := by positivity
    have q0 : |√2 * b 0 s + a * s| ^ 2 = (√2 * b 0 s + a * s) ^ 2 := sq_abs _
    have q1 : (√2 * |b 1 s|) ^ 2 = 2 * b 1 s ^ 2 := by rw [mul_pow, hs, sq_abs]
    have q2 : (√2 * |b 2 s|) ^ 2 = 2 * b 2 s ^ 2 := by rw [mul_pow, hs, sq_abs]
    nlinarith [mul_nonneg p0 p1, mul_nonneg p0 p2, mul_nonneg p1 p2]
  have low : |√2 * b 0 s + a * s| ≤ condPos 2 a b s := by
    unfold condPos
    refine Real.abs_le_sqrt ?_
    nlinarith [sq_nonneg (b 1 s), sq_nonneg (b 2 s)]
  have t1 : |√2 * b 0 s + a * s| ≤ √2 * |b 0 s| + a * s := by
    refine (abs_add_le _ _).trans ?_
    rw [e0, abs_of_nonneg has]
  have t2 : a * s - √2 * |b 0 s| ≤ |√2 * b 0 s + a * s| := by
    refine le_trans ?_ (le_abs_self _)
    have := neg_abs_le (√2 * b 0 s)
    rw [e0] at this
    linarith
  have p1 : 0 ≤ √2 * |b 1 s| := by positivity
  have p2 : 0 ≤ √2 * |b 2 s| := by positivity
  rw [abs_le, mul_add, mul_add]
  constructor <;> linarith

theorem cp_ratio (ha : 0 < a) (hb : Gd a b) : Tendsto (fun s : ℝ≥0 => condPos 2 a b s / s) atTop (𝓝 a) := by
  have h0 : Tendsto (fun s : ℝ≥0 => √2 * (|(s : ℝ)⁻¹ * b 0 s| + |(s : ℝ)⁻¹ * b 1 s| + |(s : ℝ)⁻¹ * b 2 s|))
      atTop (𝓝 0) := by
    have := ((((hb.lln 0).abs.add (hb.lln 1).abs).add (hb.lln 2).abs).const_mul (√2))
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have e : condPos 2 a b s / s - a = (s : ℝ)⁻¹ * (condPos 2 a b s - a * s) := by
    field_simp
  rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (inv_pos.2 hs')]
  refine (mul_le_mul_of_nonneg_left (cp_close ha b s) (inv_nonneg.2 hs'.le)).trans (le_of_eq ?_)
  simp only [abs_mul, abs_of_pos (inv_pos.2 hs')]
  ring

theorem cp_top (ha : 0 < a) (hb : Gd a b) : Tendsto (fun s : ℝ≥0 => condPos 2 a b s) atTop atTop := by
  have hc : Tendsto (fun s : ℝ≥0 => (s : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  refine tendsto_atTop_mono' atTop ?_ (hc.const_mul_atTop (half_pos ha))
  filter_upwards [(cp_ratio ha hb).eventually_const_lt (half_lt_self ha), eventually_gt_atTop 0] with s h hs
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  exact ((lt_div_iff₀ hs').1 h).le

/-- The level set of `m ≥ 0` has a largest element. -/
theorem lastAt_spec (ha : 0 < a) (hb : Gd a b) {m : ℝ} (hm : 0 ≤ m) :
    condPos 2 a b (lastAt 2 a b m) = m ∧ ∀ s, condPos 2 a b s = m → s ≤ lastAt 2 a b m := by
  have hc : Continuous (condPos 2 a b) := continuous_condPos 2 a b
  have hne : {s | condPos 2 a b s = m}.Nonempty := by
    obtain ⟨s, hs⟩ := ((cp_top ha hb).eventually_ge_atTop m).exists
    have := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ s) hc.continuousOn
    rw [cp_zero hb.zero] at this
    obtain ⟨t, _, ht⟩ := this ⟨hm, hs⟩
    exact ⟨t, ht⟩
  have hbd : BddAbove {s | condPos 2 a b s = m} := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((cp_top ha hb).eventually_gt_atTop m)
    refine ⟨N, fun s hs => ?_⟩
    by_contra h
    exact absurd (hN s (le_of_lt (not_le.1 h))) (by rw [show condPos 2 a b s = m from hs]; exact lt_irrefl m)
  exact ⟨(isClosed_eq hc continuous_const).csSup_mem hne hbd, fun s hs => le_csSup hbd hs⟩

/-- The least value from time `c` on, over a countable set of times. -/
def futInf (a : ℝ) (b : Fin 3 → HalfPath) (c : ℝ≥0) : ℝ := ⨅ q : ℚ, condPos 2 a b (c + Real.toNNReal q)

theorem meas_futInf (a : ℝ) (c : ℝ≥0) : Measurable fun b => futInf a b c :=
  Measurable.iInf fun _ => meas_cp_t a _

theorem futInf_nonneg (a : ℝ) (b : Fin 3 → HalfPath) (c : ℝ≥0) : 0 ≤ futInf a b c :=
  le_ciInf fun _ => condPos_nonneg _ _ _ _

theorem futInf_bdd (a : ℝ) (b : Fin 3 → HalfPath) (c : ℝ≥0) :
    BddBelow (range fun q : ℚ => condPos 2 a b (c + Real.toNNReal q)) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact condPos_nonneg _ _ _ _⟩

theorem futInf_le (a : ℝ) (b : Fin 3 → HalfPath) {c s : ℝ≥0} (h : c ≤ s) : futInf a b c ≤ condPos 2 a b s := by
  have hd : DenseRange fun q : ℚ => Real.toNNReal q :=
    DenseRange.comp (g := Real.toNNReal) (f := fun q : ℚ => (q : ℝ))
      (Function.Surjective.denseRange fun x => ⟨x, Real.toNNReal_coe⟩) Rat.denseRange_cast continuous_real_toNNReal
  have hcl : IsClosed {t : ℝ≥0 | futInf a b c ≤ condPos 2 a b (c + t)} :=
    isClosed_le continuous_const ((continuous_condPos 2 a b).comp (by fun_prop))
  have : ∀ t : ℝ≥0, futInf a b c ≤ condPos 2 a b (c + t) := fun t =>
    hd.induction_on t hcl fun q => ciInf_le (futInf_bdd a b c) q
  have h' := this (s - c)
  rwa [add_tsub_cancel_of_le h] at h'

theorem futInf_attained (ha : 0 < a) (hb : Gd a b) (c : ℝ≥0) : ∃ s, c ≤ s ∧ condPos 2 a b s = futInf a b c := by
  have hc : Continuous (condPos 2 a b) := continuous_condPos 2 a b
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((cp_top ha hb).eventually_ge_atTop (condPos 2 a b c))
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_left c N)) hc.continuousOn
  refine ⟨s, hs.1, le_antisymm (le_ciInf fun q => ?_) (futInf_le a b hs.1)⟩
  have hcq : c ≤ c + Real.toNNReal q := le_self_add
  by_cases h : c + Real.toNNReal q ≤ max c N
  · exact hmin ⟨hcq, h⟩
  · have h1 : condPos 2 a b s ≤ condPos 2 a b c := hmin ⟨le_rfl, le_max_left _ _⟩
    exact h1.trans (hN _ ((le_max_right c N).trans (le_of_lt (not_le.1 h))))

theorem le_lastAt_iff (ha : 0 < a) (hb : Gd a b) {m : ℝ} (hm : 0 ≤ m) (c : ℝ≥0) :
    c ≤ lastAt 2 a b m ↔ futInf a b c ≤ m := by
  obtain ⟨h1, h2⟩ := lastAt_spec ha hb hm
  constructor
  · intro h
    exact (futInf_le a b h).trans h1.le
  · intro h
    obtain ⟨s, hcs, hs⟩ := futInf_attained ha hb c
    obtain ⟨t, ht⟩ := ((cp_top ha hb).eventually_ge_atTop m |>.and (eventually_ge_atTop s)).exists
    have := intermediate_value_Icc ht.2 (continuous_condPos 2 a b).continuousOn
    obtain ⟨u, hu, hum⟩ := this ⟨hs.le.trans h, ht.1⟩
    exact (hcs.trans hu.1).trans (h2 u hum)

theorem futInf_ratio (ha : 0 < a) (hb : Gd a b) : Tendsto (fun c : ℝ≥0 => futInf a b c / c) atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨l', h1, h2⟩ := exists_between hl
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((cp_ratio ha hb).eventually_const_lt h2 |>.and (eventually_gt_atTop 0))
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with c hc hc0
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
    obtain ⟨s, hcs, hs⟩ := futInf_attained ha hb c
    obtain ⟨hr, hs0⟩ := hN s (hc.trans hcs)
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
    have hcs' : (c : ℝ) ≤ s := by exact_mod_cast hcs
    rw [lt_div_iff₀ hc', ← hs]
    have h3 : l' * s < condPos 2 a b s := (lt_div_iff₀ hs').1 hr
    rcases le_or_gt 0 l' with h | h
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 hc') ((mul_le_mul_of_nonneg_left hcs' h).trans h3.le)
    · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (h1.trans h) hc') (condPos_nonneg _ _ _ _)
  · filter_upwards [(cp_ratio ha hb).eventually_lt_const hu, eventually_gt_atTop 0] with c hc hc0
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (futInf_le a b le_rfl) c.coe_nonneg) hc

/-! ## The glued path and the bead -/

theorem split_apply (ha : 0 < a) (h1 : Gd a b1) (h2 : Gd a b2) {m : ℝ} (hm : 0 ≤ m) (t : ℝ≥0) :
    splitPath a ((b1, b2), m) t = if t ≤ lastAt 2 a b1 m then m - condPos 2 a b1 (lastAt 2 a b1 m - t)
      else m - condPos 2 a b2 (t - lastAt 2 a b1 m) := by
  have hc : Continuous fun t : ℝ≥0 => if t ≤ lastAt 2 a b1 m then m - condPos 2 a b1 (lastAt 2 a b1 m - t)
      else m - condPos 2 a b2 (t - lastAt 2 a b1 m) := by
    refine Continuous.if_le (continuous_const.sub ((continuous_condPos 2 a b1).comp (by fun_prop)))
      (continuous_const.sub ((continuous_condPos 2 a b2).comp (by fun_prop))) continuous_id continuous_const ?_
    intro x hx
    simp only [show x = lastAt 2 a b1 m from hx, tsub_self, cp_zero h1.zero, cp_zero h2.zero]
  unfold splitPath toH
  rw [dif_pos hc]
  rfl

theorem split_zero (ha : 0 < a) (h1 : Gd a b1) (h2 : Gd a b2) {m : ℝ} (hm : 0 ≤ m) :
    splitPath a ((b1, b2), m) 0 = 0 := by
  rw [split_apply ha h1 h2 hm, if_pos (zero_le : (0 : ℝ≥0) ≤ _), tsub_zero, (lastAt_spec ha h1 hm).1, sub_self]

theorem split_le (ha : 0 < a) (h1 : Gd a b1) (h2 : Gd a b2) {m : ℝ} (hm : 0 ≤ m) (t : ℝ≥0) :
    splitPath a ((b1, b2), m) t ≤ m := by
  rw [split_apply ha h1 h2 hm]
  split_ifs <;> simp [condPos_nonneg]

theorem split_lt (ha : 0 < a) (h1 : Gd a b1) (h2 : Gd a b2) {m : ℝ} (hm : 0 ≤ m) {t : ℝ≥0}
    (ht : t < lastAt 2 a b1 m) : splitPath a ((b1, b2), m) t < m := by
  rw [split_apply ha h1 h2 hm, if_pos ht.le]
  have := h1.pos _ (tsub_pos_of_lt ht)
  linarith

theorem split_at (ha : 0 < a) (h1 : Gd a b1) (h2 : Gd a b2) {m : ℝ} (hm : 0 ≤ m) :
    splitPath a ((b1, b2), m) (lastAt 2 a b1 m) = m := by
  rw [split_apply ha h1 h2 hm, if_pos le_rfl, tsub_self, cp_zero h1.zero, sub_zero]

theorem split_bot (ha : 0 < a) (h1 : Gd a b1) (h2 : Gd a b2) {m : ℝ} (hm : 0 ≤ m) :
    Tendsto (fun t => splitPath a ((b1, b2), m) t) atTop atBot := by
  set L := lastAt 2 a b1 m with hL
  have hsub : Tendsto (fun t : ℝ≥0 => t - L) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun c => ⟨c + L, fun t ht => ?_⟩
    exact le_tsub_of_add_le_right ht
  have h3 : Tendsto (fun t : ℝ≥0 => m - condPos 2 a b2 (t - L)) atTop atBot :=
    tendsto_atBot_add_const_left _ m (tendsto_neg_atTop_atBot.comp ((cp_top ha h2).comp hsub))
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop L] with t ht
  rw [split_apply ha h1 h2 hm, if_neg (not_le.2 ht)]

/-- The path which is `u + f` to the right of zero and `u + g` to the left. -/
def lift (u : ℝ) (f g : HalfPath) : C(ℝ, ℝ) := ContinuousMap.const ℝ u + gc (f, g)

theorem meas_lift : Measurable fun p : ℝ × HalfPath × HalfPath => lift p.1 p.2.1 p.2.2 := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  exact measurable_fst.add (((continuous_eval_const x).measurable.comp meas_gc).comp measurable_snd)

theorem lift_right {u : ℝ} {f g : HalfPath} (h : f 0 = g 0) {x : ℝ} (hx : 0 ≤ x) : lift u f g x = u + f x.toNNReal := by
  change u + gc (f, g) x = _
  rw [gc_apply (z := (f, g)) h]
  unfold val
  rw [if_pos hx]

theorem lift_left {u : ℝ} {f g : HalfPath} (h : f 0 = g 0) {x : ℝ} (hx : x ≤ 0) : lift u f g x = u + g (-x).toNNReal := by
  change u + gc (f, g) x = _
  rw [gc_apply (z := (f, g)) h]
  unfold val
  split_ifs with h0
  · have : x = 0 := le_antisymm hx h0
    subst this
    simp only [neg_zero, Real.toNNReal_zero]
    rw [h]
  · rfl

def bead (a : ℝ) (v : ℝ) (b1 b2 : Fin 3 → HalfPath) : C(ℝ, ℝ) := lift v (-cp a b2) (-cp a b1)

theorem meas_bead (a : ℝ) : Measurable fun p : ℝ × (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => bead a p.1 p.2.1 p.2.2 := by
  have hn : Measurable fun b : Fin 3 → HalfPath => -cp a b := by
    rw [ContinuousMap.measurable_iff_eval]
    exact fun t => (meas_cp_t a t).neg
  exact meas_lift.comp (measurable_fst.prodMk
    ((hn.comp (measurable_snd.comp measurable_snd)).prodMk (hn.comp (measurable_fst.comp measurable_snd))))

theorem neg_cp_zero (h1 : Gd a b1) (h2 : Gd a b2) : (-cp a b2) 0 = (-cp a b1) 0 := by
  change -condPos 2 a b2 0 = -condPos 2 a b1 0
  rw [cp_zero h1.zero, cp_zero h2.zero]

theorem bead_right (h1 : Gd a b1) (h2 : Gd a b2) (v : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    bead a v b1 b2 x = v - condPos 2 a b2 x.toNNReal := by
  unfold bead
  rw [lift_right (neg_cp_zero h1 h2) hx, ContinuousMap.neg_apply, cp_apply, ← sub_eq_add_neg]

theorem bead_left (h1 : Gd a b1) (h2 : Gd a b2) (v : ℝ) {x : ℝ} (hx : x ≤ 0) :
    bead a v b1 b2 x = v - condPos 2 a b1 (-x).toNNReal := by
  unfold bead
  rw [lift_left (neg_cp_zero h1 h2) hx, ContinuousMap.neg_apply, cp_apply, ← sub_eq_add_neg]

theorem bead_zero (h1 : Gd a b1) (h2 : Gd a b2) (v : ℝ) : bead a v b1 b2 0 = v := by
  rw [bead_right h1 h2 v le_rfl, Real.toNNReal_zero, cp_zero h2.zero, sub_zero]

/-! ## The two glued paths around the value `u` -/

/-- What is used of one sample of `splitLaw`. -/
def GQ (a : ℝ) (q : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ) : Prop := (Gd a q.1.1 ∧ Gd a q.1.2) ∧ 0 ≤ q.2

variable {q q' : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ}

theorem glue_zero (ha : 0 < a) (hq : GQ a q) (hq' : GQ a q') : splitPath a q 0 = splitPath a q' 0 := by
  obtain ⟨⟨b1, b2⟩, m⟩ := q
  obtain ⟨⟨b3, b4⟩, k⟩ := q'
  rw [split_zero ha hq.1.1 hq.1.2 hq.2, split_zero ha hq'.1.1 hq'.1.2 hq'.2]

theorem glue_good (ha : 0 < a) (hq : GQ a q) (hq' : GQ a q') (u : ℝ) :
    lift u (splitPath a q) (splitPath a q') ∈ goodR := by
  have h0 := glue_zero ha hq hq'
  obtain ⟨⟨b1, b2⟩, m⟩ := q
  obtain ⟨⟨b3, b4⟩, k⟩ := q'
  rw [mem_goodR_iff]
  have hr : Tendsto (fun x : ℝ => x.toNNReal) atTop atTop :=
    tendsto_atTop_atTop.2 fun c => ⟨c, fun x hx => by
      rw [← Real.toNNReal_coe (r := c)]; exact Real.toNNReal_le_toNNReal hx⟩
  constructor
  · have h := tendsto_atBot_add_const_left atTop u ((split_bot ha hq.1.1 hq.1.2 hq.2).comp hr)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact (lift_right h0 hx).symm
  · have h := tendsto_atBot_add_const_left atBot u
      ((split_bot ha hq'.1.1 hq'.1.2 hq'.2).comp (hr.comp tendsto_neg_atBot_atTop))
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot 0] with x hx
    exact (lift_left h0 hx).symm

theorem argm_glue_lt (ha : 0 < a) (hq : GQ a q) (hq' : GQ a q') (u : ℝ) (h : q'.2 < q.2) :
    argm (lift u (splitPath a q) (splitPath a q')) = lastAt 2 a q.1.1 q.2 := by
  have h0 := glue_zero ha hq hq'
  have hg := glue_good ha hq hq' u
  obtain ⟨⟨b1, b2⟩, m⟩ := q
  obtain ⟨⟨b3, b4⟩, k⟩ := q'
  have top : lift u (splitPath a ((b1, b2), m)) (splitPath a ((b3, b4), k)) (lastAt 2 a b1 m) = u + m := by
    rw [lift_right h0 (NNReal.coe_nonneg _), Real.toNNReal_coe, split_at ha hq.1.1 hq.1.2 hq.2]
  have left (t : ℝ) (ht : t < 0) : lift u (splitPath a ((b1, b2), m)) (splitPath a ((b3, b4), k)) t < u + m := by
    rw [lift_left h0 ht.le]
    exact add_lt_add_right (lt_of_le_of_lt (split_le ha hq'.1.1 hq'.1.2 hq'.2 _) h) u
  refine argm_eq hg (fun t => ?_) (fun t ht => ?_)
  · rw [top]
    rcases lt_or_ge t 0 with h' | h'
    · exact (left t h').le
    · rw [lift_right h0 h']
      exact add_le_add_right (split_le ha hq.1.1 hq.1.2 hq.2 _) u
  · rw [top]
    rcases lt_or_ge t 0 with h' | h'
    · exact left t h'
    · rw [lift_right h0 h']
      exact add_lt_add_right (split_lt ha hq.1.1 hq.1.2 hq.2 ((Real.toNNReal_lt_iff_lt_coe h').2 ht)) u

theorem argm_glue_ge (ha : 0 < a) (hq : GQ a q) (hq' : GQ a q') (u : ℝ) (h : q.2 ≤ q'.2) :
    argm (lift u (splitPath a q) (splitPath a q')) ≤ 0 := by
  have h0 := glue_zero ha hq hq'
  have hg := glue_good ha hq hq' u
  obtain ⟨⟨b1, b2⟩, m⟩ := q
  obtain ⟨⟨b3, b4⟩, k⟩ := q'
  refine le_trans (argm_le hg (t1 := -(lastAt 2 a b3 k : ℝ)) fun t => ?_) (neg_nonpos.2 (NNReal.coe_nonneg _))
  have top : lift u (splitPath a ((b1, b2), m)) (splitPath a ((b3, b4), k)) (-(lastAt 2 a b3 k : ℝ)) = u + k := by
    rw [lift_left h0 (neg_nonpos.2 (NNReal.coe_nonneg _)), neg_neg, Real.toNNReal_coe,
      split_at ha hq'.1.1 hq'.1.2 hq'.2]
  rw [top]
  rcases lt_or_ge t 0 with h' | h'
  · rw [lift_left h0 h'.le]
    exact add_le_add_right (split_le ha hq'.1.1 hq'.1.2 hq'.2 _) u
  · rw [lift_right h0 h']
    exact add_le_add_right ((split_le ha hq.1.1 hq.1.2 hq.2 _).trans h) u

/-- Seen from the maximum on the right side, the path is a bead, as long as the window stays on that side. -/
theorem glue_window (ha : 0 < a) (hq : GQ a q) (hq' : GQ a q') (u T : ℝ) (hT : T ≤ (lastAt 2 a q.1.1 q.2 : ℝ))
    {x : ℝ} (hx : x ∈ Icc (-T) T) :
    shiftC (lastAt 2 a q.1.1 q.2) (lift u (splitPath a q) (splitPath a q')) x = bead a (u + q.2) q.1.1 q.1.2 x := by
  have h0 := glue_zero ha hq hq'
  obtain ⟨⟨b1, b2⟩, m⟩ := q
  obtain ⟨⟨b3, b4⟩, k⟩ := q'
  simp only at hT ⊢
  set L := lastAt 2 a b1 m with hL
  change lift u (splitPath a ((b1, b2), m)) (splitPath a ((b3, b4), k)) (x + L) = _
  have hpos : 0 ≤ x + (L : ℝ) := by linarith [hx.1]
  rw [lift_right h0 hpos, split_apply ha hq.1.1 hq.1.2 hq.2, ← hL]
  rcases le_or_gt x 0 with h | h
  · have hle : (x + (L : ℝ)).toNNReal ≤ L := Real.toNNReal_le_iff_le_coe.2 (by linarith)
    have e : L - (x + (L : ℝ)).toNNReal = (-x).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_sub hle, Real.coe_toNNReal _ hpos, Real.coe_toNNReal _ (neg_nonneg.2 h)]
      ring
    rw [if_pos hle, e, bead_left hq.1.1 hq.1.2 _ h]
    ring
  · have hlt : L < (x + (L : ℝ)).toNNReal := by
      rw [Real.lt_toNNReal_iff_coe_lt]; linarith
    have e : (x + (L : ℝ)).toNNReal - L = x.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_sub hlt.le, Real.coe_toNNReal _ hpos, Real.coe_toNNReal _ h.le]
      ring
    rw [if_neg (not_le.2 hlt), e, bead_right hq.1.1 hq.1.2 _ h.le]
    ring

/-! ## Almost sure facts -/

theorem brown : IsBrownianReal (fun t (b : HalfPath) => b t) wiener :=
  { pre_wiener with cont := ae_of_all _ fun b => b.continuous }

theorem ae_pi3 (h : N7Split a) : ∀ᵐ b ∂pi3, Gd a b := by
  have h0 (i : Fin 3) : ∀ᵐ b ∂pi3, b i 0 = 0 :=
    (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae zero_ae
  have h1 (i : Fin 3) : ∀ᵐ b ∂pi3, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * b i t) atTop (𝓝 0) :=
    (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae
      (QuantumZipper.BMLLN.ae_tendsto_div_atTop brown)
  filter_upwards [ae_all_iff.2 h0, ae_all_iff.2 h1, h.1] with b e0 e1 e2 using ⟨e0, e1, e2⟩

theorem ae_rho (h : N7Split a) : ∀ᵐ b ∂pi3.prod pi3, Gd a b.1 ∧ Gd a b.2 := by
  have h1 : ∀ᵐ b ∂pi3.prod pi3, Gd a b.1 := (measurePreserving_fst (ν := pi3)).quasiMeasurePreserving.ae (ae_pi3 h)
  have h2 : ∀ᵐ b ∂pi3.prod pi3, Gd a b.2 := (measurePreserving_snd (μ := pi3)).quasiMeasurePreserving.ae (ae_pi3 h)
  filter_upwards [h1, h2] with b x y using ⟨x, y⟩

theorem ae_split (h : N7Split a) : ∀ᵐ q ∂splitLaw a, GQ a q := by
  have h1 : ∀ᵐ q ∂splitLaw a, Gd a q.1.1 ∧ Gd a q.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_rho h)
  have h2 : ∀ᵐ q ∂splitLaw a, 0 ≤ q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)
  filter_upwards [h1, h2] with q x y using ⟨x, y⟩

/-! ## Integrals against the lifted measure -/

instance : SFinite (liftLaw a) := by rw [liftLaw_eq]; infer_instance

theorem meas_driftW (a : ℝ) : Measurable (driftW a) := by
  rw [ContinuousMap.measurable_iff_eval]
  exact fun t => ((meas_eval t).const_mul _).sub measurable_const

theorem lintegral_lift (h : N7Split a) (G : C(ℝ, ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ X, G X ∂liftLaw a =
      ∫⁻ u, ∫⁻ q, ∫⁻ q', G (lift u (splitPath a q) (splitPath a q')) ∂splitLaw a ∂splitLaw a ∂expLift a := by
  have hm := h.2.aemeasurable_fst
  set S := hm.mk (splitPath a) with hS
  have hSm : Measurable S := hm.measurable_mk
  have hSe : splitPath a =ᵐ[splitLaw a] S := hm.ae_eq_mk
  have hlaw : (splitLaw a).map S = wiener.map (driftW a) := by
    rw [← Measure.map_congr hSe]; exact h.2.map_eq
  have mG (u : ℝ) : Measurable fun p : HalfPath × HalfPath => G (lift u p.1 p.2) :=
    hG.comp (meas_lift.comp (measurable_const.prodMk measurable_id))
  rw [liftLaw_eq, lintegral_map hG (meas_chi _),
    lintegral_prod (fun p => G (chi (tri a) p)) (hG.comp (meas_chi _)).aemeasurable]
  refine lintegral_congr fun u => ?_
  have mchi : Measurable fun w : C(ℝ, ℝ) => G (chi (tri a) (u, w)) :=
    hG.comp ((meas_chi _).comp (measurable_const.prodMk measurable_id))
  have e1 : ∫⁻ w, G (chi (tri a) (u, w)) ∂muW =
      ∫⁻ z, G (lift u (driftW a z.1) (driftW a z.2)) ∂(wiener.prod wiener) := by
    rw [muW, lintegral_map mchi meas_gc]
    change ∫⁻ z, G (chi (tri a) (u, gc z)) ∂W2 = ∫⁻ z, G (lift u (driftW a z.1) (driftW a z.2)) ∂W2
    refine lintegral_congr_ae ?_
    filter_upwards [W2_zero] with z hz
    congr 1
    have hz' : z.1 0 = z.2 0 := by rw [hz.1, hz.2]
    have hd : driftW a z.1 0 = driftW a z.2 0 := by
      change √2 * z.1 0 - a * ((0 : ℝ≥0) : ℝ) = √2 * z.2 0 - a * ((0 : ℝ≥0) : ℝ)
      rw [hz']
    ext t
    change u + √2 * gc z t + -(a * |t|) = lift u (driftW a z.1) (driftW a z.2) t
    rw [gc_apply hz']
    unfold val
    rcases le_or_gt 0 t with ht | ht
    · rw [lift_right hd ht, if_pos ht, abs_of_nonneg ht]
      change _ = u + (√2 * z.1 t.toNNReal - a * (t.toNNReal : ℝ))
      rw [Real.coe_toNNReal _ ht]
      ring
    · rw [lift_left hd ht.le, if_neg (not_le.2 ht), abs_of_neg ht]
      change _ = u + (√2 * z.2 (-t).toNNReal - a * ((-t).toNNReal : ℝ))
      rw [Real.coe_toNNReal _ (neg_nonneg.2 ht.le)]
      ring
  have md : Measurable fun p : HalfPath × HalfPath => (driftW a p.1, driftW a p.2) :=
    ((meas_driftW a).comp measurable_fst).prodMk ((meas_driftW a).comp measurable_snd)
  have e2 : ∫⁻ z, G (lift u (driftW a z.1) (driftW a z.2)) ∂(wiener.prod wiener) =
      ∫⁻ p, G (lift u p.1 p.2) ∂((wiener.map (driftW a)).prod (wiener.map (driftW a))) := by
    rw [Measure.map_prod_map _ _ (meas_driftW a) (meas_driftW a), lintegral_map (mG u) (by exact md)]
    rfl
  have mS : Measurable fun p : _ × _ => (S p.1, S p.2) := (hSm.comp measurable_fst).prodMk (hSm.comp measurable_snd)
  have e3 : ∫⁻ p, G (lift u p.1 p.2) ∂(((splitLaw a).map S).prod ((splitLaw a).map S)) =
      ∫⁻ q, ∫⁻ q', G (lift u (S q) (S q')) ∂splitLaw a ∂splitLaw a := by
    have : SFinite (splitLaw a) := by unfold splitLaw; infer_instance
    rw [Measure.map_prod_map _ _ hSm hSm, lintegral_map (mG u) (by exact mS)]
    exact lintegral_prod _ ((mG u).comp mS).aemeasurable
  rw [e1, e2, ← hlaw, e3]
  refine lintegral_congr_ae ?_
  filter_upwards [hSe] with q hq
  refine lintegral_congr_ae ?_
  filter_upwards [hSe] with q' hq'
  rw [hq, hq']

theorem ae_goodR (ha : 0 < a) (h : N7Split a) : ∀ᵐ X ∂liftLaw a, X ∈ goodR := by
  have hm : Measurable fun X => (goodRᶜ).indicator (fun _ => (1 : ℝ≥0∞)) X :=
    measurable_const.indicator meas_goodR.compl
  have h0 : ∫⁻ X, (goodRᶜ).indicator (fun _ => (1 : ℝ≥0∞)) X ∂liftLaw a = 0 := by
    rw [lintegral_lift h _ hm]
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_split h] with q hq
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_split h] with q' hq'
    exact indicator_of_notMem (Set.notMem_compl_iff.2 (glue_good ha hq hq' u)) _
  have := (lintegral_indicator_const meas_goodR.compl (1 : ℝ≥0∞)).symm.trans h0
  rw [one_mul] at this
  exact ae_iff.2 this

end MoT.Pf.S24_N7
