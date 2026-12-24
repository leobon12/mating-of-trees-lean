import MoT.SrfGroup
import IGBlueprint.Lib.N4_6FieldRandom

/-!
# Similarities of the plane field, its radial part, and a measurable frame time

For N17.5 and N17.6: the change of coordinates `act r b h = h(e^r · + b) + Q r`, the property that a field has a continuous
radial part with a first zero, how this zero moves under `act r 0`, and a Borel function which is this zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N17_5f

/-! ## Similarities -/

def sim (r : ℝ) (b : ℂ) (w : ℂ) : ℂ := (Real.exp r : ℂ) * w + b

def act (γ r : ℝ) (b : ℂ) (h : PlaneField) : PlaneField := chg γ ⊤ (sim r b) h

lemma exp_ne (r : ℝ) : (Real.exp r : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos r).ne'

lemma hasDerivAt_sim (r : ℝ) (b w : ℂ) : HasDerivAt (sim r b) (Real.exp r : ℂ) w := by
  have h := ((hasDerivAt_id w).const_mul (Real.exp r : ℂ)).add_const b
  rw [mul_one] at h
  exact h

lemma norm_deriv_sim (r : ℝ) (b w : ℂ) : ‖deriv (sim r b) w‖ = Real.exp r := by
  rw [(hasDerivAt_sim r b w).deriv, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le]

lemma corr_sim (γ r : ℝ) (b : ℂ) : corr γ (sim r b) = fun _ => Q γ * r := by
  funext w
  rw [corr, norm_deriv_sim, Real.log_exp]

lemma conf_sim (r : ℝ) (b : ℂ) : Conf (sim r b) ⊤ ⊤ where
  diff := fun w _ => (hasDerivAt_sim r b w).differentiableAt.differentiableWithinAt
  inj := fun x _ y _ h => mul_left_cancel₀ (exp_ne r) (add_right_cancel h)
  maps _ _ := trivial

lemma sim_comp (r r' : ℝ) (b b' : ℂ) : sim r b ∘ sim r' b' = sim (r + r') ((Real.exp r : ℂ) * b' + b) := by
  funext w
  simp only [sim, Function.comp, Real.exp_add, Complex.ofReal_mul]
  ring

lemma act_act (γ r r' : ℝ) (b b' : ℂ) (h : PlaneField) :
    act γ r' b' (act γ r b h) = act γ (r + r') ((Real.exp r : ℂ) * b' + b) h := by
  unfold act
  rw [chg_comp γ (conf_sim r b) (conf_sim r' b'), sim_comp]

lemma sim_zero : sim 0 0 = id := by funext w; simp [sim]

lemma act_zero (γ : ℝ) (h : PlaneField) : act γ 0 0 h = h := by
  unfold act
  rw [sim_zero, chg_id]

/-- The inverse of `sim r b`. -/
lemma sim_inv (r : ℝ) (b w : ℂ) : sim r b (sim (-r) (-((Real.exp (-r) : ℂ) * b)) w) = w := by
  have h : (Real.exp r : ℂ) * (Real.exp (-r) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  unfold sim
  linear_combination (w - b) * h

lemma inv_sim (r : ℝ) (b w : ℂ) : sim (-r) (-((Real.exp (-r) : ℂ) * b)) (sim r b w) = w := by
  have h : (Real.exp (-r) : ℂ) * (Real.exp r : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  unfold sim
  linear_combination w * h

lemma measurable_act (γ : ℝ) : Measurable fun p : (ℝ × ℂ) × PlaneField => act γ p.1.1 p.1.2 p.2 := by
  have e : (fun p : (ℝ × ℂ) × PlaneField => act γ p.1.1 p.1.2 p.2) =
      fun p => pullAdd ⊤ (sim p.1.1 p.1.2) (fun _ => Q γ * p.1.1) p.2 := by
    funext p
    show pullAdd ⊤ _ (corr γ _) p.2 = _
    rw [corr_sim]
  rw [e]
  refine IGBlueprint.Lib.N4_6FieldRandom.measurable_pullAdd_family (Ω := ℝ × ℂ) (U := ⊤) (V := ⊤)
    (F := fun q => sim q.1 q.2) (G := fun q => sim (-q.1) (-((Real.exp (-q.1) : ℂ) * q.2)))
    (b := fun q _ => Q γ * q.1) (fun q => (conf_sim _ _).diff) (fun q => (conf_sim _ _).inj)
    (fun q => (conf_sim _ _).maps) (fun _ => continuousOn_const) (fun q z _ => inv_sim _ _ _) (fun z => ?_) (fun z => ?_) ?_
  · have h : {ω : ℝ × ℂ | z ∈ sim ω.1 ω.2 '' points (⊤ : Window)} = univ :=
      eq_univ_of_forall fun ω => ⟨_, mem_univ _, sim_inv ω.1 ω.2 z⟩
    rw [h]
    exact MeasurableSet.univ
  · unfold sim
    fun_prop
  · fun_prop

/-- The test function pushed forward by `sim r b`, with the factor of the area. -/
def pushT (r : ℝ) (b : ℂ) (φ : PlaneTest) : PlaneTest :=
  ⟨fun y => (Real.exp r ^ 2)⁻¹ * φ (sim (-r) (-((Real.exp (-r) : ℂ) * b)) y),
    contDiff_const.mul (φ.contDiff.comp (by unfold sim; exact (contDiff_const.mul contDiff_id).add contDiff_const)),
    by
      refine HasCompactSupport.mul_left ?_
      refine HasCompactSupport.of_support_subset_isCompact (K := sim r b '' tsupport (φ : ℂ → ℝ))
        (φ.hasCompactSupport.isCompact.image (by unfold sim; fun_prop)) fun y hy => ?_
      exact ⟨_, subset_tsupport _ hy, sim_inv r b y⟩,
    fun _ _ => trivial⟩

lemma act_apply (γ r : ℝ) (b : ℂ) (h : PlaneField) (φ : PlaneTest) :
    act γ r b h φ = h (pushT r b φ) + Q γ * r * ∫ z, φ z := by
  obtain ⟨P, hP, -, hf⟩ := IGBlueprint.Lib.N21_2Fin.pullAdd_formula_with_testValues (U := (⊤ : Window))
    (V := (⊤ : Window)) (conf_sim r b).diff (conf_sim r b).inj (conf_sim r b).maps
  have e : P φ = pushT r b φ := by
    refine DFunLike.ext _ _ fun y => ?_
    have hy : y ∈ sim r b '' points (⊤ : Window) := ⟨_, mem_univ _, sim_inv r b y⟩
    have hinv : ∀ y, Function.invFunOn (sim r b) (points (⊤ : Window)) y =
        sim (-r) (-((Real.exp (-r) : ℂ) * b)) y := fun y => by
      have hy : ∃ a ∈ points (⊤ : Window), sim r b a = y := ⟨_, mem_univ _, sim_inv r b y⟩
      have h1 := Function.invFunOn_eq hy
      conv_rhs => rw [← h1]
      rw [inv_sim]
    rw [hP, indicator_of_mem hy, funext hinv, norm_deriv_sim]
    show _ = (Real.exp r ^ 2)⁻¹ * φ (sim (-r) (-((Real.exp (-r) : ℂ) * b)) y)
    congr 1
    rw [Real.exp_neg, inv_pow]
  show pullAdd ⊤ (sim r b) (corr γ (sim r b)) h φ = _
  rw [corr_sim, hf (fun _ => Q γ * r) continuousOn_const h φ, e, integral_const_mul]

/-! ## The radial part -/

def Radial (φ : PlaneTest) : Prop := ∀ z, φ z = φ (‖z‖ : ℂ)

/-- `f` is the radial part of `h`, as far as test functions supported off the origin see it. -/
def Decomp (γ : ℝ) (h : PlaneField) (f : C(ℝ, ℝ)) : Prop :=
  ∀ φ : PlaneTest, Radial φ → (0 : ℂ) ∉ tsupport (φ : ℂ → ℝ) →
    h φ = ∫ z, (f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z

lemma int_off (γ : ℝ) (f : C(ℝ, ℝ)) (φ : PlaneTest) (h0 : (0 : ℂ) ∉ tsupport (φ : ℂ → ℝ)) :
    Integrable fun z => (f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_)
    φ.hasCompactSupport.mul_left
  by_cases hz : z = 0
  · subst hz
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h0] with w hw
    rw [hw]; simp
  · have hl : ContinuousAt (fun w : ℂ => Real.log ‖w‖) z :=
      continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz)
    exact ((f.continuous.continuousAt.comp hl).sub (hl.const_mul _)).mul φ.contDiff.continuous.continuousAt

/-- The field has a radial part, and this has a first zero. -/
def Good (γ : ℝ) (h : PlaneField) (f : C(ℝ, ℝ)) : Prop :=
  Decomp γ h f ∧ {x | f x = 0}.Nonempty ∧ BddBelow {x | f x = 0}

/-! ### Radial bumps -/

def bb (x : ℝ) (n : ℕ) : ContDiffBump (Real.exp x ^ 2) :=
  ⟨Real.exp x ^ 2 / (2 * (n + 2)), Real.exp x ^ 2 / (n + 2), by positivity,
    div_lt_div_of_pos_left (by positivity) (by positivity) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)⟩

def b0 (x : ℝ) (n : ℕ) (z : ℂ) : ℝ := bb x n (‖z‖ ^ 2)

lemma b0_contDiff (x : ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (b0 x n) :=
  (bb x n).contDiff.comp (contDiff_norm_sq ℝ)

lemma b0_near (x : ℝ) (n : ℕ) (z : ℂ) (hz : b0 x n z ≠ 0) :
    |‖z‖ ^ 2 - Real.exp x ^ 2| < Real.exp x ^ 2 / (n + 2) := by
  have h : ‖z‖ ^ 2 ∈ Function.support (bb x n) := hz
  rw [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq] at h
  exact h

lemma b0_compact (x : ℝ) (n : ℕ) : HasCompactSupport (b0 x n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (2 * Real.exp x)) fun z hz => ?_
  have h := (abs_lt.1 (b0_near x n z hz)).2
  have h2 : Real.exp x ^ 2 / (n + 2) ≤ Real.exp x ^ 2 :=
    div_le_self (by positivity) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg z, Real.exp_pos x]

lemma b0_int_pos (x : ℝ) (n : ℕ) : 0 < ∫ z, b0 x n z := by
  refine (b0_contDiff x n).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (b0_compact x n)
    (fun z => (bb x n).nonneg) (x := (Real.exp x : ℂ)) ?_
  have h : b0 x n (Real.exp x : ℂ) = 1 := by
    unfold b0
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le]
    exact (bb x n).one_of_mem_closedBall (Metric.mem_closedBall_self (bb x n).rIn_pos.le)
  rw [h]
  exact one_ne_zero

def bump (x : ℝ) (n : ℕ) : PlaneTest :=
  ⟨fun z => (∫ w, b0 x n w)⁻¹ * b0 x n z, contDiff_const.mul (b0_contDiff x n),
    (b0_compact x n).mul_left, fun _ _ => trivial⟩

lemma radial_bump (x : ℝ) (n : ℕ) : Radial (bump x n) := fun z => by
  show _ * bb x n (‖z‖ ^ 2) = _ * bb x n (‖(‖z‖ : ℂ)‖ ^ 2)
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]

lemma bump_off (x : ℝ) (n : ℕ) : (0 : ℂ) ∉ tsupport (bump x n : ℂ → ℝ) := by
  have hsub : tsupport (bump x n : ℂ → ℝ) ⊆ {z | Real.exp x ^ 2 / 2 ≤ ‖z‖ ^ 2} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const (continuous_norm.pow 2))
    have hz' : b0 x n z ≠ 0 := right_ne_zero_of_mul hz
    have h := (abs_lt.1 (b0_near x n z hz')).1
    have h2 : Real.exp x ^ 2 / (n + 2) ≤ Real.exp x ^ 2 / 2 :=
      div_le_div_of_nonneg_left (by positivity) two_pos (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    show Real.exp x ^ 2 / 2 ≤ ‖z‖ ^ 2
    linarith
  intro h
  have h' : Real.exp x ^ 2 / 2 ≤ ‖(0 : ℂ)‖ ^ 2 := hsub h
  rw [norm_zero] at h'
  have := Real.exp_pos x
  nlinarith

lemma tendsto_bump {γ x : ℝ} {h : PlaneField} {f : C(ℝ, ℝ)} (hd : Decomp γ h f) :
    Tendsto (fun n => h (bump x n)) atTop (𝓝 (f x - Q γ * x)) := by
  set g : ℝ → ℝ := fun s => f (Real.log s / 2) - Q γ * (Real.log s / 2) with hg
  set a : ℝ := Real.exp x ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hga : g a = f x - Q γ * x := by
    have e : Real.log a / 2 = x := by
      rw [ha, Real.log_pow, Real.log_exp]; push_cast; ring
    simp only [hg, e]
  have hgc : ContinuousAt g a :=
    ((f.continuous.continuousAt).comp ((Real.continuousAt_log ha0.ne').div_const 2)).sub
      (((Real.continuousAt_log ha0.ne').div_const 2).const_mul _)
  have hgz : ∀ z : ℂ, f (Real.log ‖z‖) - Q γ * Real.log ‖z‖ = g (‖z‖ ^ 2) := fun z => by
    have e : Real.log (‖z‖ ^ 2) / 2 = Real.log ‖z‖ := by
      rw [Real.log_pow]; push_cast; ring
    simp only [hg, e]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hgc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (a / min δ a)
  have hm : 0 < min δ a := lt_min hδ ha0
  refine ⟨N, fun n hn => ?_⟩
  have hsmall : a / (n + 2) < min δ a := by
    have h1 : a / min δ a < n + 2 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    rw [div_lt_iff₀ hm] at h1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set β := bump x n with hβ
  have hβ0 : ∀ z, 0 ≤ β z := fun z => mul_nonneg (inv_nonneg.2 (b0_int_pos x n).le) (bb x n).nonneg
  have hβc : Continuous (β : ℂ → ℝ) := β.contDiff.continuous
  have hβi : Integrable (β : ℂ → ℝ) := hβc.integrable_of_hasCompactSupport β.hasCompactSupport
  have hβ1 : ∫ z, β z = 1 := by
    show ∫ z, (∫ w, b0 x n w)⁻¹ * b0 x n z = 1
    rw [integral_const_mul, inv_mul_cancel₀ (b0_int_pos x n).ne']
  have hnear : ∀ z, β z ≠ 0 → |g (‖z‖ ^ 2) - g a| < ε / 2 := fun z hz => by
    have hz' : b0 x n z ≠ 0 := right_ne_zero_of_mul hz
    have h1 := (b0_near x n z hz').trans hsmall
    have h2 := hδg (x := ‖z‖ ^ 2) (by rw [Real.dist_eq]; exact h1.trans_le (min_le_left _ _))
    rwa [Real.dist_eq] at h2
  have hbound : ∀ z, ‖(g (‖z‖ ^ 2) - g a) * β z‖ ≤ ε / 2 * β z := fun z => by
    rw [norm_mul, Real.norm_of_nonneg (hβ0 z)]
    by_cases hz : β z = 0
    · rw [hz, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact (hnear z hz).le) (hβ0 z)
  have hmeas : Measurable fun z : ℂ => (g (‖z‖ ^ 2) - g a) * β z := by
    have hgm : Measurable g := by
      refine (f.continuous.measurable.comp (Real.measurable_log.div_const 2)).sub
        ((Real.measurable_log.div_const 2).const_mul _)
    exact ((hgm.comp (measurable_norm.pow_const 2)).sub_const _).mul hβc.measurable
  have hdi : Integrable fun z => (g (‖z‖ ^ 2) - g a) * β z :=
    Integrable.mono' (hβi.const_mul (ε / 2)) hmeas.aestronglyMeasurable (ae_of_all _ hbound)
  have hval : h β - g a = ∫ z, (g (‖z‖ ^ 2) - g a) * β z := by
    have e : ∀ z, (f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * β z = (g (‖z‖ ^ 2) - g a) * β z + g a * β z :=
      fun z => by rw [hgz]; ring
    rw [hd β (radial_bump x n) (bump_off x n), integral_congr_ae (ae_of_all _ e), integral_add hdi (hβi.const_mul _),
      integral_const_mul, hβ1]
    ring
  rw [Real.dist_eq, ← hga, hval, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hβi.const_mul (ε / 2)) (ae_of_all _ hbound)) ?_
  rw [integral_const_mul, hβ1]
  linarith

lemma decomp_unique {γ : ℝ} {h : PlaneField} {f f' : C(ℝ, ℝ)} (hd : Decomp γ h f) (hd' : Decomp γ h f') :
    f = f' := by
  ext x
  have := tendsto_nhds_unique (tendsto_bump (x := x) hd) (tendsto_bump (x := x) hd')
  linarith

/-! ### The frame time -/

def Fx (γ : ℝ) (h : PlaneField) (x : ℝ) : ℝ := limUnder atTop (fun n => h (bump x n)) + Q γ * x

lemma measurable_Fx (γ x : ℝ) : Measurable fun h : PlaneField => Fx γ h x :=
  (StronglyMeasurable.limUnder fun n =>
    (LQGMetric.measurable_distOn_apply (bump x n)).stronglyMeasurable).measurable.add_const _

lemma Fx_eq {γ : ℝ} {h : PlaneField} {f : C(ℝ, ℝ)} (hd : Decomp γ h f) (x : ℝ) : Fx γ h x = f x := by
  rw [Fx, (tendsto_bump (x := x) hd).limUnder_eq]
  ring

def Low (γ : ℝ) (h : PlaneField) (a : ℚ) : Prop :=
  ∃ n : ℕ, ∀ m : ℕ, ∃ q : ℚ, -(n : ℝ) ≤ q ∧ (q : ℝ) ≤ a ∧ |Fx γ h q| < 1 / ((m : ℝ) + 1)

def T (γ : ℝ) (h : PlaneField) : ℝ := (⨅ a : ℚ, if Low γ h a then ((a : ℝ) : EReal) else ⊤).toReal

lemma measurable_T (γ : ℝ) : Measurable (T γ) := by
  refine measurable_ereal_toReal.comp (Measurable.iInf fun a => Measurable.ite ?_ measurable_const measurable_const)
  have e : {h : PlaneField | Low γ h a} = ⋃ n : ℕ, ⋂ m : ℕ, ⋃ q : ℚ,
      {h | -(n : ℝ) ≤ q ∧ (q : ℝ) ≤ a ∧ |Fx γ h q| < 1 / ((m : ℝ) + 1)} := by
    ext h; simp only [Low, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_lt (measurable_Fx γ q).norm measurable_const))

lemma sInf_mem_zero {f : C(ℝ, ℝ)} (hne : {x | f x = 0}.Nonempty) (hbd : BddBelow {x | f x = 0}) :
    f (sInf {x | f x = 0}) = 0 :=
  (isClosed_eq f.continuous continuous_const).csInf_mem hne hbd

lemma low_iff {γ : ℝ} {h : PlaneField} {f : C(ℝ, ℝ)} (hg : Good γ h f) (a : ℚ) :
    Low γ h a ↔ sInf {x | f x = 0} ≤ a := by
  obtain ⟨hd, hne, hbd⟩ := hg
  constructor
  · rintro ⟨n, hn⟩
    choose q h1 h2 h3 using hn
    simp only [Fx_eq hd] at h3
    obtain ⟨x, hx, k, hk, hlim⟩ := (isCompact_Icc (a := -(n : ℝ)) (b := (a : ℝ))).tendsto_subseq
      (x := fun m => (q m : ℝ)) (fun m => ⟨h1 m, h2 m⟩)
    have h0 : Tendsto (fun m => f (q (k m))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.norm_eq_abs]
      refine (h3 (k m)).le.trans (one_div_le_one_div_of_le (by positivity) ?_)
      have : (m : ℝ) ≤ k m := Nat.cast_le.2 (hk.id_le m)
      linarith
    have h4 : f x = 0 := tendsto_nhds_unique ((f.continuous.tendsto x).comp hlim) h0
    exact (csInf_le hbd h4).trans hx.2
  · intro hle
    set z := sInf {x | f x = 0} with hz
    have hfz : f z = 0 := sInf_mem_zero hne hbd
    obtain ⟨n, hn⟩ := exists_nat_gt (-z)
    refine ⟨n, fun m => ?_⟩
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 (f.continuous.continuousAt (x := z)) _ hm
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (lt_add_of_pos_right z hδ))
      refine ⟨q, by linarith, (hq2.trans_le (min_le_left _ _)).le, ?_⟩
      have h1 : dist (q : ℝ) z < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hq1)]
        have := hq2.trans_le (min_le_right _ _)
        linarith
      have h2 := hδf h1
      rwa [hfz, Real.dist_0_eq_abs, ← Fx_eq hd] at h2
    · refine ⟨a, by linarith, le_rfl, ?_⟩
      rw [Fx_eq hd, ← heq, hfz, abs_zero]
      exact hm

lemma T_eq {γ : ℝ} {h : PlaneField} {f : C(ℝ, ℝ)} (hg : Good γ h f) : T γ h = sInf {x | f x = 0} := by
  set z := sInf {x | f x = 0} with hz
  have e : (⨅ a : ℚ, if Low γ h a then ((a : ℝ) : EReal) else ⊤) = (z : EReal) := by
    refine le_antisymm ?_ (le_iInf fun a => ?_)
    · refine EReal.le_of_forall_lt_iff_le.1 fun w hw => ?_
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hw)
      refine (iInf_le _ q).trans ?_
      rw [ite_eq_left ((low_iff hg q).2 hq1.le)]
      exact_mod_cast hq2.le
    · split_ifs with h1
      · exact_mod_cast (low_iff hg a).1 h1
      · exact le_top
  rw [T, e, EReal.toReal_coe]

/-! ### The radial part of a dilated field -/

def shiftF (f : C(ℝ, ℝ)) (r : ℝ) : C(ℝ, ℝ) := f.comp ⟨fun x => x + r, by fun_prop⟩

lemma decomp_act {γ r : ℝ} {h : PlaneField} {f : C(ℝ, ℝ)} (hd : Decomp γ h f) :
    Decomp γ (act γ r 0 h) (shiftF f r) := by
  intro φ hφ h0
  set ψ := pushT r 0 φ with hψ
  have hψv : ∀ y, ψ y = (Real.exp r ^ 2)⁻¹ * φ ((Real.exp (-r) : ℂ) * y) := fun y => by
    show _ * φ (sim _ _ y) = _
    rw [sim, mul_zero, neg_zero, add_zero]
  have hψr : Radial ψ := fun z => by
    rw [hψv, hψv, hφ ((Real.exp (-r) : ℂ) * z), hφ ((Real.exp (-r) : ℂ) * (‖z‖ : ℂ))]
    simp only [norm_mul, Complex.norm_real, norm_norm]
  have hψ0 : (0 : ℂ) ∉ tsupport (ψ : ℂ → ℝ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    have hc : Tendsto (fun y : ℂ => (Real.exp (-r) : ℂ) * y) (𝓝 0) (𝓝 0) := by
      have := (continuous_const_mul (Real.exp (-r) : ℂ)).tendsto 0
      rwa [mul_zero] at this
    filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.1 h0)] with y hy
    rw [hψv, hy]; simp
  set g : ℂ → ℝ := fun z => (shiftF f r (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z with hg
  have hsub : ∫ y, (f (Real.log ‖y‖) - Q γ * Real.log ‖y‖) * ψ y = ∫ z, (g z - Q γ * r * φ z) := by
    have hR : (0 : ℝ) < Real.exp r := Real.exp_pos r
    have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
      (fun y => (f (Real.log ‖y‖) - Q γ * Real.log ‖y‖) * ψ y) (Real.exp r) (hR := hR.le)
    rw [Complex.finrank_real_complex, smul_eq_mul] at h1
    have h2 : ∫ y, (f (Real.log ‖y‖) - Q γ * Real.log ‖y‖) * ψ y =
        Real.exp r ^ 2 * ∫ v : ℂ, (f (Real.log ‖Real.exp r • v‖) - Q γ * Real.log ‖Real.exp r • v‖) *
          ψ (Real.exp r • v) := by
      rw [h1, mul_inv_cancel_left₀ (pow_ne_zero 2 hR.ne')]
    rw [h2, ← integral_const_mul]
    refine integral_congr_ae ?_
    have h3 : ∀ᵐ v : ℂ, v ≠ 0 := by
      refine (ae_iff.2 ?_)
      simp
    filter_upwards [h3] with v hv
    have hn : ‖Real.exp r • v‖ = Real.exp r * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
    have hlog : Real.log ‖Real.exp r • v‖ = Real.log ‖v‖ + r := by
      rw [hn, Real.log_mul hR.ne' (norm_ne_zero_iff.2 hv), Real.log_exp, add_comm]
    have hv' : (Real.exp (-r) : ℂ) * (Real.exp r • v) = v := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    rw [hψv, hv', hlog]
    show _ = (f (Real.log ‖v‖ + r) - Q γ * Real.log ‖v‖) * φ v - Q γ * r * φ v
    field_simp
    ring
  have hφi : Integrable (φ : ℂ → ℝ) := φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hgi : Integrable g := int_off γ (shiftF f r) φ h0
  rw [act_apply, ← hψ, hd ψ hψr hψ0, hsub, integral_sub hgi (hφi.const_mul _), integral_const_mul]
  ring

/-- Dilation moves the first zero of the radial part. -/
lemma good_act {γ r : ℝ} {h : PlaneField} {f : C(ℝ, ℝ)} (hg : Good γ h f) :
    Good γ (act γ r 0 h) (shiftF f r) ∧ T γ (act γ r 0 h) = T γ h - r := by
  obtain ⟨hd, hne, hbd⟩ := hg
  set z := sInf {x | f x = 0} with hz
  have hfz : f z = 0 := sInf_mem_zero hne hbd
  have hmem : z - r ∈ {x | shiftF f r x = 0} := by
    show f (z - r + r) = 0
    rw [sub_add_cancel]; exact hfz
  have hlb : z - r ∈ lowerBounds {x | shiftF f r x = 0} := fun x hx => by
    have h1 : z ≤ x + r := csInf_le hbd hx
    linarith
  have hg' : Good γ (act γ r 0 h) (shiftF f r) := ⟨decomp_act hd, ⟨_, hmem⟩, ⟨_, hlb⟩⟩
  refine ⟨hg', ?_⟩
  rw [T_eq hg', T_eq ⟨hd, hne, hbd⟩, ← hz]
  exact IsLeast.csInf_eq ⟨hmem, hlb⟩

end MoT.Pf.S17_N17_5f
