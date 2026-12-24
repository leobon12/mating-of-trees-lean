import InteractingSLE.Foundations.Harmonic.PoissonH
import MoT.Pf.S02_C1

/-!
# 2.C8a: the exit law of the sector on its two rays

A bounded continuous function `f` on the plane, read on the two rays through `y ↦ y^p`, `p = π/θ`, is a
bounded continuous function `g` on the line. The Poisson integral of `g`, composed with `y ↦ y^p`, is
bounded and harmonic in the sector with boundary values `f`. Stopping it in truncated sectors gives
`E f(B_τ)`; the substitution `t = ±r^p` gives the two densities.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace InteractingSLE MoT.Lev
open MoT.Pf.S02_C1
open QuantumZipper (H)
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.Pf.S02_C8a

/-! ## Exhaustion of a domain -/

/-- Exit points from open sets which eventually contain every compact part of `D` tend to the exit
point from `D`. -/
lemma tendsto_exitPoint_exhaust {D : Set ℂ} {E : ℕ → Set ℂ} (hE : ∀ k, IsOpen (E k))
    (hsub : ∀ k, E k ⊆ D) (hex : ∀ K, IsCompact K → K ⊆ D → ∀ᶠ k in atTop, K ⊆ E k)
    {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) (hT : exitTime D γ ≠ ⊤) :
    Tendsto (fun k => exitPoint (E k) γ) atTop (𝓝 (exitPoint D γ)) := by
  set T := exitTime D γ with hTdef
  have hle : ∀ k, exitTime (E k) γ ≤ T := fun k => exitTime_mono (hsub k)
  have hconv : Tendsto (fun k => (exitTime (E k) γ).toNNReal) atTop (𝓝 T.toNNReal) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun k => ?_⟩
    · have haT : (a : ℝ≥0∞) < T := by
        rw [← ENNReal.coe_toNNReal hT]; exact_mod_cast ha
      have hin : γ '' Icc 0 a ⊆ D := by
        rintro _ ⟨t, ht, rfl⟩
        exact mem_of_lt_exitTime ((ENNReal.coe_le_coe.2 ht.2).trans_lt haT)
      filter_upwards [hex _ (isCompact_Icc.image hγ) hin] with k hk
      have hgt : (a : ℝ≥0∞) < exitTime (E k) γ := by
        by_contra hcon
        push Not at hcon
        obtain ⟨s, hsa, hs⟩ := (exitTime_le_coe_iff (hE k) hγ a).1 hcon
        exact hs (hk ⟨s, ⟨bot_le, hsa⟩, rfl⟩)
      have hne : exitTime (E k) γ ≠ ⊤ := ne_top_of_le_ne_top hT (hle k)
      rw [← ENNReal.coe_toNNReal hne] at hgt
      exact_mod_cast hgt
    · exact (ENNReal.toNNReal_le_toNNReal (ne_top_of_le_ne_top hT (hle k)) hT).2 (hle k)
        |>.trans_lt ha
  exact (hγ.tendsto _).comp hconv

/-- The truncated sectors. -/
def cut (θ : ℝ) (k : ℕ) : Set ℂ := {y | ‖y‖ < k ∧ 1 / (k : ℝ) < y.im ∧ 1 / (k : ℝ) < side θ y}

section

variable {θ : ℝ}

lemma isOpen_cut (θ : ℝ) (k : ℕ) : IsOpen (cut θ k) :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_const (continuous_side θ)))

lemma isBounded_cut (θ : ℝ) (k : ℕ) : Bornology.IsBounded (cut θ k) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := k)).subset fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hy.1.le

lemma cut_subset (hθ : θ ∈ Ioo 0 π) (k : ℕ) : cut θ k ⊆ sector θ := by
  intro y hy
  rw [sector_eq hθ]
  have h0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  exact ⟨h0.trans_lt hy.2.1, h0.trans_lt hy.2.2⟩

lemma closure_cut_subset (hθ : θ ∈ Ioo 0 π) {k : ℕ} (hk : 0 < k) : closure (cut θ k) ⊆ sector θ := by
  have h : closure (cut θ k) ⊆ {y | 1 / (k : ℝ) ≤ y.im ∧ 1 / (k : ℝ) ≤ side θ y} :=
    closure_minimal (fun y hy => ⟨hy.2.1.le, hy.2.2.le⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_const (continuous_side θ)))
  intro y hy
  rw [sector_eq hθ]
  have h0 : (0 : ℝ) < 1 / (k : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  exact ⟨h0.trans_le (h hy).1, h0.trans_le (h hy).2⟩

lemma eventually_subset_cut (hθ : θ ∈ Ioo 0 π) {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ sector θ) :
    ∀ᶠ k in atTop, K ⊆ cut θ k := by
  have h1 : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ => empty_subset _
  rw [sector_eq hθ] at hKs
  obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨b, hb, hbmin⟩ := hK.exists_isMinOn hne (continuous_side θ).continuousOn
  obtain ⟨M, hM⟩ := (hK.image continuous_norm).isBounded.bddAbove
  have hMk : ∀ᶠ k : ℕ in atTop, M < (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop M)
  filter_upwards [hMk, h1.eventually (gt_mem_nhds (hKs ha).1),
    h1.eventually (gt_mem_nhds (hKs hb).2)] with k hk hka hkb y hy
  exact ⟨(hM ⟨y, hy, rfl⟩).trans_lt hk, hka.trans_le (hamin hy), hkb.trans_le (hbmin hy)⟩

/-! ## The power map on the closed sector -/

lemma pow_mem_H (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) : y ^ ((π / θ : ℝ) : ℂ) ∈ H := by
  show 0 < (y ^ ((π / θ : ℝ) : ℂ)).im
  rw [← congrFun (harm_eq_im (π / θ)) y]
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact absurd hy.1 (by simp)
  refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hy0) _)
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos (expo_pos hθ) hy.1) ?_)
  have h := mul_lt_mul_of_pos_left hy.2 (expo_pos hθ)
  rwa [div_mul_cancel₀ π hθ.1.ne'] at h

lemma ray_eq {r : ℝ} (θ : ℝ) : (r : ℂ) * Complex.exp (θ * Complex.I) =
    r * (Real.cos θ + Real.sin θ * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma arg_ray (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) * Complex.exp (θ * Complex.I)).arg = θ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩

lemma norm_ray {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.le]

lemma pow_real {r : ℝ} (hr : 0 ≤ r) (p : ℝ) : (r : ℂ) ^ (p : ℂ) = ((r ^ p : ℝ) : ℂ) :=
  (Complex.ofReal_cpow hr p).symm

lemma pow_ray (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ ((π / θ : ℝ) : ℂ) = -((r ^ (π / θ) : ℝ) : ℂ) := by
  have hne : (r : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log, arg_ray hθ hr, norm_ray hr]
  have h : ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) * ((π / θ : ℝ) : ℂ) =
      ((Real.log r * (π / θ) : ℝ) : ℂ) + π * Complex.I := by
    have hθ0 : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.1.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hr, mul_neg_one]

/-! ## The boundary function on the line -/

/-- `f` on the two rays, read on the line through `y ↦ y^p`. -/
def bdry (θ : ℝ) (f : ℂ →ᵇ ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then f ((t ^ (θ / π) : ℝ) : ℂ)
  else f (((-t) ^ (θ / π) : ℝ) * Complex.exp (θ * Complex.I))

lemma continuous_bdry (hθ : θ ∈ Ioo 0 π) (f : ℂ →ᵇ ℝ) : Continuous (bdry θ f) := by
  have hq : 0 < θ / π := div_pos hθ.1 Real.pi_pos
  have hc : Continuous fun t : ℝ => t ^ (θ / π) := Real.continuous_rpow_const hq.le
  refine continuous_if_le continuous_const continuous_id ?_ ?_ fun t ht => ?_
  · exact (f.continuous.comp (Complex.continuous_ofReal.comp hc)).continuousOn
  · exact (f.continuous.comp ((Complex.continuous_ofReal.comp (hc.comp continuous_neg)).mul
      continuous_const)).continuousOn
  · simp [← ht, Real.zero_rpow hq.ne']

lemma norm_bdry_le (θ : ℝ) (f : ℂ →ᵇ ℝ) (t : ℝ) : ‖bdry θ f t‖ ≤ ‖f‖ := by
  unfold bdry
  split_ifs <;> exact f.norm_coe_le_norm _

lemma rpow_back (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 ≤ r) : (r ^ (π / θ)) ^ (θ / π) = r := by
  rw [← Real.rpow_mul hr]
  have : π / θ * (θ / π) = 1 := by
    have := hθ.1.ne'
    have := Real.pi_ne_zero
    field_simp
  rw [this, Real.rpow_one]

lemma bdry_pow (hθ : θ ∈ Ioo 0 π) (f : ℂ →ᵇ ℝ) {r : ℝ} (hr : 0 ≤ r) :
    bdry θ f (r ^ (π / θ)) = f r := by
  rw [bdry, ite_eq_left (Real.rpow_nonneg hr _), rpow_back hθ hr]

lemma bdry_neg_pow (hθ : θ ∈ Ioo 0 π) (f : ℂ →ᵇ ℝ) {r : ℝ} (hr : 0 < r) :
    bdry θ f (-(r ^ (π / θ))) = f (r * Complex.exp (θ * Complex.I)) := by
  have h : ¬ (0 : ℝ) ≤ -(r ^ (π / θ)) := by
    have := Real.rpow_pos_of_pos hr (π / θ)
    linarith
  rw [bdry, ite_eq_right h, neg_neg, rpow_back hθ hr.le]

/-- At a boundary point other than the vertex, `y^p` is real and the boundary function there is `f`. -/
lemma exists_bdry_point (hθ : θ ∈ Ioo 0 π) (f : ℂ →ᵇ ℝ) {y : ℂ} (hy : y ∈ frontier (sector θ))
    (hy0 : y ≠ 0) : y ∈ Complex.slitPlane ∧ ∃ t : ℝ, y ^ ((π / θ : ℝ) : ℂ) = t ∧ bdry θ f t = f y := by
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [frontier_sector hθ] at hy
  rcases hy with h | ⟨-, h | h⟩
  · exact absurd h hy0
  · have hyr : y = (‖y‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I y, h]
      simp
    refine ⟨?_, ‖y‖ ^ (π / θ), ?_, ?_⟩
    · rw [Complex.mem_slitPlane_iff_arg]
      exact ⟨by rw [h]; exact Real.pi_ne_zero.symm, hy0⟩
    · conv_lhs => rw [hyr]
      exact pow_real hr.le _
    · rw [bdry_pow hθ f hr.le, ← hyr]
  · have hyr : y = (‖y‖ : ℂ) * Complex.exp (θ * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I y, h]
    refine ⟨?_, -(‖y‖ ^ (π / θ)), ?_, ?_⟩
    · rw [Complex.mem_slitPlane_iff_arg]
      exact ⟨by rw [h]; exact hθ.2.ne, hy0⟩
    · conv_lhs => rw [hyr]
      rw [pow_ray hθ hr, Complex.ofReal_neg]
    · rw [bdry_neg_pow hθ f hr, ← hyr]

/-! ## The harmonic function and its stopping -/

/-- A harmonic function on `ℍ` composed with `y ↦ y^p` is harmonic on the sector. -/
lemma harmonicOnNhd_comp_pow (hθ : θ ∈ Ioo 0 π) {Φ : ℂ → ℝ} (hΦ : HarmonicOnNhd Φ H) :
    HarmonicOnNhd (fun y => Φ (y ^ ((π / θ : ℝ) : ℂ))) (sector θ) := by
  intro y hy
  obtain ⟨R, hR, hRH⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H _ (pow_mem_H hθ hy)
  obtain ⟨F, hF, hFe⟩ := (hΦ.mono hRH).exists_analyticOnNhd_ball_re_eq
  have hpow := analyticAt_pow hθ hy (π / θ)
  have han : AnalyticAt ℂ (fun w => F (w ^ ((π / θ : ℝ) : ℂ))) y :=
    (hF _ (Metric.mem_ball_self hR)).comp_of_eq hpow rfl
  refine (harmonicAt_congr_nhds ?_).1 han.harmonicAt_re
  filter_upwards [hpow.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hR)] with w hw
  exact hFe hw

lemma measurable_poissonIntegral (φ : Lp ℝ ∞ (volume : Measure ℝ)) :
    Measurable (poissonIntegralH φ) := by
  have hP : Measurable (fun p : ℂ × ℝ => poissonKernelH p.1 p.2) := by
    unfold poissonKernelH
    fun_prop
  have h : StronglyMeasurable (fun p : ℂ × ℝ => poissonKernelH p.1 p.2 * (φ : ℝ → ℝ) p.2) :=
    hP.stronglyMeasurable.mul
      ((Lp.stronglyMeasurable φ).measurable.comp measurable_snd).stronglyMeasurable
  exact (h.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

end

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℂ} {θ : ℝ} {x : ℂ}

/-- The exit law of the sector as a Poisson integral on the line. -/
theorem integral_exitPoint_poisson (hθ : θ ∈ Ioo 0 π) (hB : IsPlanarBrownian 𝓕 B P)
    (hx : ∀ ω, B 0 ω = x) (hxG : x ∈ sector θ) (f : ℂ →ᵇ ℝ) :
    ∫ ω, f (exitPoint (sector θ) (B · ω)) ∂P =
      ∫ t, poissonKernelH (x ^ ((π / θ : ℝ) : ℂ)) t * bdry θ f t := by
  have hP := hB.isProbabilityMeasure
  have hg := continuous_bdry hθ f
  have hgm : MemLp (bdry θ f) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound hg.aestronglyMeasurable ‖f‖ (Eventually.of_forall (norm_bdry_le θ f))
  set φ : Lp ℝ ∞ (volume : Measure ℝ) := hgm.toLp _ with hφ
  have hφg : ⇑φ =ᵐ[volume] bdry θ f := hgm.coeFn_toLp
  set Φ := poissonIntegralH φ with hΦ
  set U : ℂ → ℝ := fun y => Φ (y ^ ((π / θ : ℝ) : ℂ)) with hU
  have hUm : Measurable U := by
    refine (measurable_poissonIntegral φ).comp ?_
    fun_prop
  have hUx : U x = ∫ t, poissonKernelH (x ^ ((π / θ : ℝ) : ℂ)) t * bdry θ f t := by
    refine integral_congr_ae ?_
    filter_upwards [hφg] with t ht
    rw [ht]
  have hfin := ae_exitTime_sector_lt_top hθ hB hx
  have hex := ae_exitPoint_sector hθ hB hx hxG
  set Xk : ℕ → Ω → ℂ := fun k ω => exitPoint (cut θ k) (B · ω) with hXk
  have hXkm : ∀ k, Measurable (Xk k) := fun k =>
    measurable_exitPoint hB.measurable' hB.continuous (isOpen_cut _ _)
  have hxk : ∀ᶠ k in atTop, x ∈ cut θ k := by
    filter_upwards [eventually_subset_cut hθ isCompact_singleton (singleton_subset_iff.2 hxG)]
      with k hk
    exact hk rfl
  have hmean : ∀ᶠ k in atTop, ∫ ω, U (Xk k ω) ∂P = U x := by
    filter_upwards [hxk, eventually_gt_atTop 0] with k hk hk0
    exact hB.integral_exitPoint_eq hx (isOpen_cut _ _) (isBounded_cut _ _) hk
      ((harmonicOnNhd_comp_pow hθ (harmonicOnNhd_poissonIntegralH φ)).mono
        (closure_cut_subset hθ hk0))
  have hXkG : ∀ k ω, exitTime (sector θ) (B · ω) < ⊤ → Xk k ω ∈ sector θ := by
    intro k ω hω
    by_cases hzk : (fun t => B t ω) 0 ∈ cut θ k
    · have hk0 : 0 < k := by
        have : (0 : ℝ) < k := (norm_nonneg _).trans_lt hzk.1
        exact_mod_cast this
      have hne : exitTime (cut θ k) (B · ω) ≠ ⊤ :=
        ne_top_of_le_ne_top hω.ne (exitTime_mono (cut_subset hθ k))
      exact closure_cut_subset hθ hk0
        (exitPoint_mem_closure (isOpen_cut _ _) (hB.continuous ω) hzk hne)
    · have h0 : exitTime (cut θ k) (B · ω) = 0 :=
        exitTime_eq_zero_of_not_mem (γ := (B · ω)) hzk
      simp only [hXk, exitPoint, h0, ENNReal.toNNReal_zero]
      simpa [hx ω] using hxG
  have hlim : Tendsto (fun k => ∫ ω, U (Xk k ω) ∂P) atTop
      (𝓝 (∫ ω, f (exitPoint (sector θ) (B · ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) (fun k => ?_)
      (integrable_const _) (fun k => ?_) ?_
    · exact (hUm.comp (hXkm k)).aestronglyMeasurable
    · filter_upwards [hfin] with ω hω
      rw [Real.norm_eq_abs]
      exact abs_poissonIntegralH_le φ (pow_mem_H hθ (hXkG k ω hω))
    · filter_upwards [hfin, hex] with ω hω hωe
      obtain ⟨hslit, t, hyt, hgt⟩ := exists_bdry_point hθ f hωe.1 hωe.2
      have hconv : Tendsto (fun k => Xk k ω) atTop (𝓝 (exitPoint (sector θ) (B · ω))) :=
        tendsto_exitPoint_exhaust (isOpen_cut θ) (cut_subset hθ)
          (fun K hK hKs => eventually_subset_cut hθ hK hKs) (hB.continuous ω) hω.ne
      have hpow : Tendsto (fun k => Xk k ω ^ ((π / θ : ℝ) : ℂ)) atTop (𝓝 (t : ℂ)) := by
        rw [← hyt]
        exact (continuousAt_id.cpow continuousAt_const hslit).tendsto.comp hconv
      have hwithin : Tendsto (fun k => Xk k ω ^ ((π / θ : ℝ) : ℂ)) atTop (𝓝[H] (t : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hpow, Eventually.of_forall fun k => pow_mem_H hθ (hXkG k ω hω)⟩
      rw [← hgt]
      exact (tendsto_poissonIntegralH hφg hg.continuousAt).comp hwithin
  have hconst : Tendsto (fun k => ∫ ω, U (Xk k ω) ∂P) atTop (𝓝 (U x)) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm hmean)
  rw [tendsto_nhds_unique hlim hconst, hUx]

/-! ## The two densities -/

lemma exitDens_real {p r : ℝ} (hr : 0 < r) (y : ℂ) :
    exitDens p (r : ℂ) y =
      p * r ^ (p - 1) * poissonKernelH (y ^ (p : ℂ)) (r ^ p) := by
  rw [exitDens, poissonKernelH, Complex.norm_of_nonneg hr.le, pow_real hr.le,
    congrFun (harm_eq_im p) y]
  ring

lemma exitDens_ray (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) (y : ℂ) :
    exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) y =
      π / θ * r ^ (π / θ - 1) * poissonKernelH (y ^ ((π / θ : ℝ) : ℂ)) (-(r ^ (π / θ))) := by
  rw [exitDens, poissonKernelH, norm_ray hr, pow_ray hθ hr, congrFun (harm_eq_im (π / θ)) y,
    Complex.ofReal_neg]
  ring

lemma exitDens_nonneg (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) (ξ : ℂ) :
    0 ≤ exitDens (π / θ) ξ y := by
  have h : 0 < harm (π / θ) y := by
    rw [congrFun (harm_eq_im (π / θ)) y]
    exact pow_mem_H hθ hy
  have hp := expo_pos hθ
  have hπ := Real.pi_pos
  unfold exitDens
  positivity

lemma measurable_exitDens (p : ℝ) (y : ℂ) : Measurable fun ξ : ℂ => exitDens p ξ y := by
  unfold exitDens
  fun_prop

/-- The two halves of the line, after `t = ±r^p`. -/
lemma integral_split {p : ℝ} (hp : 0 < p) {h : ℝ → ℝ} (hh : Integrable h) :
    ∫ t, h t = (∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * h (r ^ p)) +
      ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * h (-(r ^ p)) := by
  have h1 : ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * h (r ^ p) = ∫ t in Ioi (0 : ℝ), h t := by
    simpa only [smul_eq_mul] using integral_comp_rpow_Ioi_of_pos (g := h) hp
  have h2 : ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * h (-(r ^ p)) = ∫ t in Iic (0 : ℝ), h t := by
    have e := integral_comp_rpow_Ioi_of_pos (g := fun t => h (-t)) hp
    simp only [smul_eq_mul] at e
    rw [e, integral_comp_neg_Ioi, neg_zero]
  rw [h1, h2, add_comm, intervalIntegral.integral_Iic_add_Ioi hh.integrableOn hh.integrableOn]

/-- **C8a**, tested on bounded continuous functions. -/
theorem integral_exitPoint_sector (hθ : θ ∈ Ioo 0 π) (hB : IsPlanarBrownian 𝓕 B P)
    (hx : ∀ ω, B 0 ω = x) (hxG : x ∈ sector θ) (f : ℂ →ᵇ ℝ) :
    ∫ ω, f (exitPoint (sector θ) (B · ω)) ∂P =
      (∫ r in Ioi (0 : ℝ), exitDens (π / θ) (r : ℂ) x * f r) +
        ∫ r in Ioi (0 : ℝ), exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) x *
          f (r * Complex.exp (θ * Complex.I)) := by
  have hz := pow_mem_H hθ hxG
  have hint : Integrable fun t =>
      poissonKernelH (x ^ ((π / θ : ℝ) : ℂ)) t * bdry θ f t :=
    (integrable_poissonKernelH hz).mul_bdd (c := ‖f‖)
      (continuous_bdry hθ f).aestronglyMeasurable (Eventually.of_forall (norm_bdry_le θ f))
  rw [integral_exitPoint_poisson hθ hB hx hxG f, integral_split (expo_pos hθ) hint]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    simp only [bdry_pow hθ f hr.le, exitDens_real hr]
    ring
  · refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    simp only [bdry_neg_pow hθ f hr, exitDens_ray hθ hr]
    ring

lemma integrableOn_exitDens (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) :
    IntegrableOn (fun r : ℝ => exitDens (π / θ) (r : ℂ) y) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) y) (Ioi 0) := by
  have hp := expo_pos hθ
  have hz := pow_mem_H hθ hy
  have key : ∀ h : ℝ → ℝ, Integrable h →
      IntegrableOn (fun r : ℝ => π / θ * r ^ (π / θ - 1) * h (r ^ (π / θ))) (Ioi 0) := by
    intro h hh
    have e := (integrableOn_Ioi_comp_rpow_iff' h hp.ne').2 hh.integrableOn
    refine IntegrableOn.congr_fun (Integrable.const_mul e (π / θ)) (fun r _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · refine (key _ (integrable_poissonKernelH hz)).congr_fun (fun r (hr : 0 < r) => ?_)
      measurableSet_Ioi
    simp only [exitDens_real hr]
  · refine (key _ (integrable_poissonKernelH hz).comp_neg).congr_fun (fun r (hr : 0 < r) => ?_)
      measurableSet_Ioi
    simp only [exitDens_ray hθ hr]

/-- The integral against a density on a ray. -/
lemma integral_ray {d : ℝ → ℝ} (hd : Measurable d) (hd0 : ∀ r, 0 ≤ d r) {g : ℝ → ℂ}
    (hg : Measurable g) (f : ℂ →ᵇ ℝ) :
    ∫ y, f y ∂(((volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (d r)).map g) =
      ∫ r in Ioi (0 : ℝ), d r * f (g r) := by
  rw [integral_map hg.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hd0 r)]

/-- **C8a.** The exit law of the sector has on each of its two rays the density `J`. -/
theorem map_exitPoint_sector (hθ : θ ∈ Ioo 0 π) (hB : IsPlanarBrownian 𝓕 B P)
    (hx : ∀ ω, B 0 ω = x) (hxG : x ∈ sector θ) :
    P.map (fun ω => exitPoint (sector θ) (B · ω)) =
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r =>
            ENNReal.ofReal (exitDens (π / θ) (r : ℂ) x)).map (fun r : ℝ => (r : ℂ)) +
        ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r =>
            ENNReal.ofReal (exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) x)).map
          (fun r : ℝ => r * Complex.exp (θ * Complex.I)) := by
  have hP := hB.isProbabilityMeasure
  have hm : Measurable fun ω => exitPoint (sector θ) (B · ω) :=
    measurable_exitPoint hB.measurable' hB.continuous (isOpen_sector hθ)
  have hi := integrableOn_exitDens hθ hxG
  have := isFiniteMeasure_withDensity_ofReal hi.1.2
  have := isFiniteMeasure_withDensity_ofReal hi.2.2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hg1 : Measurable fun r : ℝ => (r : ℂ) := Complex.measurable_ofReal
  have hg2 : Measurable fun r : ℝ => (r : ℂ) * Complex.exp (θ * Complex.I) := hg1.mul_const _
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_add_measure (f.integrable _) (f.integrable _),
    integral_ray (d := fun r => exitDens (π / θ) (r : ℂ) x) ((measurable_exitDens _ _).comp hg1)
      (fun _ => exitDens_nonneg hθ hxG _) hg1,
    integral_ray (d := fun r => exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) x)
      ((measurable_exitDens _ _).comp hg2) (fun _ => exitDens_nonneg hθ hxG _) hg2,
    integral_exitPoint_sector hθ hB hx hxG f]

end MoT.Pf.S02_C8a
