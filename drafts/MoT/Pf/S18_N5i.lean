import MoT.Pf.S18_N5h
import MoT.Pf.S18_N5g
import InteractingSLE.Spec.Sec6.DrivingCriterion
import IGBlueprint.Lib.N27_1Fields

/-!
# 18.N18.5: the contacts of the two lines of a gate pair carry no length on the edge of a chart

The chart of the slit is read from the curve of the first line, so the length on the edge of a fixed chart is a measurable
family of measures indexed by that curve and the field. For the reference data this family has no mass on the contacts
(`ref_null`), and the lines of the gate pair agree with the reference lines inside every window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2
  IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N27_4Fin InteractingSLE MoT.Sfc MoT.Anc
open QuantumZipper (fwdMapInv fwdHull)
open scoped NNReal ENNReal

namespace MoT.Pf.S18_N5

attribute [local irreducible] chartOf

/-- Two stages with the same trace up to the time `q` have the same driving function up to `q`. -/
theorem stage_driver_eq {X Y : Stage} (hX : X.generated) (hY : Y.generated) (hXc : Continuous X.W)
    (hYc : Continuous Y.W) (hX0 : X.W 0 = 0) (hY0 : Y.W 0 = 0) {q : ℝ≥0} (hqX : (q : ℝ≥0∞) < X.life)
    (hqY : (q : ℝ≥0∞) < Y.life) (he : ∀ t ≤ q, X.η t = Y.η t) : ∀ t ≤ q, X.W t = Y.W t := by
  have h := InteractingSLE.Sec6.eqOn_of_fwdHull_eq (W := fun s : ℝ => X.W s.toNNReal)
    (W' := fun s : ℝ => Y.W s.toNNReal) (hXc.comp continuous_real_toNNReal) (hYc.comp continuous_real_toNNReal)
    (by rw [Real.toNNReal_zero]; exact hX0) (by rw [Real.toNNReal_zero]; exact hY0) (S := q) q.2 fun s hs => by
      have hsq : s.toNNReal ≤ q := Real.toNNReal_le_iff_le_coe.2 hs.2
      have h1 := InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hX.1
        ((ENNReal.coe_le_coe.2 hsq).trans_lt hqX)
      have h2 := InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hY.1
        ((ENNReal.coe_le_coe.2 hsq).trans_lt hqY)
      rw [Real.coe_toNNReal s hs.1] at h1 h2
      rw [h1, h2]
      congr 1
      exact image_congr fun t ht => he t (ht.2.trans hsq)
  intro t ht
  have := h (show (t : ℝ) ∈ Icc (0 : ℝ) q from ⟨t.2, NNReal.coe_le_coe.2 ht⟩)
  simpa only [Real.toNNReal_coe] using this

theorem chartOf_congr {D : Curve → ℝ≥0 → ℝ} (hgc : ∀ l, Continuous (D l)) {q : ℝ≥0} {l l' : Curve}
    (h : ∀ t ≤ q, D l t = D l' t) : chartOf D q l = chartOf D q l' := by
  have hu : uz D q l = uz D q l' := by
    refine IGBlueprint.Lib.N27_4.fwdMapInv_congr_Icc (drv_cont hgc _) (drv_cont hgc _) q.coe_nonneg fun s hs => ?_
    show D l s.toNNReal - D l 0 = D l' s.toNNReal - D l' 0
    rw [h _ (Real.toNNReal_le_iff_le_coe.2 hs.2), h 0 zero_le]
  funext w
  simp only [chartOf, hu]

/-- What is used of the stage of one line. -/
structure LineStage (D : Curve → ℝ≥0 → ℝ) (x : ℝ) (Γ : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (X : Stage) : Prop where
  cont : Continuous X.W
  zero : X.W 0 = 0
  gen : X.generated
  life : X.life = ζ
  trace : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → X.η t = Γ t - x
  path : X.path = curveOf x Γ ζ
  drive : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ X.life → D X.path t = X.W t
  slit : ∀ q : ℚ, 0 < q → (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < X.life →
    MapsTo X.η (Ioc 0 (q : ℝ).toNNReal) IGBlueprint.H → SlitAt X (q : ℝ).toNNReal

theorem line_stage {D : Curve → ℝ≥0 → ℝ} {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) {b : Steps} {x θ : ℝ}
    (hw : (b.word k x θ).ready)
    (hD : ∀ᵐ X ∂stageLaw k (b.word k x θ), ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ X.life → D X.path t = X.W t)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    {Γ : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} (hF : IsFlowLine k b.value b.changes x θ P h Γ ζ) :
    ∀ᵐ ω ∂P, ∃ X : Stage, LineStage D x (Γ ω) (ζ ω) X := by
  obtain ⟨-, X, -, -, -, -, hlaw, hae⟩ := flow_stage hk.1 hF
  have hS : ∀ᵐ Y ∂stageLaw k (b.word k x θ), (Continuous Y.W ∧ Y.W 0 = 0) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ Y.life → D Y.path t = Y.W t) ∧
      ∀ q : ℚ, 0 < q → (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < Y.life →
        MapsTo Y.η (Ioc 0 (q : ℝ).toNNReal) IGBlueprint.H → SlitAt Y (q : ℝ).toNNReal := by
    filter_upwards [stage_cont hk _ hw, hD, slit_at hk _ hw] with Y h1 h2 h3 using ⟨h1, h2, h3⟩
  rw [← hlaw.2] at hS
  filter_upwards [hae, ae_of_ae_map hlaw.1 hS] with ω h1 h2
  obtain ⟨-, hgen, hlife, htr, -⟩ := h1
  refine ⟨X ω, h2.1.1, h2.1.2, hgen, hlife, htr, ?_, h2.2.1, h2.2.2⟩
  rw [path_eq_ct hgen, hlife]
  exact ct_congr htr

/-- A conformal map of the half plane into the ball, used where the chart does not fit. -/
def dummy (z : ℂ) (r : ℝ) (w : ℂ) : ℂ := z + r * ((w - Complex.I) / (w + Complex.I))

theorem dummy_ne {w : ℂ} (hw : 0 < w.im) : w + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem dummy_diff (z : ℂ) (r : ℝ) : DifferentiableOn ℂ (dummy z r) IGBlueprint.H := by
  intro w hw
  have h : w + Complex.I ≠ 0 := dummy_ne hw
  unfold dummy
  exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact h))

theorem dummy_inj (z : ℂ) {r : ℝ} (hr : 0 < r) : InjOn (dummy z r) IGBlueprint.H := by
  intro a ha b hb h
  have h1 : (a - Complex.I) / (a + Complex.I) = (b - Complex.I) / (b + Complex.I) :=
    mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne') (add_left_cancel h)
  rw [div_eq_div_iff (dummy_ne ha) (dummy_ne hb)] at h1
  have h2 : (2 * Complex.I) * (a - b) = 0 := by linear_combination h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by simp))

theorem dummy_maps (z : ℂ) {r : ℝ} (hr : 0 < r) : MapsTo (dummy z r) IGBlueprint.H (Metric.ball z r) := by
  intro w hw
  have hw' : 0 < w.im := hw
  have h1 : ‖w - Complex.I‖ < ‖w + Complex.I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
    simp [Complex.normSq_apply]
    nlinarith
  rw [Metric.mem_ball, dist_eq_norm, dummy, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, norm_div]
  exact mul_lt_of_lt_one_right hr ((div_lt_one (norm_pos_iff.2 (dummy_ne hw'))).2 h1)

/-- An injective holomorphic map of the half plane with values in the closed ball has them in the ball. -/
theorem maps_ball_of_closed {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F IGBlueprint.H) (hi : InjOn F IGBlueprint.H)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (h : MapsTo F IGBlueprint.H (Metric.closedBall z r)) :
    MapsTo F IGBlueprint.H (Metric.ball z r) := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hc : IsPreconnected IGBlueprint.H := (convex_halfSpace_im_gt 0).isPreconnected
  rcases (hd.analyticOnNhd hH).is_constant_or_isOpen hc with ⟨w, hw⟩ | ho
  · have h1 : Complex.I ∈ IGBlueprint.H := show (0 : ℝ) < Complex.I.im by simp
    have h2 : 2 * Complex.I ∈ IGBlueprint.H := show (0 : ℝ) < (2 * Complex.I).im by simp
    have h3 := hi h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have h4 := congrArg Complex.im h3
    simp at h4
  · have h1 : F '' IGBlueprint.H ⊆ interior (Metric.closedBall z r) :=
      interior_maximal h.image_subset (ho _ Subset.rfl hH)
    rw [interior_closedBall z hr.ne'] at h1
    exact fun w hw => h1 (mem_image_of_mem F hw)

/-- The compact parts of the edge. -/
def inner (j : ℕ) : Set ℝ := Icc (-1 + 1 / ((j : ℝ) + 2)) (1 - 1 / ((j : ℝ) + 2))

theorem inner_sub (j : ℕ) : inner j ⊆ Ioo (-1) 1 := fun y hy => by
  have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem iUnion_inner : Ioo (-1 : ℝ) 1 ⊆ ⋃ j, inner j := by
  intro y hy
  have h : 0 < min (y + 1) (1 - y) := lt_min (by linarith [hy.1]) (by linarith [hy.2])
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
  refine mem_iUnion.2 ⟨n, ?_⟩
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 := min_le_left (y + 1) (1 - y)
  have h3 := min_le_right (y + 1) (1 - y)
  exact ⟨by linarith, by linarith⟩

theorem qLenOn_lt_top (γ : ℝ) (h : HField) {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ Ioo (-1) 1) :
    qLenOn γ (Ioo (-1) 1) h K < ⊤ := by
  unfold qLenOn
  split
  next H => exact H.choose_spec.2.1 K hK hKI
  next => simp

/-- **No length on a set which the kernel of the parts of the edge does not see.** -/
theorem null_of_parts {Y α : Type} [MeasurableSpace Y] [MeasurableSpace α] (len : α → Measure ℝ)
    (hlen : Measurable len) (hfin : ∀ a j, len a (inner j) < ⊤) (pos : α → ℝ → Y)
    (hpos : Measurable fun p : α × ℝ => pos p.1 p.2) :
    ∃ ν : ℕ → ℕ → Kernel α Y, (∀ j N, IsFiniteKernel (ν j N)) ∧
      ∀ a M, (∀ j N, ν j N a M = 0) → len a {y | y ∈ Ioo (-1) 1 ∧ pos a y ∈ M} = 0 := by
  classical
  have hm : ∀ j N, Measurable fun a => if len a (inner j) ≤ N then (len a).restrict (inner j) else 0 := by
    intro j N
    refine Measurable.ite (measurableSet_le ((Measure.measurable_coe measurableSet_Icc).comp hlen) measurable_const)
      (Measure.measurable_of_measurable_coe _ fun s hs => ?_) measurable_const
    simp_rw [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter measurableSet_Icc)).comp hlen
  let κ : ℕ → ℕ → Kernel α ℝ := fun j N => ⟨_, hm j N⟩
  have hκ : ∀ j N, IsFiniteKernel (κ j N) := fun j N => ⟨⟨N, ENNReal.natCast_lt_top N, fun a => by
    show (if len a (inner j) ≤ N then (len a).restrict (inner j) else 0) univ ≤ N
    split
    next h => rwa [Measure.restrict_apply_univ]
    next => simp⟩⟩
  have hsec : ∀ a, Measurable (pos a) := fun a => hpos.comp measurable_prodMk_left
  have hm' : ∀ j N, Measurable fun a => (κ j N a).map (pos a) := by
    intro j N
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have := hκ j N
    have h1 := Kernel.measurable_kernel_prodMk_left (κ := κ j N) (hpos hs)
    have e : (fun a => (κ j N a).map (pos a) s)
        = fun a => κ j N a (Prod.mk a ⁻¹' ((fun p => pos p.1 p.2) ⁻¹' s)) := by
      funext a
      rw [Measure.map_apply (hsec a) hs]
      rfl
    rw [e]
    exact h1
  refine ⟨fun j N => ⟨_, hm' j N⟩, fun j N => ?_, fun a M h => ?_⟩
  · have := hκ j N
    obtain ⟨C, hC, hb⟩ := (hκ j N).exists_univ_le
    refine ⟨⟨C, hC, fun a => ?_⟩⟩
    show (κ j N a).map (pos a) univ ≤ C
    rw [Measure.map_apply (hsec a) MeasurableSet.univ]
    exact hb a
  · have hj : ∀ j, len a ({y | pos a y ∈ M} ∩ inner j) = 0 := by
      intro j
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (hfin a j).ne
      have h1 : (κ j N a).map (pos a) M = 0 := h j N
      have h2 : κ j N a = (len a).restrict (inner j) := if_pos hN.le
      have h3 := le_antisymm ((Measure.le_map_apply (hsec a).aemeasurable M).trans h1.le) zero_le
      rw [h2] at h3
      exact le_antisymm ((Measure.le_restrict_apply _ _).trans h3.le) zero_le
    refine measure_mono_null (t := ⋃ j, {y | pos a y ∈ M} ∩ inner j) ?_ (measure_iUnion_null hj)
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (iUnion_inner hy.1)
    exact mem_iUnion.2 ⟨j, hy.2, hj⟩

/-- The chart of the slit followed by the fixed map, as a function of the curve. -/
def psi (D : Curve → ℝ≥0 → ℝ) (q : ℝ≥0) (x : ℝ) (m : ℂ → ℂ) (l : Curve) (w : ℂ) : ℂ := chartOf D q l (m w) + x

open Classical in
/-- `psi` where it maps into the ball, and the dummy map elsewhere. -/
def fitted (D : Curve → ℝ≥0 → ℝ) (q : ℝ≥0) (x : ℝ) (m : ℂ → ℂ) (z : ℂ) (r : ℝ) (l : Curve) : ℂ → ℂ :=
  if MapsTo (psi D q x m l) IGBlueprint.H (Metric.ball z r) then psi D q x m l else dummy z r

section

variable {D : Curve → ℝ≥0 → ℝ} (hgm : ∀ t, Measurable fun l => D l t) (hgc : ∀ l, Continuous (D l))
  {q : ℝ≥0} {x : ℝ} {m : ℂ → ℂ} (hmd : DifferentiableOn ℂ m IGBlueprint.H) (hmi : InjOn m IGBlueprint.H)
  (hmH : MapsTo m IGBlueprint.H IGBlueprint.H) {z : ℂ} {r : ℝ} (hr : 0 < r)

include hgc hmd hmH in
theorem psi_diff (l : Curve) : DifferentiableOn ℂ (psi D q x m l) IGBlueprint.H := by
  have h : DifferentiableOn ℂ (fun w => uz D q l (m w) + x) IGBlueprint.H :=
    ((uz_diff hgc q l).comp hmd hmH).add_const _
  refine h.congr fun w hw => ?_
  rw [psi, chartOf_eq q l (hmH hw)]

include hgc hmi hmH in
theorem psi_inj (l : Curve) : InjOn (psi D q x m l) IGBlueprint.H := by
  intro a ha b hb h
  have h1 := add_right_cancel h
  rw [chartOf_eq q l (hmH ha), chartOf_eq q l (hmH hb)] at h1
  exact hmi ha hb (uz_inj hgc q l (hmH ha) (hmH hb) h1)

include hgm hgc hmH in
theorem psi_meas {w : ℂ} (hw : w ∈ IGBlueprint.H) : Measurable fun l => psi D q x m l w := by
  have h : Measurable fun l => chartOf D q l (m w) :=
    (measurable_chartOf hgm hgc q).comp (measurable_prodMk_right (y := m w))
  exact h.add_const (x : ℂ)

include hgm hgc hmd hmi hmH hr in
theorem fits_meas : MeasurableSet {l | MapsTo (psi D q x m l) IGBlueprint.H (Metric.ball z r)} := by
  obtain ⟨S, hSH, hSc, hSd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace IGBlueprint.H).exists_countable_dense_subset
  have he : {l | MapsTo (psi D q x m l) IGBlueprint.H (Metric.ball z r)}
      = ⋂ w ∈ S, {l | psi D q x m l w ∈ Metric.closedBall z r} := by
    ext l
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h w hw => Metric.ball_subset_closedBall (h (hSH hw)), fun h => ?_⟩
    refine maps_ball_of_closed (psi_diff hgc hmd hmH l) (psi_inj hgc hmi hmH l) hr fun w hw => ?_
    have : (𝓝[S] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hSd hw)
    exact Metric.isClosed_closedBall.mem_of_tendsto
      (((psi_diff (x := x) (q := q) hgc hmd hmH l).continuousOn w hw).mono hSH).tendsto
      (eventually_nhdsWithin_of_forall fun v hv => h v hv)
  rw [he]
  exact MeasurableSet.biInter hSc fun w hw =>
    psi_meas hgm hgc hmH (hSH hw) Metric.isClosed_closedBall.measurableSet

include hgc hmd hmH in
theorem fitted_diff (l : Curve) : DifferentiableOn ℂ (fitted D q x m z r l) IGBlueprint.H := by
  classical
  unfold fitted
  split_ifs
  exacts [psi_diff hgc hmd hmH l, dummy_diff z r]

include hgc hmi hmH hr in
theorem fitted_inj (l : Curve) : InjOn (fitted D q x m z r l) IGBlueprint.H := by
  classical
  unfold fitted
  split_ifs
  exacts [psi_inj hgc hmi hmH l, dummy_inj z hr]

include hr in
theorem fitted_maps (l : Curve) : MapsTo (fitted D q x m z r l) IGBlueprint.H (Metric.ball z r) := by
  classical
  unfold fitted
  split_ifs with h
  exacts [h, dummy_maps z hr]

include hgm hgc hmd hmi hmH hr in
theorem fitted_meas {w : ℂ} (hw : w ∈ IGBlueprint.H) : Measurable fun l => fitted D q x m z r l w := by
  classical
  have he : (fun l => fitted D q x m z r l w)
      = fun l => if MapsTo (psi D q x m l) IGBlueprint.H (Metric.ball z r) then psi D q x m l w
        else dummy z r w := by
    funext l
    unfold fitted
    split_ifs <;> rfl
  rw [he]
  exact Measurable.ite (fits_meas hgm hgc hmd hmi hmH hr) (psi_meas hgm hgc hmH hw) measurable_const

end

/-- The chart change term of a family of charts is continuous and measurable in the parameter. -/
theorem corr_family {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (f : Ω → ℂ → ℂ)
    (hd : ∀ l, DifferentiableOn ℂ (f l) IGBlueprint.H) (hi : ∀ l, InjOn (f l) IGBlueprint.H)
    (hfm : ∀ w ∈ IGBlueprint.H, Measurable fun l => f l w) :
    (∀ l, ContinuousOn (corr γ (f l)) IGBlueprint.H) ∧
      ∀ w ∈ IGBlueprint.H, Measurable fun l => corr γ (f l) w := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨fun l => ?_, fun w hw => ?_⟩
  · refine continuousOn_const.mul (ContinuousOn.log ((hd l).deriv hH).continuousOn.norm fun w hw => ?_)
    exact norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hH (hd l) (hi l) hw)
  · have hlim : Measurable fun l => deriv (f l) w := by
      refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun l =>
        (n : ℂ) * (f l (w + (n : ℂ)⁻¹) - f l w)) (fun n => ?_) (tendsto_pi_nhds.2 fun l => ?_)
      · have h2 : w + (n : ℂ)⁻¹ ∈ IGBlueprint.H := by
          show 0 < (w + (n : ℂ)⁻¹).im
          have : ((n : ℂ)⁻¹).im = 0 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
          rw [Complex.add_im, this, add_zero]
          exact hw
        exact measurable_const.mul ((hfm _ h2).sub (hfm _ hw))
      · have hder := ((hd l).differentiableAt (hH.mem_nhds hw)).hasDerivAt
        have hn : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
          simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa [smul_eq_mul] using hder.hasFDerivAt.lim (1 : ℂ) hn
    exact measurable_const.mul (Real.measurable_log.comp hlim.norm)

/-- The length on an edge of a family of charts is measurable in the parameter and the field. -/
theorem len_family {Ω : Type} [MeasurableSpace Ω] {γ : ℝ}
    (hmeas : Measurable (qLenOn γ (Ioo (-1) 1) : HField → Measure ℝ)) (U : Window) (f : Ω → ℂ → ℂ)
    (hd : ∀ l, DifferentiableOn ℂ (f l) IGBlueprint.H) (hi : ∀ l, InjOn (f l) IGBlueprint.H)
    (hmaps : ∀ l, MapsTo (f l) IGBlueprint.H (U : Set ℂ)) (hfm : ∀ w ∈ IGBlueprint.H, Measurable fun l => f l w) :
    Measurable fun p : Ω × Fld U => qLenOn γ (Ioo (-1) 1) (chg γ hWin (f p.1) p.2) := by
  obtain ⟨hcont, hgm⟩ := corr_family γ f hd hi hfm
  have h := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := U) (V := hWin) f
    (fun l => corr γ (f l)) hd hi hmaps hfm hcont hgm
  exact hmeas.comp (h.comp measurable_swap)

/-- The length on the edge of the chart of the slit, followed by `m`, is measurable in the curve and the field. -/
theorem len_meas {D : Curve → ℝ≥0 → ℝ} (hgm : ∀ t, Measurable fun l => D l t) (hgc : ∀ l, Continuous (D l))
    {q : ℝ≥0} {x : ℝ} {m : ℂ → ℂ} (hmd : DifferentiableOn ℂ m IGBlueprint.H) (hmi : InjOn m IGBlueprint.H)
    (hmH : MapsTo m IGBlueprint.H IGBlueprint.H) {z : ℂ} {r : ℝ} (hr : 0 < r) {γ : ℝ}
    (hmeas : Measurable (qLenOn γ (Ioo (-1) 1) : HField → Measure ℝ)) :
    Measurable fun p : Curve × Fld (ballW z r) =>
      qLenOn γ (Ioo (-1) 1) (chg γ hWin (fitted D q x m z r p.1) p.2) :=
  len_family hmeas (ballW z r) (fitted D q x m z r) (fitted_diff hgc hmd hmH) (fitted_inj hgc hmi hmH hr)
    (fitted_maps hr) (fun _ => fitted_meas hgm hgc hmd hmi hmH hr)

/-- The times of a rider before `T` are the times of the line before `τ T`. -/
theorem rides_image {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (hτ : Rides a Γ ζ τ) {T : ℝ}
    (hT : T ∈ Ico (0 : ℝ) 1) : τ '' Ioc 0 T = Ioc 0 (τ T) := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hsub : ∀ u ∈ Ioc (0 : ℝ) T, u ∈ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1.le, hu.2.trans_lt hT.2⟩
  apply Set.Subset.antisymm
  · rintro - ⟨u, hu, rfl⟩
    exact ⟨by rw [← hτ.zero]; exact hτ.mono h0 (hsub u hu) hu.1, (hτ.mono.le_iff_le (hsub u hu) hT).2 hu.2⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := hτ.surj t ((ENNReal.coe_le_coe.2 ht.2).trans_lt (hτ.lt T hT))
    refine ⟨u, ⟨(hτ.mono.lt_iff_lt h0 hu).1 ?_, (hτ.mono.le_iff_le hu hT).1 ht.2⟩, rfl⟩
    rw [hτ.zero]
    exact ht.1

/-- A line stays in the half plane at its positive times before `τ T`, and its arc up to then is compact. -/
theorem rides_arc {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (hτ : Rides a Γ ζ τ) {T : ℝ}
    (hT : T ∈ Ico (0 : ℝ) 1) (hm : MapsTo a.pos (Ioc 0 T) IGBlueprint.H) {x : ℝ} (h0 : Γ 0 = x)
    (hc : ContinuousOn Γ {t | (t : ℝ≥0∞) ≤ ζ}) :
    (∀ t ∈ Ioc 0 (τ T), Γ t ∈ IGBlueprint.H) ∧ IsCompact (Γ '' Icc 0 (τ T)) ∧
      ∀ t ≤ τ T, Γ t ∈ IGBlueprint.H ∨ Γ t = x := by
  have h1 : ∀ t ∈ Ioc 0 (τ T), Γ t ∈ IGBlueprint.H := fun t ht => by
    rw [← rides_image hτ hT] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    rw [← hτ.pos u ⟨hu.1.le, hu.2.trans_lt hT.2⟩]
    exact hm hu
  refine ⟨h1, isCompact_Icc.image_of_continuousOn (hc.mono fun t ht => ?_), fun t ht => ?_⟩
  · exact (ENNReal.coe_le_coe.2 ht.2).trans (hτ.lt T hT).le
  · rcases (zero_le : 0 ≤ t).eq_or_lt with h | h
    · exact Or.inr (h ▸ h0)
    · exact Or.inl (h1 t ⟨h, ht⟩)

/-- The unzip map of the stage gives a chart of the slit of the passage. -/
theorem slit_chart {D : Curve → ℝ≥0 → ℝ} (hgc : ∀ l, Continuous (D l)) {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    {τ : ℝ → ℝ≥0} (hτ : Rides a Γ ζ τ) {x : ℝ} {X : Stage} (hX : LineStage D x Γ ζ X) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1)
    (q : ℚ) (hq : τ T = (q : ℝ).toNNReal) (hm : MapsTo a.pos (Ioc 0 T) IGBlueprint.H) :
    SlitChart a T fun w => chartOf D (q : ℝ).toNNReal (curveOf x Γ ζ) w + x := by
  have hT' : T ∈ Ico (0 : ℝ) 1 := ⟨hT.1.le, hT.2⟩
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hq0 : 0 < (q : ℝ).toNNReal := by
    rw [← hq, ← hτ.zero]
    exact hτ.mono h0 hT' hT.1
  have hqQ : 0 < q := by exact_mod_cast Real.toNNReal_pos.1 hq0
  have hqζ : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < ζ := hq ▸ hτ.lt T hT'
  have hqX : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := hX.life.symm ▸ hqζ
  have hη : ∀ t ≤ (q : ℝ).toNNReal, X.η t = Γ t - x := fun t ht =>
    hX.trace t ((ENNReal.coe_le_coe.2 ht).trans hqζ.le)
  have harc : ∀ t ∈ Ioc 0 (τ T), Γ t ∈ IGBlueprint.H := fun t ht => by
    rw [← rides_image hτ hT'] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    rw [← hτ.pos u ⟨hu.1.le, hu.2.trans_lt hT.2⟩]
    exact hm hu
  have hmaps : MapsTo X.η (Ioc 0 (q : ℝ).toNNReal) IGBlueprint.H := fun t ht => by
    rw [hη t ht.2]
    show 0 < (Γ t - x).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact harc t (hq ▸ ht)
  obtain ⟨F, hF, hFd, hFi, hFim, hFc, hFt, hFf⟩ := hX.slit q hqQ hqX hmaps
  have hag := chart_agree hgc hX.cont hX.zero (q := (q : ℝ).toNNReal)
    (fun t ht => hX.drive t ((ENNReal.coe_le_coe.2 ht).trans hqX.le)) hF hFc
  rw [hX.path] at hag
  have hHc : IGBlueprint.H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (α := ℝ) hz
  have hf : ∀ w ∈ {z : ℂ | 0 ≤ z.im}, chartOf D (q : ℝ).toNNReal (curveOf x Γ ζ) w + x = F w + x :=
    fun w hw => by rw [hag hw]
  have hpos : a.pos '' Ioc 0 T = (fun w => w + (x : ℂ)) '' (X.η '' Ioc 0 (q : ℝ).toNNReal) := by
    rw [← hq, ← rides_image hτ hT', image_image, image_image]
    refine image_congr fun u hu => ?_
    have h1 : τ u ≤ (q : ℝ).toNNReal := by
      have : τ u ∈ τ '' Ioc 0 T := mem_image_of_mem τ hu
      rw [rides_image hτ hT'] at this
      exact hq ▸ this.2
    rw [hτ.pos u ⟨hu.1.le, hu.2.trans_lt hT.2⟩, hη _ h1, sub_add_cancel]
  have hHx : (fun w => w + (x : ℂ)) '' IGBlueprint.H = IGBlueprint.H := by
    refine Set.Subset.antisymm ?_ fun w hw => ⟨w - x, ?_, sub_add_cancel _ _⟩
    · rintro - ⟨w, hw, rfl⟩
      show 0 < (w + (x : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hw
    · show 0 < (w - (x : ℂ)).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hw
  refine ⟨(hFd.add_const _).congr fun w hw => hf w (hHc hw), fun c hc d hd h => ?_, ?_,
    (hFc.add continuousOn_const).congr fun w hw => hf w hw, ?_, fun w => ?_⟩
  · replace h : F c + (x : ℂ) = F d + x := (hf c (hHc hc)).symm.trans (h.trans (hf d (hHc hd)))
    exact hFi hc hd (add_right_cancel h)
  · rw [image_congr fun w hw => hf w (hHc hw), hpos,
      show (fun w => F w + (x : ℂ)) '' IGBlueprint.H = (fun w => w + (x : ℂ)) '' (F '' IGBlueprint.H) from
        (image_image (fun w => w + (x : ℂ)) F IGBlueprint.H).symm, hFim, image_diff (add_left_injective (x : ℂ)), hHx]
  · have h1 := (Homeomorph.addRight (x : ℂ)).isClosedEmbedding.tendsto_cocompact.comp hFt
    refine h1.congr' ?_
    refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
    exact (hf w hw).symm
  · refine (hFf (w - x)).subset fun y hy => ?_
    have hy0 : (y : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
    have h1 : F y + x = w := (hf y hy0).symm.trans hy
    show F y = w - x
    rw [← h1, add_sub_cancel_right]

/-- **The contacts in one chart.** The lines `Γ`, `Δ` agree with other lines `α i`, `β i` inside the window `W i`, and the
length, which depends on the first line only through the chart, has no mass on the contacts of `α i` with `β i`. -/
theorem contacts_null {D : Curve → ℝ≥0 → ℝ} (hgc : ∀ l, Continuous (D l)) {a b : Passage} {Γ Δ : ℝ≥0 → ℂ}
    {ζ ξ : ℝ≥0∞} {τ ρ : ℝ → ℝ≥0} (hτ : Rides a Γ ζ τ) (hρ : Rides b Δ ξ ρ) {xf xs : ℝ} (hΓ0 : Γ 0 = xf)
    (hΔ0 : Δ 0 = xs) (hΓc : ContinuousOn Γ {t | (t : ℝ≥0∞) ≤ ζ}) (hΔc : ContinuousOn Δ {t | (t : ℝ≥0∞) ≤ ξ})
    {X : Stage} (hX : LineStage D xf Γ ζ X) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) {q : ℝ≥0} (hq : τ T = q)
    (hm : MapsTo a.pos (Ioc 0 T) IGBlueprint.H) (W : ℕ → Set ℂ) (hWo : ∀ i, IsOpen (W i))
    (hcov : ∀ S : Set ℂ, IsCompact S → S ⊆ IGBlueprint.H ∪ {(xf : ℂ), (xs : ℂ)} → ∃ i, S ⊆ W i)
    {α β : ℕ → ℝ≥0 → ℂ} {U V : ℕ → ℝ≥0∞} (hα : ∀ i, RLC.StoppedAgree (W i) Γ ζ (α i) (U i))
    (hβ : ∀ i, RLC.StoppedAgree (W i) Δ ξ (β i) (V i)) (hY : ∀ i, ∃ Y, LineStage D xf (α i) (U i) Y)
    (len : Curve → Measure ℝ) (hlen : ∀ l l', chartOf D q l = chartOf D q l' → len l = len l') (p : ℝ → ℂ)
    (hzero : ∀ i, len (curveOf xf (α i) (U i)) {y | y ∈ Ioo (-1 : ℝ) 1 ∧
      pt (chartOf D q (curveOf xf (α i) (U i)) (p y)) ∈ meet xf (α i) (β i) (U i) (V i)} = 0) :
    len (curveOf xf Γ ζ) {y | y ∈ Ioo (-1 : ℝ) 1 ∧ ∃ s ∈ gateVisits a b, s < T ∧
      chartOf D q (curveOf xf Γ ζ) (p y) + xf = a.pos s} = 0 := by
  have hT' : T ∈ Ico (0 : ℝ) 1 := ⟨hT.1.le, hT.2⟩
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  obtain ⟨harc, hcpt, hin⟩ := rides_arc hτ hT' hm hΓ0 hΓc
  have hqζ : (q : ℝ≥0∞) < ζ := hq ▸ hτ.lt T hT'
  set I : Set ℕ := {i | Γ '' Icc 0 q ⊆ W i} with hI
  have hchart : ∀ i ∈ I, chartOf D q (curveOf xf Γ ζ) = chartOf D q (curveOf xf (α i) (U i)) := by
    intro i hi
    obtain ⟨Y, hY⟩ := hY i
    obtain ⟨hqU, he⟩ := agree_upto (hWo i) (hα i) hΓc hqζ fun t ht => hi ⟨t, ⟨zero_le, ht⟩, rfl⟩
    have hqX : (q : ℝ≥0∞) < X.life := hX.life.symm ▸ hqζ
    have hqY : (q : ℝ≥0∞) < Y.life := hY.life.symm ▸ hqU
    have hW := stage_driver_eq hX.gen hY.gen hX.cont hY.cont hX.zero hY.zero hqX hqY fun t ht => by
      rw [hX.trace t ((ENNReal.coe_le_coe.2 ht).trans hqζ.le), hY.trace t ((ENNReal.coe_le_coe.2 ht).trans hqU.le),
        he t ht]
    refine chartOf_congr hgc fun t ht => ?_
    have h1 := hX.drive t ((ENNReal.coe_le_coe.2 ht).trans hqX.le)
    have h2 := hY.drive t ((ENNReal.coe_le_coe.2 ht).trans hqY.le)
    rw [hX.path] at h1
    rw [hY.path] at h2
    rw [h1, h2, hW t ht]
  refine measure_mono_null (t := ⋃ i ∈ I, {y | y ∈ Ioo (-1 : ℝ) 1 ∧
    pt (chartOf D q (curveOf xf (α i) (U i)) (p y)) ∈ meet xf (α i) (β i) (U i) (V i)}) ?_
    ((measure_biUnion_null_iff I.to_countable).2 fun i hi => by rw [hlen _ _ (hchart i hi)]; exact hzero i)
  rintro y ⟨hy, s, ⟨hs1, -, t, ht1, htm, hst⟩, hsT, he⟩
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs1.1.le, hs1.2⟩
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht1.1.le, ht1.2⟩
  obtain ⟨harc2, hcpt2, hin2⟩ := rides_arc hρ ht' htm hΔ0 hΔc
  have htξ : (ρ t : ℝ≥0∞) < ξ := hρ.lt t ht'
  have hsq : τ s ≤ q := hq ▸ (hτ.mono.le_iff_le hs' hT').2 hsT.le
  have hs0 : 0 < τ s := by rw [← hτ.zero]; exact hτ.mono h0 hs' hs1.1
  have ht0 : 0 < ρ t := by rw [← hρ.zero]; exact hρ.mono h0 ht' ht1.1
  have hsub : Γ '' Icc 0 q ∪ Δ '' Icc 0 (ρ t) ⊆ IGBlueprint.H ∪ {(xf : ℂ), (xs : ℂ)} := by
    rintro w (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact (hin u (hq ▸ hu.2)).imp_right Or.inl
    · exact (hin2 u hu.2).imp_right Or.inr
  obtain ⟨i, hi⟩ := hcov _ ((hq ▸ hcpt).union hcpt2) hsub
  have hiI : i ∈ I := subset_union_left.trans hi
  refine mem_iUnion₂.2 ⟨i, hiI, hy, ?_⟩
  obtain ⟨hqU, e1⟩ := agree_upto (hWo i) (hα i) hΓc hqζ fun u hu => hiI ⟨u, ⟨zero_le, hu⟩, rfl⟩
  obtain ⟨htV, e2⟩ := agree_upto (hWo i) (hβ i) hΔc htξ fun u hu => hi (Or.inr ⟨u, ⟨zero_le, hu⟩, rfl⟩)
  have hs2 : α i (τ s) = Γ (τ s) := (e1 _ hsq).symm
  refine ⟨τ s, ρ t, (ENNReal.coe_le_coe.2 hsq).trans_lt hqU, htV, hs0, ht0, fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
  · rw [← e1 u (hu.2.trans hsq)]
    exact harc u ⟨hu.1, hq.symm ▸ hu.2.trans hsq⟩
  · rw [← e2 u hu.2]
    exact harc2 u hu
  · rw [hs2, ← e2 _ le_rfl, ← hτ.pos s hs', ← hρ.pos t ht']
    exact hst
  · rw [← hchart i hiI, hs2, ← hτ.pos s hs', ← he, add_sub_cancel_right]

/-- **Claim R.** The contacts of the two lines of a gate pair carry no length on the edge of a chart of the slit of the
first line. The measurability of the length on an edge in the field is the clause of 3.A4 that is used. -/
theorem lineLengthNull {γ : ℝ} (hk : flowing (γ ^ 2))
    (hmeas : Measurable (qLenOn γ (Ioo (-1) 1) : HField → Measure ℝ)) : LineLengthNull γ := by
  classical
  intro e g hg
  have hk4 : γ ^ 2 ∈ Ioo (0 : ℝ) 4 := ⟨hk.1, hk.2⟩
  obtain ⟨D, hgm, hgc, hD⟩ := drive_of_trace hk4
  have hv : g.steps.valid := hg.1.1
  have := prob_steps hk hv
  obtain ⟨Γ, Δ, ζ, ξ, HL⟩ := exists_orderedLines hk hg
  have rx := ready_of_free hk.1 hv hg.1.2.2.1
  have ry := ready_of_free hk.1 hv hg.1.2.2.2
  let τ : HField → ℝ → ℝ≥0 := fun h => Classical.epsilon fun τ => Rides (g.first (γ ^ 2) h) (Γ h) (ζ h) τ
  let en : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let Q : ℕ → ℝ≥0 := fun n => ((en n : ℚ) : ℝ).toNNReal
  let T : HField → ℕ → ℝ := fun h n => if hh : ∃ u ∈ Ico (0 : ℝ) 1, τ h u = Q n then hh.choose else 0
  have hT : ∀ h n, T h n ∈ Ioo (0 : ℝ) 1 → τ h (T h n) = Q n := by
    intro h n hn
    by_cases hh : ∃ u ∈ Ico (0 : ℝ) 1, τ h u = Q n
    · have e1 : T h n = hh.choose := dif_pos hh
      rw [e1]
      exact hh.choose_spec.2
    · have e1 : T h n = 0 := dif_neg hh
      rw [e1] at hn
      exact absurd hn.1 (lt_irrefl _)
  have hτ : ∀ᵐ h ∂g.steps.law, Rides (g.first (γ ^ 2) h) (Γ h) (ζ h) (τ h) := by
    filter_upwards [HL.rides] with h hh using Classical.epsilon_spec hh.1
  have hX := line_stage hk4 rx (hD _ rx) (h := id) HL.first
  refine ⟨T, fun h n w => chartOf D (Q n) (curveOf g.x (Γ h) (ζ h)) w + g.x, ?_, ?_⟩
  · filter_upwards [hτ, hX] with h hτ hX
    obtain ⟨X, hX⟩ := hX
    refine ⟨fun n hn hm => slit_chart hgc hτ hX hn (en n) (hT h n hn) hm, fun s hs hm => ?_⟩
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hpc : ContinuousOn (g.first (γ ^ 2) h).pos (Ico 0 1) :=
      (hτ.path.comp hτ.cont fun u hu => hτ.lt u hu).congr fun u hu => hτ.pos u hu
    have hsH : (g.first (γ ^ 2) h).pos s ∈ IGBlueprint.H := hm ⟨hs.1, le_rfl⟩
    have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
    have h1 : ∀ᶠ u in 𝓝 s, (g.first (γ ^ 2) h).pos u ∈ IGBlueprint.H :=
      (hpc.continuousAt (Ico_mem_nhds hs.1 hs.2)).preimage_mem_nhds (hH.mem_nhds hsH)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
    set s' := min (s + δ / 2) ((s + 1) / 2) with hs'def
    have hss' : s < s' := lt_min (by linarith) (by linarith [hs.2])
    have hs'1 : s' < 1 := (min_le_right _ _).trans_lt (by linarith [hs.2])
    have hs'm : s' ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le.trans hss'.le, hs'1⟩
    have hlt : (τ h s : ℝ) < τ h s' := NNReal.coe_lt_coe.2 (hτ.mono hs' hs'm hss')
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hlt
    have hc0 : (0 : ℝ) ≤ c := (τ h s).2.trans hc1.le
    have hcc : ((c : ℝ).toNNReal : ℝ) = c := Real.coe_toNNReal _ hc0
    have hq1 : τ h s < (c : ℝ).toNNReal := NNReal.coe_lt_coe.1 (hcc.symm ▸ hc1)
    have hq2 : (c : ℝ).toNNReal < τ h s' := NNReal.coe_lt_coe.1 (hcc.symm ▸ hc2)
    obtain ⟨u, hu, hτu⟩ := hτ.surj _ ((ENNReal.coe_lt_coe.2 hq2).trans (hτ.lt s' hs'm))
    have hsu : s < u := (hτ.mono.lt_iff_lt hs' hu).1 (hτu ▸ hq1)
    have hus' : u < s' := (hτ.mono.lt_iff_lt hu hs'm).1 (hτu ▸ hq2)
    have hQn : Q (en.symm c) = (c : ℝ).toNNReal := by simp only [Q, Equiv.apply_symm_apply]
    have hex : ∃ v ∈ Ico (0 : ℝ) 1, τ h v = Q (en.symm c) := ⟨u, hu, hτu.trans hQn.symm⟩
    have hTu : T h (en.symm c) = u := by
      have e1 : T h (en.symm c) = hex.choose := dif_pos hex
      rw [e1]
      exact hτ.mono.injOn hex.choose_spec.1 hu (hex.choose_spec.2.trans (hτu.trans hQn.symm).symm)
    refine ⟨en.symm c, hTu.symm ▸ hsu, hTu.symm ▸ hu.2, fun v hv => ?_⟩
    rw [hTu] at hv
    rcases le_or_gt v s with h2 | h2
    · exact hm ⟨hv.1, h2⟩
    · refine hball ?_
      have h3 : v < s + δ := by
        have := (hv.2.trans_lt hus').trans_le (min_le_left _ _)
        linarith
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
  · intro n m hmd hmi hmH hmc _ z r hr
    have hW : LQGMetric.ZBAdmissible (ballW z r) :=
      LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball
    set μ := gffLaw (ballW z r) (fun _ => (0 : ℝ)) with hμ
    have : IsProbabilityMeasure μ :=
      IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hW locallyIntegrableOn_zero
    let m' : ℝ → ℂ := (Ioo (-1 : ℝ) 1).piecewise (fun y => m y) fun _ => 0
    have hm' : Measurable m' := by
      have h1 : ContinuousOn (fun y : ℝ => m y) (Ioo (-1) 1) :=
        hmc.comp Complex.continuous_ofReal.continuousOn fun y hy => Or.inr ⟨y, hy, rfl⟩
      exact h1.measurable_piecewise continuousOn_const measurableSet_Ioo
    let len : Curve × Fld (ballW z r) → Measure ℝ := fun p =>
      qLenOn γ (Ioo (-1) 1) (chg γ hWin (fitted D (Q n) g.x m z r p.1) p.2)
    have hlenm : Measurable len := len_meas hgm hgc hmd hmi hmH hr hmeas
    have : BorelSpace Sph := ⟨rfl⟩
    let pos : Curve × Fld (ballW z r) → ℝ → Sph := fun p y => pt (chartOf D (Q n) p.1 (m' y))
    have hposm : Measurable fun p : (Curve × Fld (ballW z r)) × ℝ => pos p.1 p.2 :=
      OnePoint.continuous_coe.measurable.comp ((measurable_chartOf hgm hgc (Q n)).comp
        ((measurable_fst.comp measurable_fst).prodMk (hm'.comp measurable_snd)))
    obtain ⟨ν, hνf, hν⟩ := null_of_parts len hlenm
      (fun p j => qLenOn_lt_top γ _ isCompact_Icc (inner_sub j)) pos hposm
    have hm'e : ∀ y ∈ Ioo (-1 : ℝ) 1, m' y = m y := fun y hy => piecewise_eq_of_mem _ _ _ hy
    -- the two lines, from left to right
    have hc := side_cases hk hg
    obtain ⟨x₂, θ₂, x₁, θ₁, hx, hθ, f2, f1, hwhich⟩ : ∃ x₂ θ₂ x₁ θ₁ : ℝ, x₂ < x₁ ∧ θ₁ < θ₂ ∧
        FreeAt g.steps (γ ^ 2) x₂ θ₂ ∧ FreeAt g.steps (γ ^ 2) x₁ θ₁ ∧
        (g.x = x₂ ∧ g.α = θ₂ ∧ g.y = x₁ ∧ g.β = θ₁ ∨ g.x = x₁ ∧ g.α = θ₁ ∧ g.y = x₂ ∧ g.β = θ₂) := by
      cases e
      · obtain ⟨h1, h2⟩ := hc.1 rfl
        exact ⟨g.y, g.β, g.x, g.α, h1, h2, hg.1.2.2.2, hg.1.2.2.1, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
      · obtain ⟨h1, h2⟩ := hc.2 rfl
        exact ⟨g.x, g.α, g.y, g.β, h1, h2, hg.1.2.2.1, hg.1.2.2.2, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨Γ₂, ζ₂, Γ₁, ζ₁, hF2, hF1, hlines⟩ : ∃ (Γ₂ : HField → ℝ≥0 → ℂ) (ζ₂ : HField → ℝ≥0∞)
        (Γ₁ : HField → ℝ≥0 → ℂ) (ζ₁ : HField → ℝ≥0∞),
        IsFlowLine (γ ^ 2) g.steps.value g.steps.changes x₂ θ₂ g.steps.law id Γ₂ ζ₂ ∧
        IsFlowLine (γ ^ 2) g.steps.value g.steps.changes x₁ θ₁ g.steps.law id Γ₁ ζ₁ ∧
        (g.x = x₂ ∧ g.y = x₁ ∧ Γ = Γ₂ ∧ ζ = ζ₂ ∧ Δ = Γ₁ ∧ ξ = ζ₁ ∨
          g.x = x₁ ∧ g.y = x₂ ∧ Γ = Γ₁ ∧ ζ = ζ₁ ∧ Δ = Γ₂ ∧ ξ = ζ₂) := by
      rcases hwhich with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
      · exact ⟨Γ, ζ, Δ, ξ, a1 ▸ a2 ▸ HL.first, a3 ▸ a4 ▸ HL.second, Or.inl ⟨a1, a3, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨Δ, ξ, Γ, ζ, a3 ▸ a4 ▸ HL.second, a1 ▸ a2 ▸ HL.first, Or.inr ⟨a1, a3, rfl, rfl, rfl, rfl⟩⟩
    have r2 := ready_of_free hk.1 hv f2
    have r1 := ready_of_free hk.1 hv f1
    have n2 := ae_nice hk hv (gff_law hv) (h := id) r2 hF2
    have n1 := ae_nice hk hv (gff_law hv) (h := id) r1 hF1
    obtain ⟨ε, hε, hworld⟩ := exists_ref_worlds hk hv hx f2 f1
    have hχ : 0 < chi (γ ^ 2) := Sec4.chiC_pos hk.1 hk.2
    have hl : 0 < lam (γ ^ 2) := N4_3.lam_pos hk.1
    have wl2 := ref_left_legal (b := g.steps) hx hk (θ := θ₂) hθ le_rfl (by rw [sub_self, zero_mul]; linarith)
    have wr1 := ref_right_legal (b := g.steps) hx hk (θ := θ₁) le_rfl hθ (by rw [sub_self, zero_mul]; linarith)
    have hR : ∀ i : ℕ, ∀ᵐ h ∂g.steps.law, ∃ (α₂ α₁ : ℝ≥0 → ℂ) (U₂ U₁ : ℝ≥0∞),
        RLC.StoppedAgree (win ε x₂ x₁ i) (Γ₂ h) (ζ₂ h) α₂ U₂ ∧
        RLC.StoppedAgree (win ε x₂ x₁ i) (Γ₁ h) (ζ₁ h) α₁ U₁ ∧
        (∃ Y, LineStage D x₂ α₂ U₂ Y) ∧ (∃ Y, LineStage D x₁ α₁ U₁ Y) ∧
        ∀ᵐ a ∂μ, ∀ j N, ν j N (curveOf x₂ α₂ U₂, a) (meet x₂ α₂ α₁ U₂ U₁) = 0 ∧
          ν j N (curveOf x₁ α₁ U₁, a) (meet x₁ α₁ α₂ U₁ U₂) = 0 := by
      intro i
      obtain ⟨P, S, hPp, -, hbP, -, hgff, hag⟩ := hworld i
      obtain ⟨α₂, U₂, hr2⟩ := N7_1L.exists_isFlowLine_pos hk.1 ref_valid (x := x₂) (θ := θ₂) hgff
      obtain ⟨α₁, U₁, hr1⟩ := N7_1L.exists_isFlowLine_pos hk.1 ref_valid (x := x₁) (θ := θ₁) hgff
      have s2 := line_stage hk4 (N5_2.ready_of_legal wl2) (hD _ (N5_2.ready_of_legal wl2)) (P := P) hr2
      have s1 := line_stage hk4 (N5_2.ready_of_legal wr1) (hD _ (N5_2.ready_of_legal wr1)) (P := P) hr1
      have z0 : ∀ᵐ h ∂P, ∀ j N : ℕ, ∀ᵐ a ∂μ,
          ν j N (curveOf x₂ (α₂ h) (U₂ h), a) (meet x₂ (α₂ h) (α₁ h) (U₂ h) (U₁ h)) = 0 ∧
          ν j N (curveOf x₁ (α₁ h) (U₁ h), a) (meet x₁ (α₁ h) (α₂ h) (U₁ h) (U₂ h)) = 0 := by
        refine ae_all_iff.2 fun j => ae_all_iff.2 fun N => ?_
        have := hνf j N
        exact ref_null hk hx hθ hgff hr2 hr1 μ (ν j N)
      filter_upwards [hbP.ae_le s2, hbP.ae_le s1, hbP.ae_le z0, hag x₂ θ₂ Γ₂ α₂ ζ₂ U₂ hF2 hr2,
        hag x₁ θ₁ Γ₁ α₁ ζ₁ U₁ hF1 hr1] with h s2 s1 z0 g2 g1
      exact ⟨α₂ h, α₁ h, U₂ h, U₁ h, g2, g1, s2, s1, ae_all_iff.2 fun j => ae_all_iff.2 fun N => z0 j N⟩
    filter_upwards [hτ, hX, HL.rides, HL.start, n2, n1, ae_all_iff.2 hR] with h hτ hX hrides hst n2 n1 hR
    obtain ⟨X, hX⟩ := hX
    obtain ⟨ρ, hρ⟩ := hrides.2
    intro hn hm hball Ω _ P Z hZ
    have hae : ∀ᵐ a ∂μ, qLenOn γ (Ioo (-1) 1)
        (chg γ hWin ((fun w => chartOf D (Q n) (curveOf g.x (Γ h) (ζ h)) w + g.x) ∘ m) a)
        {y | y ∈ Ioo (-1 : ℝ) 1 ∧ ∃ s ∈ gateVisits (g.first (γ ^ 2) h) (g.second (γ ^ 2) h),
          s < T h n ∧ chartOf D (Q n) (curveOf g.x (Γ h) (ζ h)) (m y) + g.x = (g.first (γ ^ 2) h).pos s} = 0 := by
      choose α₂ α₁ U₂ U₁ hag2 hag1 hY2 hY1 hzero using hR
      filter_upwards [ae_all_iff.2 hzero] with a ha
      have hfit : fitted D (Q n) g.x m z r (curveOf g.x (Γ h) (ζ h))
          = (fun w => chartOf D (Q n) (curveOf g.x (Γ h) (ζ h)) w + g.x) ∘ m := if_pos hball
      have hlen : ∀ l l', chartOf D (Q n) l = chartOf D (Q n) l' → len (l, a) = len (l', a) := by
        intro l l' e1
        have e2 : psi D (Q n) g.x m l = psi D (Q n) g.x m l' := by
          funext w
          simp only [psi, e1]
        have e3 : fitted D (Q n) g.x m z r l = fitted D (Q n) g.x m z r l' := by
          unfold fitted
          rw [e2]
        simp only [len, e3]
      have hz : ∀ (l : Curve) (M : Set Sph), (∀ j N, ν j N (l, a) M = 0) →
          len (l, a) {y | y ∈ Ioo (-1 : ℝ) 1 ∧ pt (chartOf D (Q n) l (m y)) ∈ M} = 0 := by
        intro l M h0
        refine measure_mono_null (fun y hy => ?_) (hν (l, a) M h0)
        refine ⟨hy.1, ?_⟩
        show pt (chartOf D (Q n) l (m' y)) ∈ M
        rw [hm'e y hy.1]
        exact hy.2
      have key := fun (xs : ℝ) (Δ' : ℝ≥0 → ℂ) (ξ' : ℝ≥0∞) (hρ' : Rides (g.second (γ ^ 2) h) Δ' ξ' ρ) =>
        contacts_null hgc (a := g.first (γ ^ 2) h) (Δ := Δ') (ξ := ξ') (xf := g.x) (xs := xs) hτ hρ'
      have hfin : len (curveOf g.x (Γ h) (ζ h), a)
          {y | y ∈ Ioo (-1 : ℝ) 1 ∧ ∃ s ∈ gateVisits (g.first (γ ^ 2) h) (g.second (γ ^ 2) h),
            s < T h n ∧ chartOf D (Q n) (curveOf g.x (Γ h) (ζ h)) (m y) + g.x = (g.first (γ ^ 2) h).pos s} = 0 := by
        rcases hlines with ⟨e1, e2, e3, e4, e5, e6⟩ | ⟨e1, e2, e3, e4, e5, e6⟩
        · refine key g.y (Δ h) (ξ h) hρ hst.1 hst.2.1 (by rw [e3, e4]; exact n2.reg.1)
            (by rw [e5, e6]; exact n1.reg.1) hX hn (hT h n hn) hm (win ε x₂ x₁) (win_open ε x₂ x₁)
            (fun S hS hsub => win_covers hε x₂ x₁ hS (by rwa [e1, e2] at hsub))
            (α := α₂) (β := α₁) (U := U₂) (V := U₁) (by rw [e3, e4]; exact hag2) (by rw [e5, e6]; exact hag1)
            (by rw [e1]; exact hY2) (fun l => len (l, a)) hlen (fun y => m y) fun i => ?_
          rw [e1]
          exact hz _ _ fun j N => (ha i j N).1
        · refine key g.y (Δ h) (ξ h) hρ hst.1 hst.2.1 (by rw [e3, e4]; exact n1.reg.1)
            (by rw [e5, e6]; exact n2.reg.1) hX hn (hT h n hn) hm (win ε x₂ x₁) (win_open ε x₂ x₁)
            (fun S hS hsub => win_covers hε x₂ x₁ hS (by rwa [e1, e2, pair_comm] at hsub))
            (α := α₁) (β := α₂) (U := U₁) (V := U₂) (by rw [e3, e4]; exact hag1) (by rw [e5, e6]; exact hag2)
            (by rw [e1]; exact hY1) (fun l => len (l, a)) hlen (fun y => m y) fun i => ?_
          rw [e1]
          exact hz _ _ fun j N => (ha i j N).2
      simp only [len, hfit] at hfin
      exact hfin
    rw [hμ, ← IGBlueprint.Lib.N27_1.map_eq_gffLaw_of hW locallyIntegrableOn_zero hZ] at hae
    exact ae_of_ae_map hZ.2.1.aemeasurable hae

end MoT.Pf.S18_N5
