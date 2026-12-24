import MoT.SrfMeas
import LQGMetric.Field.Measurable
import QuantumZipper.Proofs.LQG.BoundaryVague
import QuantumZipper.Proofs.LQG.LocalRule
import QuantumZipper.Proofs.Zipper.E1Glue
import IGBlueprint.Lib.N62_4ImReflection
import IGBlueprint.Lib.N76_1VagueLocal

/-!
Three tools for reading a boundary length through a change of coordinates: the smoothed lengths
are finite on compact sets, local vague limits on an open set of the line glue to one, and a
holomorphic injective map of a half disc that becomes real on the diameter extends by
reflection to a map that is injective on the diameter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1

/-! ## The smoothing test functions and the smoothed lengths -/

theorem contDiff_radial : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) radialMollifier := by
  have e : radialMollifier = fun z : ℂ => expNegInvGlue (1 - ‖z‖ ^ 2) := by
    funext z
    unfold radialMollifier expNegInvGlue
    by_cases h : ‖z‖ < 1
    · have : ¬ (1 - ‖z‖ ^ 2 ≤ 0) := by nlinarith [norm_nonneg z]
      rw [ite_eq_left h, ite_eq_right this]
    · have : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg z, not_lt.1 h]
      rw [ite_eq_right h, ite_eq_left this]
  rw [e]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem contDiff_edgeBump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) edgeBump := by
  unfold edgeBump
  exact (contDiff_radial.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _

theorem edgeBump_ne {z : ℂ} (hz : edgeBump z ≠ 0) : z ∈ Metric.closedBall (Complex.I / 2) (1 / 4) := by
  have h : ‖4 * (z - Complex.I / 2)‖ < 1 := by
    by_contra h
    refine hz ?_
    unfold edgeBump radialMollifier
    rw [ite_eq_right h, zero_div]
  rw [norm_mul, RCLike.norm_ofNat] at h
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith

/-- The centre of the disk after moving to `x` at scale `e^{-s}`. -/
def move (p : ℝ × ℝ) (z : ℂ) : ℂ := (p.2 : ℂ) + (Real.exp (-p.1) : ℂ) * z

theorem atScale_eq (p : ℝ × ℝ) (w : ℂ) :
    atScale edgeBump p.2 p.1 w = Real.exp p.1 ^ 2 • edgeBump (Real.exp p.1 • (w - p.2)) := by
  unfold atScale
  rw [Complex.real_smul, smul_eq_mul]

theorem move_of_ne {p : ℝ × ℝ} {w : ℂ} (h : atScale edgeBump p.2 p.1 w ≠ 0) :
    w ∈ move p '' Metric.closedBall (Complex.I / 2) (1 / 4) := by
  refine ⟨Real.exp p.1 • (w - p.2), edgeBump_ne fun h0 => h (by rw [atScale_eq, h0, smul_zero]), ?_⟩
  have e : (Real.exp (-p.1) : ℂ) * (Real.exp p.1 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  unfold move
  rw [Complex.real_smul, ← mul_assoc, e, one_mul, add_sub_cancel]

theorem move_mem {p : ℝ × ℝ} {z : ℂ} (hz : z ∈ Metric.closedBall (Complex.I / 2) (1 / 4)) :
    move p z ∈ (hWin : Set ℂ) := by
  have h1 : |(z - Complex.I / 2).im| ≤ 1 / 4 :=
    (Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using hz)
  have h2 : (z - Complex.I / 2).im = z.im - 1 / 2 := by simp
  rw [h2] at h1
  have h3 : 0 < z.im := by have := (abs_le.1 h1).1; linarith
  show 0 < (move p z).im
  have : (move p z).im = Real.exp (-p.1) * z.im := by
    unfold move
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
  rw [this]
  exact mul_pos (Real.exp_pos _) h3

theorem contDiff_atScale (p : ℝ × ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale edgeBump p.2 p.1) := by
  have e : atScale edgeBump p.2 p.1 =
      fun w => Real.exp p.1 ^ 2 • edgeBump (Real.exp p.1 • (w - p.2)) := funext (atScale_eq p)
  rw [e]
  exact (contDiff_edgeBump.comp ((contDiff_id.sub contDiff_const).const_smul _)).const_smul _

theorem iteratedFDeriv_atScale (p : ℝ × ℝ) (i : ℕ) (w : ℂ) :
    iteratedFDeriv ℝ i (atScale edgeBump p.2 p.1) w =
      Real.exp p.1 ^ 2 • (Real.exp p.1 ^ i •
        iteratedFDeriv ℝ i edgeBump (Real.exp p.1 • (w - p.2))) := by
  have hb : ContDiff ℝ (i : WithTop ℕ∞) edgeBump := contDiff_edgeBump.of_le (by exact_mod_cast le_top)
  have e : atScale edgeBump p.2 p.1 =
      fun w => Real.exp p.1 ^ 2 • (fun v => edgeBump (Real.exp p.1 • v)) (w - p.2) :=
    funext (atScale_eq p)
  have hg : ContDiff ℝ (i : WithTop ℕ∞) fun v : ℂ => edgeBump (Real.exp p.1 • v) :=
    hb.comp (contDiff_id.const_smul _)
  rw [e, iteratedFDeriv_const_smul_apply' (f := fun w : ℂ => edgeBump (Real.exp p.1 • (w - p.2)))
    (hg.comp (contDiff_id.sub contDiff_const)).contDiffAt,
    iteratedFDeriv_comp_sub' (f := fun v : ℂ => edgeBump (Real.exp p.1 • v))]
  show Real.exp p.1 ^ 2 • iteratedFDeriv ℝ i (fun v : ℂ => edgeBump (Real.exp p.1 • v)) (w - p.2) = _
  rw [iteratedFDeriv_comp_const_smul (Real.exp p.1) hb]

/-- A distribution applied to the moved smoothing function is continuous in the scale and the point. -/
theorem continuous_pair (h : HField) :
    Continuous fun p : ℝ × ℝ => h (asTest hWin (atScale edgeBump p.2 p.1)) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  let S := Metric.closedBall p₀ 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hmc : Continuous fun q : (ℝ × ℝ) × ℂ => move q.1 q.2 := by
    unfold move; fun_prop
  let K : Compacts ℂ := ⟨(fun q : (ℝ × ℝ) × ℂ => move q.1 q.2) ''
      (S ×ˢ Metric.closedBall (Complex.I / 2) (1 / 4)),
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image hmc⟩
  have hKU : (K : Set ℂ) ⊆ (hWin : Set ℂ) := by
    rintro _ ⟨q, hq, rfl⟩
    exact move_mem hq.2
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale edgeBump (x : ℝ × ℝ).2 (x : ℝ × ℝ).1) :=
    fun x => contDiff_atScale _
  have hK : ∀ x : S, ∀ y ∉ (K : Set ℂ), atScale edgeBump (x : ℝ × ℝ).2 (x : ℝ × ℝ).1 y = 0 := by
    intro x y hy
    by_contra hne
    obtain ⟨z, hz, rfl⟩ := move_of_ne hne
    exact hy ⟨(x.1, z), ⟨x.2, hz⟩, rfl⟩
  have hD : ∀ i : ℕ, Continuous fun q : S × ℂ =>
      iteratedFDeriv ℝ i (atScale edgeBump (q.1 : ℝ × ℝ).2 (q.1 : ℝ × ℝ).1) q.2 := by
    intro i
    simp_rw [iteratedFDeriv_atScale]
    have hs1 : Continuous fun q : S × ℂ => Real.exp (q.1 : ℝ × ℝ).1 :=
      Real.continuous_exp.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
    have harg : Continuous fun q : S × ℂ =>
        Real.exp (q.1 : ℝ × ℝ).1 • (q.2 - ((q.1 : ℝ × ℝ).2 : ℂ)) :=
      hs1.smul (continuous_snd.sub (Complex.continuous_ofReal.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))
    exact (hs1.pow 2).smul ((hs1.pow i).smul
      ((contDiff_edgeBump.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp harg))
  have hc := LQGMetric.continuous_testFamK K
    (fun (x : S) w => atScale edgeBump (x : ℝ × ℝ).2 (x : ℝ × ℝ).1 w) hs hK hD
  have e : (fun x : S => asTest hWin (atScale edgeBump (x : ℝ × ℝ).2 (x : ℝ × ℝ).1)) =
      TestFunction.ofSupportedInCLM ℝ hKU ∘ LQGMetric.testFamK K _ hs hK := by
    funext x
    have hex : ∃ φ : HTest, ∀ z, φ z = atScale edgeBump (x : ℝ × ℝ).2 (x : ℝ × ℝ).1 z :=
      ⟨TestFunction.ofSupportedInCLM ℝ hKU (LQGMetric.testFamK K _ hs hK x), fun _ => rfl⟩
    ext z
    exact Classical.epsilon_spec (p := fun φ : HTest => ∀ z, φ z =
      atScale edgeBump (x : ℝ × ℝ).2 (x : ℝ × ℝ).1 z) hex z
  have h2 : Continuous fun x : S => h (asTest hWin (atScale edgeBump (x : ℝ × ℝ).2 (x : ℝ × ℝ).1)) := by
    have h3 : Continuous fun x : S => asTest hWin (atScale edgeBump (x : ℝ × ℝ).2 (x : ℝ × ℝ).1) := by
      rw [e]; exact (TestFunction.ofSupportedInCLM ℝ hKU).continuous.comp hc
    exact (map_continuous h).comp h3
  exact (continuousOn_iff_continuous_domRestrict.2 h2).continuousAt
    (Metric.closedBall_mem_nhds _ one_pos)

/-! ## The smoothed lengths -/

theorem continuous_lenDens (γ : ℝ) (h : HField) :
    Continuous fun p : ℝ × ℝ => lenDens γ h p.1 p.2 := by
  unfold lenDens
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.add continuous_const))).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pair h)))

theorem measurable_lenDens (γ : ℝ) :
    Measurable fun p : (ℝ × ℝ) × HField => lenDens γ p.2 p.1.1 p.1.2 := by
  have h1 : Measurable fun p : (ℝ × ℝ) × HField =>
      p.2 (asTest hWin (atScale edgeBump p.1.2 p.1.1)) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (q : ℝ × ℝ) (h : HField) => h (asTest hWin (atScale edgeBump q.2 q.1)))
      (fun h => continuous_pair h) (fun q => LQGMetric.measurable_distOn_apply _)
  unfold lenDens
  exact (Real.measurable_exp.comp (measurable_const.mul
    ((measurable_fst.comp measurable_fst).add_const _))).mul
    (Real.measurable_exp.comp (measurable_const.mul h1))

/-- The density of the `n`-th smoothed length. -/
def appDens (γ : ℝ) (h : HField) (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x

theorem continuous_appDens (γ : ℝ) (h : HField) (n : ℕ) : Continuous (appDens γ h n) := by
  unfold appDens
  refine continuous_const.mul ?_
  have : Continuous (Function.uncurry fun (x s : ℝ) => lenDens γ h s x) :=
    (continuous_lenDens γ h).comp continuous_swap
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this _ _

theorem measurable_appDens (γ : ℝ) (n : ℕ) :
    Measurable fun p : HField × ℝ => appDens γ p.1 n p.2 := by
  have hn : (n : ℝ) ≤ 2 * n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  unfold appDens
  refine measurable_const.mul ?_
  simp_rw [intervalIntegral.integral_of_le hn]
  have hm : Measurable fun q : (HField × ℝ) × ℝ => lenDens γ q.1.1 q.2 q.1.2 :=
    (measurable_lenDens γ).comp ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem appDens_nonneg (γ : ℝ) (h : HField) (n : ℕ) (x : ℝ) : 0 ≤ appDens γ h n x := by
  unfold appDens
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) ?_
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact intervalIntegral.integral_nonneg (by linarith) fun s _ => by
    unfold lenDens; positivity

theorem lenSeq_eq (γ : ℝ) (h : HField) (j : ℕ) :
    lenSeq γ h j = volume.withDensity fun x => ENNReal.ofReal (appDens γ h (2 ^ j) x) := rfl

theorem finite_lenSeq (γ : ℝ) (h : HField) (j : ℕ) : IsFiniteMeasureOnCompacts (lenSeq γ h j) := by
  rw [lenSeq_eq]
  refine ⟨fun K hK => ?_⟩
  rw [withDensity_apply _ hK.measurableSet]
  obtain ⟨C, hC⟩ := (hK.image (continuous_appDens γ h (2 ^ j))).bddAbove
  refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun x hx =>
    ENNReal.ofReal_le_ofReal (hC ⟨x, hx, rfl⟩)) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-! ## Gluing vague limits on the line -/

theorem isVagueLimitOnR_of_local {I : Set ℝ} (hI : IsOpen I) {νs : ℕ → Measure ℝ}
    {μ : Measure ℝ} (hfin : ∀ k, IsFiniteMeasureOnCompacts (νs k))
    (hμ : ∀ K, IsCompact K → K ⊆ I → μ K < ⊤)
    (hloc : ∀ x ∈ I, ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧ W ⊆ I ∧
      QuantumZipper.IsVagueLimitOnR W νs (μ.restrict W)) :
    QuantumZipper.IsVagueLimitOnR I νs (μ.restrict I) := by
  refine ⟨?_, fun K hK hKI => lt_of_le_of_lt (Measure.restrict_apply_le _ _) (hμ K hK hKI), ?_⟩
  · rw [Measure.restrict_apply' hI.measurableSet, compl_inter_self, measure_empty]
  intro f hf hfc hfI
  choose! W hWo hxW hWI hW using hloc
  have hKc : IsCompact (tsupport f) := hfc
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun x : I => W x) (fun x => hWo x x.2)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hfI hy⟩, hxW y (hfI hy)⟩)
  set s : Fin t.card → Set ℝ := fun i => W ((t.equivFin.symm i).1.1) with hs
  have hso : ∀ i, IsOpen (s i) := fun i => hWo _ (t.equivFin.symm i).1.2
  have hcov : tsupport f ⊆ ⋃ i, s i := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    refine mem_iUnion.2 ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simp only [hs, Equiv.symm_apply_apply]
    exact hyx
  obtain ⟨φ, hφs, hφ1, -, hφc⟩ := exists_continuous_sum_one_of_isOpen_isCompact hso hKc hcov
  set g : Fin t.card → ℝ → ℝ := fun i y => φ i y * f y with hg
  have hgc : ∀ i, Continuous (g i) := fun i => (φ i).continuous.mul hf
  have hgs : ∀ i, HasCompactSupport (g i) := fun i => (hφc i).mul_right
  have hgW : ∀ i, tsupport (g i) ⊆ s i := fun i => (tsupport_mul_subset_left).trans (hφs i)
  have hgI : ∀ i, tsupport (g i) ⊆ I := fun i =>
    (hgW i).trans (hWI _ (t.equivFin.symm i).1.2)
  have hsum : f = fun y => ∑ i, g i y := by
    funext y
    simp only [hg, ← Finset.sum_mul]
    by_cases hy : y ∈ tsupport f
    · have := hφ1 hy
      rw [Finset.sum_apply] at this
      rw [this]; simp
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hzero : ∀ i, ∀ A : Set ℝ, tsupport (g i) ⊆ A → ∫ y in A, g i y ∂μ = ∫ y, g i y ∂μ :=
    fun i A hA => setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (hA h)
  have hlim : ∀ i, Tendsto (fun k => ∫ y, g i y ∂(νs k)) atTop (𝓝 (∫ y, g i y ∂μ)) := fun i => by
    have h := (hW _ (t.equivFin.symm i).1.2).2.2 (g i) (hgc i) (hgs i) (hgW i)
    rwa [hzero i _ (hgW i)] at h
  have hintμ : ∀ i, Integrable (g i) (μ.restrict I) := fun i =>
    IGBlueprint.Lib.N76_1VagueLocal.integrable_of_testFun (hgc i) (hgs i)
      (lt_of_le_of_lt (Measure.restrict_apply_le _ _) (hμ _ (hgs i) (hgI i)))
  have hR : ∫ y, f y ∂(μ.restrict I) = ∑ i, ∫ y, g i y ∂μ := by
    conv_lhs => rw [hsum]
    rw [integral_finsetSum _ fun i _ => hintμ i]
    exact Finset.sum_congr rfl fun i _ => hzero i I (hgI i)
  have hL : ∀ k, ∫ y, f y ∂(νs k) = ∑ i, ∫ y, g i y ∂(νs k) := fun k => by
    have := hfin k
    conv_lhs => rw [hsum]
    exact integral_finsetSum _ fun i _ => (hgc i).integrable_of_hasCompactSupport (hgs i)
  rw [hR]
  simp only [hL]
  exact tendsto_finsetSum _ fun i _ => hlim i

/-! ## Reflection across the real axis -/

local notation "QH" => QuantumZipper.H
theorem reflect_injOn {φ : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ φ (Metric.ball (x : ℂ) r ∩ QH))
    (hinj : InjOn φ (Metric.ball (x : ℂ) r ∩ QH))
    (hmaps : MapsTo φ (Metric.ball (x : ℂ) r ∩ QH) QH)
    (hlim : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r →
      Tendsto (fun z => (φ z).im) (𝓝[QH] (y : ℂ)) (𝓝 0)) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (Metric.ball (x : ℂ) r) ∧
      EqOn Φ φ (Metric.ball (x : ℂ) r ∩ QH) ∧
      (∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → (Φ y).im = 0) ∧
      InjOn (fun t : ℝ => (Φ t).re) (Ioo (x - r) (x + r)) := by
  obtain ⟨Φ, hΦd, hΦe, hΦr⟩ := IGBlueprint.Lib.N62_4.reflection_of_im_limit hr hd hlim
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → (Φ y).im = 0 := fun y hy =>
    hΦr _ hy (Complex.ofReal_im y)
  refine ⟨Φ, hΦd, hΦe, hreal, ?_⟩
  set B := Metric.ball (x : ℂ) r with hB
  have hconjB : ∀ z ∈ B, (starRingEnd ℂ) z ∈ B := fun z hz => by
    rw [hB, Metric.mem_ball] at hz ⊢
    rwa [← Complex.conj_ofReal x, Complex.dist_conj_conj]
  have hxB : (x : ℂ) ∈ B := Metric.mem_ball_self hr
  have han : AnalyticOnNhd ℂ Φ B := hΦd.analyticOnNhd Metric.isOpen_ball
  have hsym : ∀ z ∈ B, Φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Φ z) := by
    set Ψ : ℂ → ℂ := (starRingEnd ℂ) ∘ Φ ∘ (starRingEnd ℂ) with hΨ
    have hΨd : DifferentiableOn ℂ Ψ B := fun z hz => by
      have h := (hΦd.differentiableAt (Metric.isOpen_ball.mem_nhds (hconjB z hz))).conj_conj
      rw [Complex.conj_conj] at h
      exact h.differentiableWithinAt
    have hfreq : ∃ᶠ z in 𝓝[≠] (x : ℂ), Ψ z = Φ z := by
      have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht h => ht (Complex.ofReal_injective h))
      refine ht.frequently (Eventually.frequently ?_)
      have : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ B :=
        Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hxB)
      filter_upwards [nhdsWithin_le_nhds this] with t htB
      simp only [hΨ, Function.comp_apply, Complex.conj_ofReal]
      exact Complex.conj_eq_iff_im.2 (hreal t htB)
    have he := (hΨd.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq han
      (convex_ball _ _).isPreconnected hxB hfreq
    intro z hz
    have := he (hconjB z hz)
    simpa only [hΨ, Function.comp_apply, Complex.conj_conj] using this.symm
  intro t ht t' ht' htt
  have htB : ∀ u ∈ Ioo (x - r) (x + r), (u : ℂ) ∈ B := fun u hu => by
    rw [hB, Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  by_contra hne
  set w := Φ t with hw
  have hw' : Φ t' = w := Complex.ext (by simpa using htt.symm)
    (by rw [hw, hreal t (htB t ht), hreal t' (htB t' ht')])
  obtain ⟨U, V, hUo, hVo, htU, htV, hUV⟩ :=
    t2_separation (fun h => hne (Complex.ofReal_injective h) : (t : ℂ) ≠ t')
  -- near each of the two points the map is open
  have hopen : ∀ u ∈ Ioo (x - r) (x + r), ∀ O : Set ℂ, IsOpen O → (u : ℂ) ∈ O →
      Φ '' (O ∩ B) ∈ 𝓝 (Φ u) := by
    intro u hu O hO huO
    have hOB : O ∩ B ∈ 𝓝 (u : ℂ) := (hO.inter Metric.isOpen_ball).mem_nhds ⟨huO, htB u hu⟩
    rcases (han _ (htB u hu)).eventually_constant_or_nhds_le_map_nhds with hc | hm
    · exfalso
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem hc hOB)
      have h1 : (u : ℂ) + (ε / 2 : ℝ) * Complex.I ∈ Metric.ball (u : ℂ) ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have h2 : (u : ℂ) + (ε / 4 : ℝ) * Complex.I ∈ Metric.ball (u : ℂ) ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have m1 : (u : ℂ) + (ε / 2 : ℝ) * Complex.I ∈ B ∩ QH :=
        ⟨(hεs h1).2.2, by show 0 < ((u : ℂ) + (ε / 2 : ℝ) * Complex.I).im; simp; linarith⟩
      have m2 : (u : ℂ) + (ε / 4 : ℝ) * Complex.I ∈ B ∩ QH :=
        ⟨(hεs h2).2.2, by show 0 < ((u : ℂ) + (ε / 4 : ℝ) * Complex.I).im; simp; linarith⟩
      have := hinj m1 m2 (by
        rw [← hΦe m1, ← hΦe m2]
        exact (hεs h1).1.trans (hεs h2).1.symm)
      have := congrArg Complex.im this
      simp at this
      linarith
    · exact hm (image_mem_map hOB)
  have h1 := hopen t ht U hUo htU
  have h2 := hopen t' ht' V hVo htV
  rw [← hw] at h1
  rw [hw'] at h2
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h2)
  have hw0 : w.im = 0 := hreal t (htB t ht)
  have hwm : w + (ε / 2 : ℝ) * Complex.I ∈ Metric.ball w ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hwim : 0 < (w + (ε / 2 : ℝ) * Complex.I).im := by simp [hw0, hε]
  have hup : ∀ z ∈ B, Φ z = w + (ε / 2 : ℝ) * Complex.I → z ∈ B ∩ QH := by
    intro z hz he
    refine ⟨hz, ?_⟩
    show 0 < z.im
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hc : (starRingEnd ℂ) z ∈ B ∩ QH :=
        ⟨hconjB z hz, by show 0 < ((starRingEnd ℂ) z).im; rw [Complex.conj_im]; linarith⟩
      have h1 : 0 < (φ ((starRingEnd ℂ) z)).im := hmaps hc
      rw [← hΦe hc, hsym z hz, Complex.conj_im, he] at h1
      linarith
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)
      have h1 := hreal z.re (hzr ▸ hz)
      rw [← hzr, he] at h1
      linarith
    · exact h
  obtain ⟨⟨z1, ⟨hz1U, hz1B⟩, e1⟩, ⟨z2, ⟨hz2V, hz2B⟩, e2⟩⟩ := hεs hwm
  have m1 := hup z1 hz1B e1
  have m2 := hup z2 hz2B e2
  have : z1 = z2 := hinj m1 m2 (by rw [← hΦe m1, ← hΦe m2, e1, e2])
  exact Set.disjoint_left.1 hUV hz1U (this ▸ hz2V)

end MoT.Pf.S19_N1
