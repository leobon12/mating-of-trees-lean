import MoT.SrfMeas
import LQGMetric.Field.Measurable
import QuantumZipper.Proofs.LQG.BoundaryVague
import QuantumZipper.Proofs.Zipper.E1Glue

/-!
The boundary length of a half plane field on each of the two boundary rays is a measurable
function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_L1

/-! ## The smoothing test functions -/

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

theorem measurable_int (γ : ℝ) (j : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun h : HField => ∫ x, g x ∂lenSeq γ h j := by
  have e : (fun h : HField => ∫ x, g x ∂lenSeq γ h j) =
      fun h => ∫ x, appDens γ h (2 ^ j) x * g x := by
    funext h
    rw [lenSeq_eq, integral_withDensity_eq_integral_toReal_smul
      (continuous_appDens γ h _).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      show (ENNReal.ofReal (appDens γ h (2 ^ j) x)).toReal * g x = appDens γ h (2 ^ j) x * g x
      rw [ENNReal.toReal_ofReal (appDens_nonneg γ h _ x)])
  rw [e]
  exact ((measurable_appDens γ _).mul
    (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-! ## Cut offs of the punctured line -/

/-- A continuous function with compact support away from `0`, equal to `1` for
`1/(n+1) ≤ |x| ≤ n+1`. -/
def cut (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (min (2 * ((n : ℝ) + 1) * |x| - 1) ((n : ℝ) + 2 - |x|)))

theorem continuous_cut (n : ℕ) : Continuous (cut n) := by unfold cut; fun_prop

theorem cut_nonneg (n : ℕ) (x : ℝ) : 0 ≤ cut n x := le_max_left _ _

theorem cut_le_one (n : ℕ) (x : ℝ) : cut n x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cut_ne {n : ℕ} {x : ℝ} (hx : cut n x ≠ 0) :
    (2 * ((n : ℝ) + 1))⁻¹ ≤ |x| ∧ |x| ≤ (n : ℝ) + 2 := by
  have h : 0 < min 1 (min (2 * ((n : ℝ) + 1) * |x| - 1) ((n : ℝ) + 2 - |x|)) := by
    by_contra h
    exact hx (max_eq_left (not_lt.1 h))
  rw [lt_min_iff, lt_min_iff] at h
  obtain ⟨-, h1, h2⟩ := h
  have hp : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  refine ⟨?_, by linarith⟩
  rw [inv_le_iff_one_le_mul₀' hp]
  linarith

theorem tsupport_cut (n : ℕ) :
    tsupport (cut n) ⊆ {x | (2 * ((n : ℝ) + 1))⁻¹ ≤ |x| ∧ |x| ≤ (n : ℝ) + 2} :=
  closure_minimal (fun _ hx => cut_ne hx)
    ((isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const))

theorem hasCompactSupport_cut (n : ℕ) : HasCompactSupport (cut n) := by
  refine (isCompact_Icc (a := -((n : ℝ) + 2)) (b := (n : ℝ) + 2)).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => ?_
  exact abs_le.1 (tsupport_cut n hx).2

theorem tsupport_cut_compl (n : ℕ) : tsupport (cut n) ⊆ {0}ᶜ := by
  intro x hx h0
  rw [mem_singleton_iff] at h0
  have := (tsupport_cut n hx).1
  rw [h0, abs_zero] at this
  exact absurd this (not_le.2 (by positivity))

theorem cut_eq_one {n : ℕ} {x : ℝ} (h1 : ((n : ℝ) + 1)⁻¹ ≤ |x|) (h2 : |x| ≤ (n : ℝ) + 1) :
    cut n x = 1 := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [inv_le_iff_one_le_mul₀' hp] at h1
  have h3 : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) * |x| - 1 := by linarith
  have h4 : (1 : ℝ) ≤ (n : ℝ) + 2 - |x| := by linarith
  unfold cut
  rw [min_eq_left (le_min h3 h4), max_eq_right zero_le_one]

theorem eventually_cut {x : ℝ} (hx : x ≠ 0) : ∃ N : ℕ, ∀ n ≥ N, cut n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max |x| |x|⁻¹)
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.2 hn
  have h0 : 0 < |x| := abs_pos.2 hx
  refine cut_eq_one ?_ (((le_max_left _ _).trans hN).trans (by linarith))
  exact inv_le_of_inv_le₀ h0 ((le_max_right _ _).trans (hN.trans (by linarith)))

/-! ## The vague limit -/

/-- The smoothed lengths with the cut off `n`. -/
def cutSeq (γ : ℝ) (h : HField) (n j : ℕ) : Measure ℝ :=
  (lenSeq γ h j).withDensity fun x => ENNReal.ofReal (cut n x)

theorem int_cutSeq (γ : ℝ) (h : HField) (n j : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂cutSeq γ h n j = ∫ x, cut n x * f x ∂lenSeq γ h j := by
  rw [cutSeq, integral_withDensity_eq_integral_toReal_smul
    (continuous_cut n).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    show (ENNReal.ofReal (cut n x)).toReal * f x = cut n x * f x
    rw [ENNReal.toReal_ofReal (cut_nonneg n x)])

theorem finite_cutSeq (γ : ℝ) (h : HField) (n j : ℕ) : IsFiniteMeasureOnCompacts (cutSeq γ h n j) := by
  have := finite_lenSeq γ h j
  refine ⟨fun K hK => lt_of_le_of_lt ?_ (hK.measure_lt_top (μ := lenSeq γ h j))⟩
  rw [cutSeq, withDensity_apply _ hK.measurableSet]
  refine le_trans (setLIntegral_mono measurable_const fun x _ => ?_) (setLIntegral_one K).le
  exact ENNReal.ofReal_le_one.2 (cut_le_one n x)

/-- The countably many limits whose existence gives a vague limit. -/
def Good (γ : ℝ) (h : HField) : Prop :=
  (∀ n N m : ℕ, ∃ l, Tendsto (fun j => ∫ x, cut n x * QuantumZipper.BdryVague.testFam N m x ∂lenSeq γ h j) atTop (𝓝 l)) ∧
  ∀ n N : ℕ, ∃ l, Tendsto (fun j => ∫ x, cut n x * QuantumZipper.BdryVague.bump N x ∂lenSeq γ h j) atTop (𝓝 l)

theorem measurableSet_good (γ : ℝ) : MeasurableSet {h | Good γ h} := by
  have key : ∀ g : ℝ → ℝ, Measurable g →
      MeasurableSet {h : HField | ∃ l, Tendsto (fun j => ∫ x, g x ∂lenSeq γ h j) atTop (𝓝 l)} :=
    fun g hg => StronglyMeasurable.measurableSet_exists_tendsto
      (f := fun j (h : HField) => ∫ x, g x ∂lenSeq γ h j)
      fun j => (measurable_int γ j hg).stronglyMeasurable
  unfold Good
  refine MeasurableSet.inter (s₁ := {h : HField | ∀ n N m : ℕ, ∃ l, Tendsto (fun j => ∫ x,
    cut n x * QuantumZipper.BdryVague.testFam N m x ∂lenSeq γ h j) atTop (𝓝 l)})
    (s₂ := {h : HField | ∀ n N : ℕ, ∃ l, Tendsto (fun j => ∫ x,
    cut n x * QuantumZipper.BdryVague.bump N x ∂lenSeq γ h j) atTop (𝓝 l)}) ?_ ?_
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun N => MeasurableSet.iInter fun m =>
      key _ ((continuous_cut n).mul (QuantumZipper.BdryVague.continuous_testFam N m)).measurable
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun N =>
      key _ ((continuous_cut n).mul (QuantumZipper.BdryVague.continuous_bump N)).measurable

theorem good_of_vague {γ : ℝ} {h : HField} {ν : Measure ℝ}
    (hν : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν) : Good γ h := by
  have key : ∀ (n : ℕ) (g : ℝ → ℝ), Continuous g →
      ∃ l, Tendsto (fun j => ∫ x, cut n x * g x ∂lenSeq γ h j) atTop (𝓝 l) := fun n g hg =>
    ⟨_, hν.2.2 _ ((continuous_cut n).mul hg) (hasCompactSupport_cut n).mul_right
      (tsupport_mul_subset_left.trans (tsupport_cut_compl n))⟩
  exact ⟨fun n N m => key n _ (QuantumZipper.BdryVague.continuous_testFam N m),
    fun n N => key n _ (QuantumZipper.BdryVague.continuous_bump N)⟩

theorem vague_of_good {γ : ℝ} {h : HField} (hg : Good γ h) :
    ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν := by
  have H : ∀ n, ∃ ν, QuantumZipper.IsVagueLimitR (cutSeq γ h n) ν := fun n => by
    refine QuantumZipper.BdryVague.exists_isVagueLimitR_of_testFam (finite_cutSeq γ h n)
      (fun N m => ?_) (fun N => ?_)
    · simp only [int_cutSeq]; exact hg.1 n N m
    · simp only [int_cutSeq]; exact hg.2 n N
  refine QuantumZipper.E1.exists_isVagueLimitOnR_of_windows isOpen_compl_singleton
    (finite_lenSeq γ h) fun p q hpq => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x ∈ Icc p q, cut n x = 1 := by
    rcases (Icc p q).eq_empty_or_nonempty with he | hne
    · exact ⟨0, fun x hx => by rw [he] at hx; exact hx.elim⟩
    have h0 : (0 : ℝ) ∉ Icc p q := fun h0 => hpq h0 rfl
    have hpq' : p ≤ q := nonempty_Icc.1 hne
    have key : 0 < p ∨ q < 0 := by
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact h0 ⟨hc.1, hc.2⟩
    obtain ⟨δ, hδ, hδx⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc p q, δ ≤ |x| := by
      rcases key with hp | hq
      · exact ⟨p, hp, fun x hx => hx.1.trans (le_abs_self x)⟩
      · exact ⟨-q, neg_pos.2 hq, fun x hx => (neg_le_neg hx.2).trans (neg_le_abs x)⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max δ⁻¹ (max |p| |q|))
    have hδn : δ⁻¹ ≤ (n : ℝ) + 1 := ((le_max_left _ _).trans hn).trans (by linarith)
    refine ⟨n, fun x hx => cut_eq_one ((inv_le_of_inv_le₀ hδ hδn).trans (hδx x hx)) ?_⟩
    have h1 : |x| ≤ max |p| |q| := abs_le_max_abs_abs hx.1 hx.2
    exact h1.trans (((le_max_right _ _).trans hn).trans (by linarith))
  obtain ⟨ν, hlf, hν⟩ := H n
  refine ⟨ν.restrict (Ioo p q), ?_, fun K hK _ => ?_, fun f hf hfc hfs => ?_⟩
  · rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  · exact (Measure.restrict_apply_le _ _).trans_lt (hK.measure_lt_top (μ := ν))
  · have hz : ∀ x, x ∉ Ioo p q → f x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hfs h)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (hν f hf hfc).congr fun j => ?_
    rw [int_cutSeq]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show cut n x * f x = f x
    by_cases hx : x ∈ Ioo p q
    · rw [hn x (Ioo_subset_Icc_self hx), one_mul]
    · rw [hz x hx, mul_zero]

/-! ## Measurability of the length of an open set away from `0` -/

theorem lintegral_cut_qLen {γ : ℝ} {h : HField} (hg : Good γ h) {s : Set ℝ} (hs : MeasurableSet s)
    (hs0 : s ⊆ {0}ᶜ) (w : ℕ → ℝ → ℝ) (hwc : ∀ n, Continuous (w n)) (hwk : ∀ n, HasCompactSupport (w n))
    (hwt : ∀ n, tsupport (w n) ⊆ {0}ᶜ) (hw0 : ∀ n x, 0 ≤ w n x) (hwm : ∀ x, Monotone fun n => w n x)
    (hws : ∀ x, ⨆ n, ENNReal.ofReal (w n x) = s.indicator 1 x) :
    qLen γ h s = ⨆ n, ENNReal.ofReal (limUnder atTop fun j => ∫ x, w n x ∂lenSeq γ h j) := by
  have hex := vague_of_good hg
  have hq : qLen γ h = hex.choose := by
    unfold qLen qLenOn
    rw [dite_eq_left hex]
  have hν := hex.choose_spec
  rw [hq]
  have hfin : ∀ n, ∫⁻ x, ENNReal.ofReal (w n x) ∂hex.choose =
      ENNReal.ofReal (limUnder atTop fun j => ∫ x, w n x ∂lenSeq γ h j) := fun n => by
    have h1 := hν.2.2 _ (hwc n) (hwk n) (hwt n)
    rw [h1.limUnder_eq]
    have hK : hex.choose (tsupport (w n)) < ⊤ := hν.2.1 _ (hwk n) (hwt n)
    have hint : Integrable (w n) hex.choose := by
      refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1 ?_
      have : IsFiniteMeasure (hex.choose.restrict (tsupport (w n))) := isFiniteMeasure_restrict.2 hK.ne
      obtain ⟨C, hC⟩ := (hwk n).exists_bound_of_continuous (hwc n)
      exact Integrable.of_bound (hwc n).aestronglyMeasurable C (ae_of_all _ hC)
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (hw0 n))).symm
  rw [← lintegral_indicator_one hs, ← funext hws,
    lintegral_iSup (fun n => (hwc n).measurable.ennreal_ofReal)
      (fun a b hab x => ENNReal.ofReal_le_ofReal (hwm x hab))]
  simp only [hfin]

theorem measurable_qLen_of_approx (γ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hs0 : s ⊆ {0}ᶜ)
    (w : ℕ → ℝ → ℝ) (hwc : ∀ n, Continuous (w n)) (hwk : ∀ n, HasCompactSupport (w n))
    (hwt : ∀ n, tsupport (w n) ⊆ {0}ᶜ) (hw0 : ∀ n x, 0 ≤ w n x) (hwm : ∀ x, Monotone fun n => w n x)
    (hws : ∀ x, ⨆ n, ENNReal.ofReal (w n x) = s.indicator 1 x) :
    Measurable fun h => qLen γ h s := by
  have e : (fun h => qLen γ h s) = fun h => if Good γ h then
      ⨆ n, ENNReal.ofReal (limUnder atTop fun j => ∫ x, w n x ∂lenSeq γ h j) else 0 := by
    funext h
    split_ifs with hg
    · exact lintegral_cut_qLen hg hs hs0 w hwc hwk hwt hw0 hwm hws
    · have : ¬ ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν := fun ⟨_, hν⟩ =>
        hg (good_of_vague hν)
      unfold qLen qLenOn
      rw [dite_eq_right this]
      rfl
  rw [e]
  refine Measurable.ite (measurableSet_good γ) (Measurable.iSup fun n => ?_) measurable_const
  refine ENNReal.measurable_ofReal.comp ?_
  exact measurable_limUnder fun j => measurable_int γ j (hwc n).measurable

end MoT.Pf.S27_L1
