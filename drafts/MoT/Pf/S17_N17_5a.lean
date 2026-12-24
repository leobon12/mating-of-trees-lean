import MoT.SrfRad
import MoT.LevBasic
import QuantumZipper.Proofs.Probability.BMLLN

/-!
# N17.5, part 1: the two-sided Brownian path

`β q x = q₁(x⁺) + q₂(x⁻)` for two independent Brownian motions. The shift `β q (a + ·) - β q a` is
again such a path.
The two constructions of Wiener measure in the sources agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Pf.S17_N17_5a

theorem comap_coe_halfPath : (ContinuousMap.measurableSpace : MeasurableSpace HalfPath) =
    MeasurableSpace.comap (fun (f : HalfPath) (t : ℝ≥0) => f t) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup]
  exact iSup_congr fun t => by rw [MeasurableSpace.comap_comp]; rfl

theorem pre_wiener : IsPreBrownianReal (fun t (b : HalfPath) => b t) wiener :=
  isWiener_wiener.toIsPreBrownianReal

/-- A path whose finite-dimensional laws are Brownian has the Wiener law. -/
theorem map_eq_wiener {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → HalfPath} (hX : AEMeasurable X P)
    (h : IsPreBrownianReal (fun t ω => X ω t) P) : P.map X = wiener := by
  set c : HalfPath → ℝ≥0 → ℝ := fun f t => f t with hc
  have hcm : Measurable c := measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval _
  have h1 : IsProjectiveLimit (P.map fun ω => c (X ω)) (BrownianReal.projectiveFamily) := by
    intro I
    rw [AEMeasurable.map_map_of_aemeasurable (g := I.restrict) (f := fun ω => c (X ω))
      (Finset.measurable_restrict I).aemeasurable (hcm.comp_aemeasurable hX)]
    exact (h.hasLaw I).map_eq
  have h2 : IsProjectiveLimit (wiener.map c) (BrownianReal.projectiveFamily) := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hcm]
    exact (pre_wiener.hasLaw I).map_eq
  have he : P.map (fun ω => c (X ω)) = wiener.map c := h1.unique h2
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap c MeasurableSpace.pi] s := by
    rw [hc, ← comap_coe_halfPath]; exact hs
  obtain ⟨t, ht, rfl⟩ := hs'
  have := congrArg (fun m => m t) he
  rw [Measure.map_apply_of_aemeasurable (f := fun ω => c (X ω)) (hcm.comp_aemeasurable hX) ht,
    Measure.map_apply hcm ht] at this
  rw [Measure.map_apply_of_aemeasurable hX (hcm ht)]
  exact this

/-! ## The two constructions of Wiener measure -/

theorem lev_wiener_eq : MoT.Lev.wiener = wiener := by
  have hB := MoT.Lev.isBrownianReal_stdBM
  set P := LQGDimension.ExistAsm.stdP with hP
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have ham (s : ℝ≥0) : AEMeasurable (MoT.Lev.stdBM s) P := hB.toIsPreBrownianReal.aemeasurable s
  let Bm : ℝ≥0 → (ℕ → ℝ) → ℝ := fun s => (ham s).mk _
  have hBm (s : ℝ≥0) : Measurable (Bm s) := (ham s).measurable_mk
  let u : ℕ → ℝ≥0 → ℝ≥0 := fun n t => (⌊(t : ℝ) * (n + 1)⌋₊ : ℝ≥0) / (n + 1)
  have hu (t : ℝ≥0) : Tendsto (fun n => u n t) atTop (𝓝 t) := by
    have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (t : ℝ)) t.coe_nonneg).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine NNReal.tendsto_coe.1 (this.congr fun n => ?_)
    simp [u]
  have hG : ∀ᵐ ω ∂P, Continuous (fun t => MoT.Lev.stdBM t ω) ∧
      ∀ n k : ℕ, MoT.Lev.stdBM ((k : ℝ≥0) / (n + 1)) ω =
        Bm ((k : ℝ≥0) / (n + 1)) ω := by
    refine hB.cont.and (ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_)
    exact (ham _).ae_eq_mk
  obtain ⟨E, hEsub, hE, hE0⟩ : ∃ E : Set (ℕ → ℝ), (∀ ω ∈ E, Continuous
      (fun t => MoT.Lev.stdBM t ω) ∧ ∀ n k : ℕ, MoT.Lev.stdBM ((k : ℝ≥0) / (n + 1)) ω =
        Bm ((k : ℝ≥0) / (n + 1)) ω) ∧ MeasurableSet E ∧ ∀ᵐ ω ∂P, ω ∈ E := by
    obtain ⟨t, hsub, ht, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
    refine ⟨tᶜ, fun ω hω => ?_, ht.compl, measure_eq_zero_iff_ae_notMem.1 h0⟩
    by_contra h
    exact hω (hsub h)
  classical
  let g : (ℕ → ℝ) → HalfPath := fun ω =>
    if h : ω ∈ E then ⟨fun t => MoT.Lev.stdBM t ω, (hEsub ω h).1⟩ else 0
  have hg : Measurable g := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    refine measurable_of_tendsto_metrizable
      (f := fun n => E.indicator fun ω => Bm (u n t) ω)
      (fun n => (hBm _).indicator hE) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases h : ω ∈ E
    · simp only [indicator_of_mem h, g, dif_pos h, ContinuousMap.coe_mk]
      exact (((hEsub ω h).1.tendsto t).comp (hu t)).congr fun n => (hEsub ω h).2 n _
    · simp only [indicator_of_notMem h, g, dif_neg h, ContinuousMap.zero_apply]
      exact tendsto_const_nhds
  have hae : (fun ω => MoT.Lev.toC (MoT.Lev.path MoT.Lev.stdBM ω)) =ᵐ[P] g := by
    filter_upwards [hE0] with ω h
    have hc : Continuous (MoT.Lev.path MoT.Lev.stdBM ω) := (hEsub ω h).1
    simp only [g, dif_pos h, MoT.Lev.toC, dif_pos hc]
    rfl
  show P.map _ = wiener
  rw [Measure.map_congr hae]
  refine map_eq_wiener hg.aemeasurable (hB.toIsPreBrownianReal.congr fun t => ?_)
  filter_upwards [hE0] with ω h
  simp [g, dif_pos h]

/-! ## The two-sided path -/

/-- `q₁(x⁺) + q₂(x⁻)`. -/
def beta (q : HalfPath × HalfPath) (x : ℝ) : ℝ := q.1 x.toNNReal + q.2 (-x).toNNReal

def two : Measure (HalfPath × HalfPath) := wiener.prod wiener

instance : IsProbabilityMeasure two := by unfold two; infer_instance

theorem continuous_beta (q : HalfPath × HalfPath) : Continuous (beta q) := by
  unfold beta
  exact (q.1.continuous.comp continuous_real_toNNReal).add
    (q.2.continuous.comp (continuous_real_toNNReal.comp continuous_neg))

theorem measurable_beta : Measurable fun p : (HalfPath × HalfPath) × ℝ => beta p.1 p.2 := by
  have h : Measurable (Function.uncurry fun x (q : HalfPath × HalfPath) => beta q x) :=
    measurable_uncurry_of_continuous_of_measurable (fun q => continuous_beta q) fun x =>
      ((ContinuousMap.measurable_eval _).comp measurable_fst).add
        ((ContinuousMap.measurable_eval _).comp measurable_snd)
  exact h.comp measurable_swap

/-- The path read from the time `a`, forward and backward. -/
def theta (a : ℝ) (q : HalfPath × HalfPath) : HalfPath × HalfPath :=
  (⟨fun t => beta q (a + t) - beta q a,
      ((continuous_beta q).comp (by fun_prop)).sub continuous_const⟩,
    ⟨fun t => beta q (a - t) - beta q a,
      ((continuous_beta q).comp (by fun_prop)).sub continuous_const⟩)

theorem beta_theta (a x : ℝ) (q : HalfPath × HalfPath) :
    beta (theta a q) x = beta q (a + x) - beta q a := by
  show (beta q (a + x.toNNReal) - beta q a) + (beta q (a - (-x).toNNReal) - beta q a) = _
  rcases le_total 0 x with h | h
  · rw [Real.coe_toNNReal x h, Real.toNNReal_of_nonpos (neg_nonpos.2 h)]
    simp
  · rw [Real.toNNReal_of_nonpos h, Real.coe_toNNReal (-x) (neg_nonneg.2 h)]
    simp

theorem measurable_theta (a : ℝ) : Measurable (theta a) := by
  have h (x : ℝ) : Measurable fun q => beta q x :=
    measurable_beta.comp (measurable_id.prodMk measurable_const)
  refine Measurable.prodMk ?_ ?_ <;>
    exact ContinuousMap.measurable_iff_eval.2 fun t => (h _).sub (h _)

/-- The two coordinates as one Gaussian process. -/
def base : ℝ≥0 ⊕ ℝ≥0 → HalfPath × HalfPath → ℝ :=
  Sum.elim (fun t q => q.1 t) (fun t q => q.2 t)

theorem mp_fst : MeasurePreserving Prod.fst two wiener := by
  unfold two; exact measurePreserving_fst

theorem mp_snd : MeasurePreserving Prod.snd two wiener := by
  unfold two; exact measurePreserving_snd

theorem gauss_base : IsGaussianProcess base two := by
  classical
  refine ⟨fun I => ?_⟩
  set J : Finset ℝ≥0 := I.image (Sum.elim id id) with hJ
  have hJw : HasGaussianLaw (fun b : HalfPath => J.restrict fun t => b t) wiener :=
    pre_wiener.isGaussianProcess.hasGaussianLaw J
  have h1 : HasGaussianLaw (fun q : HalfPath × HalfPath => J.restrict fun t => q.1 t) two := by
    have hm : Measurable fun b : HalfPath => J.restrict fun t => b t :=
      measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _
    refine ⟨(hm.comp mp_fst.measurable).aemeasurable, ?_⟩
    have := hJw.isGaussian_map
    rw [← mp_fst.map_eq, Measure.map_map hm mp_fst.measurable] at this
    exact this
  have h2 : HasGaussianLaw (fun q : HalfPath × HalfPath => J.restrict fun t => q.2 t) two := by
    have hm : Measurable fun b : HalfPath => J.restrict fun t => b t :=
      measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _
    refine ⟨(hm.comp mp_snd.measurable).aemeasurable, ?_⟩
    have := hJw.isGaussian_map
    rw [← mp_snd.map_eq, Measure.map_map hm mp_snd.measurable] at this
    exact this
  have hi : IndepFun (fun q : HalfPath × HalfPath => J.restrict fun t => q.1 t)
      (fun q => J.restrict fun t => q.2 t) two :=
    indepFun_prod (X := fun b : HalfPath => J.restrict fun t => b t)
      (Y := fun b : HalfPath => J.restrict fun t => b t)
      (measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _)
      (measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _)
  have hmem (i : I) : Sum.elim id id i.1 ∈ J := Finset.mem_image_of_mem _ i.2
  let L : (J → ℝ) × (J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
    Sum.elim (fun _ => (ContinuousLinearMap.proj ⟨_, hmem i⟩).comp (ContinuousLinearMap.fst ℝ _ _))
      (fun _ => (ContinuousLinearMap.proj ⟨_, hmem i⟩).comp (ContinuousLinearMap.snd ℝ _ _)) i.1
  have he : (fun q => I.restrict fun i => base i q) =
      L ∘ fun q => (J.restrict fun t => q.1 t, J.restrict fun t => q.2 t) := by
    funext q i
    obtain ⟨i, hi⟩ := i
    cases i <;> rfl
  rw [he]
  exact (hi.hasGaussianLaw h1 h2).map L

/-- The covariance of `β`. -/
def K (x y : ℝ) : ℝ := (|x| + |y| - |x - y|) / 2

theorem min_toNNReal_add (x y : ℝ) : ((min x.toNNReal y.toNNReal : ℝ≥0) : ℝ) +
    ((min (-x).toNNReal (-y).toNNReal : ℝ≥0) : ℝ) = K x y := by
  unfold K
  rw [NNReal.coe_min, NNReal.coe_min, Real.coe_toNNReal', Real.coe_toNNReal',
    Real.coe_toNNReal', Real.coe_toNNReal']
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    rcases le_total x y with h | h <;>
    simp only [abs_of_nonneg, abs_of_nonpos, max_eq_left, max_eq_right, min_eq_left,
      min_eq_right, min_self, hx, hy, h, neg_nonneg, neg_nonpos, neg_le_neg_iff, sub_nonneg,
      sub_nonpos] <;> linarith

theorem memLp_fst (t : ℝ≥0) : MemLp (fun q : HalfPath × HalfPath => q.1 t) 2 two :=
  (gauss_base.hasGaussianLaw_eval (Sum.inl t)).memLp_two

theorem memLp_snd (t : ℝ≥0) : MemLp (fun q : HalfPath × HalfPath => q.2 t) 2 two :=
  (gauss_base.hasGaussianLaw_eval (Sum.inr t)).memLp_two

theorem memLp_beta (x : ℝ) : MemLp (fun q => beta q x) 2 two :=
  (memLp_fst _).add (memLp_snd _)

theorem integral_beta (x : ℝ) : ∫ q, beta q x ∂two = 0 := by
  have h1 : ∫ q, q.1 x.toNNReal ∂two = 0 := by
    rw [← pre_wiener.integral_eval x.toNNReal, ← mp_fst.map_eq]
    exact (integral_map mp_fst.aemeasurable
      (ContinuousMap.measurable_eval _).aestronglyMeasurable).symm
  have h2 : ∫ q, q.2 (-x).toNNReal ∂two = 0 := by
    rw [← pre_wiener.integral_eval (-x).toNNReal, ← mp_snd.map_eq]
    exact (integral_map mp_snd.aemeasurable
      (ContinuousMap.measurable_eval _).aestronglyMeasurable).symm
  unfold beta
  rw [integral_add ((memLp_fst _).integrable one_le_two) ((memLp_snd _).integrable one_le_two),
    h1, h2, add_zero]

theorem cov_beta (x y : ℝ) : cov[fun q => beta q x, fun q => beta q y; two] = K x y := by
  have h11 (s t : ℝ≥0) : cov[fun q : HalfPath × HalfPath => q.1 s, fun q => q.1 t; two]
      = (min s t : ℝ≥0) := by
    have := pre_wiener.covariance_eval s t
    rw [← mp_fst.map_eq, covariance_map_fun
      (ContinuousMap.measurable_eval _).aestronglyMeasurable
      (ContinuousMap.measurable_eval _).aestronglyMeasurable mp_fst.aemeasurable] at this
    exact this
  have h22 (s t : ℝ≥0) : cov[fun q : HalfPath × HalfPath => q.2 s, fun q => q.2 t; two]
      = (min s t : ℝ≥0) := by
    have := pre_wiener.covariance_eval s t
    rw [← mp_snd.map_eq, covariance_map_fun
      (ContinuousMap.measurable_eval _).aestronglyMeasurable
      (ContinuousMap.measurable_eval _).aestronglyMeasurable mp_snd.aemeasurable] at this
    exact this
  have h12 (s t : ℝ≥0) : cov[fun q : HalfPath × HalfPath => q.1 s, fun q => q.2 t; two] = 0 := by
    refine IndepFun.covariance_eq_zero ?_ (memLp_fst s) (memLp_snd t)
    exact indepFun_prod (X := fun b : HalfPath => b s) (Y := fun b : HalfPath => b t)
      (ContinuousMap.measurable_eval _) (ContinuousMap.measurable_eval _)
  change cov[(fun q : HalfPath × HalfPath => q.1 x.toNNReal) + fun q => q.2 (-x).toNNReal,
    (fun q : HalfPath × HalfPath => q.1 y.toNNReal) + fun q => q.2 (-y).toNNReal; two] = K x y
  rw [covariance_add_left (memLp_fst _) (memLp_snd _) ((memLp_fst _).add (memLp_snd _)),
    covariance_add_right (memLp_fst _) (memLp_fst _) (memLp_snd _),
    covariance_add_right (memLp_snd _) (memLp_fst _) (memLp_snd _), h11, h22, h12,
    covariance_comm, h12, add_zero, zero_add, min_toNNReal_add]

theorem cov_incr (a x y : ℝ) :
    cov[fun q => beta q x - beta q a, fun q => beta q y - beta q a; two] =
      K x y - K x a - K a y + K a a := by
  change cov[(fun q => beta q x) - fun q => beta q a,
    (fun q => beta q y) - fun q => beta q a; two] = _
  rw [covariance_sub_left (memLp_beta _) (memLp_beta _) ((memLp_beta _).sub (memLp_beta _)),
    covariance_sub_right (memLp_beta _) (memLp_beta _) (memLp_beta _),
    covariance_sub_right (memLp_beta _) (memLp_beta _) (memLp_beta _), cov_beta, cov_beta,
    cov_beta, cov_beta]
  ring

theorem gauss_theta (a : ℝ) : IsGaussianProcess
    (Sum.elim (fun t q => (theta a q).1 t) (fun t q => (theta a q).2 t)) two := by
  classical
  refine gauss_base.of_isGaussianProcess fun s => ?_
  have key (x : ℝ) : ∃ I : Finset (ℝ≥0 ⊕ ℝ≥0), ∃ L : (I → ℝ) →L[ℝ] ℝ,
      ∀ q, beta q x - beta q a = L (I.restrict fun i => base i q) := by
    let I : Finset (ℝ≥0 ⊕ ℝ≥0) := {Sum.inl x.toNNReal, Sum.inr (-x).toNNReal,
      Sum.inl a.toNNReal, Sum.inr (-a).toNNReal}
    let P (i : ℝ≥0 ⊕ ℝ≥0) (hi : i ∈ I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨i, hi⟩
    refine ⟨I, P (Sum.inl x.toNNReal) (by simp [I]) + P (Sum.inr (-x).toNNReal) (by simp [I])
      - (P (Sum.inl a.toNNReal) (by simp [I]) + P (Sum.inr (-a).toNNReal) (by simp [I])),
      fun q => rfl⟩
  cases s with
  | inl t => exact key (a + t)
  | inr t => exact key (a - t)

theorem measurePreserving_theta (a : ℝ) : MeasurePreserving (theta a) two two := by
  refine ⟨measurable_theta a, ?_⟩
  set X : ℝ≥0 → HalfPath × HalfPath → ℝ := fun t q => (theta a q).1 t
  set Y : ℝ≥0 → HalfPath × HalfPath → ℝ := fun t q => (theta a q).2 t
  have hXY : IsGaussianProcess (Sum.elim X Y) two := gauss_theta a
  have h0 (x : ℝ) : ∫ q, (beta q x - beta q a) ∂two = 0 := by
    rw [integral_sub ((memLp_beta _).integrable one_le_two)
      ((memLp_beta _).integrable one_le_two), integral_beta, integral_beta, sub_zero]
  have hX : IsPreBrownianReal X two := by
    refine IsGaussianProcess.isPreBrownianReal_of_covariance (hXY.comp_right Sum.inl)
      (fun t => h0 _) fun s t hst => ?_
    show cov[fun q => beta q (a + s) - beta q a, fun q => beta q (a + t) - beta q a; two] = s
    have hst' : (s : ℝ) ≤ t := hst
    rw [cov_incr]
    unfold K
    rw [show a + (s : ℝ) - (a + t) = -((t : ℝ) - s) by ring,
      show a + (s : ℝ) - a = s by ring, show a - (a + (t : ℝ)) = -(t : ℝ) by ring, sub_self,
      abs_neg, abs_neg, abs_of_nonneg (sub_nonneg.2 hst'), abs_of_nonneg s.coe_nonneg,
      abs_of_nonneg t.coe_nonneg, abs_zero]
    ring
  have hY : IsPreBrownianReal Y two := by
    refine IsGaussianProcess.isPreBrownianReal_of_covariance (hXY.comp_right Sum.inr)
      (fun t => h0 _) fun s t hst => ?_
    show cov[fun q => beta q (a - s) - beta q a, fun q => beta q (a - t) - beta q a; two] = s
    have hst' : (s : ℝ) ≤ t := hst
    rw [cov_incr]
    unfold K
    rw [show a - (s : ℝ) - (a - t) = (t : ℝ) - s by ring,
      show a - (s : ℝ) - a = -(s : ℝ) by ring, show a - (a - (t : ℝ)) = (t : ℝ) by ring, sub_self,
      abs_neg, abs_of_nonneg (sub_nonneg.2 hst'), abs_of_nonneg s.coe_nonneg,
      abs_of_nonneg t.coe_nonneg, abs_zero]
    ring
  have hXm : Measurable fun q => (theta a q).1 := (measurable_theta a).fst
  have hYm : Measurable fun q => (theta a q).2 := (measurable_theta a).snd
  have hi : IndepFun (fun q t => X t q) (fun q t => Y t q) two := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero hXY
      (fun t => ((ContinuousMap.measurable_eval t).comp hXm).aemeasurable)
      (fun t => ((ContinuousMap.measurable_eval t).comp hYm).aemeasurable) fun s t => ?_
    show cov[fun q => beta q (a + s) - beta q a, fun q => beta q (a - t) - beta q a; two] = 0
    rw [cov_incr]
    unfold K
    rw [show a + (s : ℝ) - (a - t) = (s : ℝ) + t by ring,
      show a + (s : ℝ) - a = s by ring, show a - (a - (t : ℝ)) = (t : ℝ) by ring, sub_self,
      abs_of_nonneg (add_nonneg s.coe_nonneg t.coe_nonneg), abs_of_nonneg s.coe_nonneg,
      abs_of_nonneg t.coe_nonneg, abs_zero]
    ring
  have hi' : IndepFun (fun q => (theta a q).1) (fun q => (theta a q).2) two := by
    rw [IndepFun_iff_Indep] at hi ⊢
    have e (f : HalfPath × HalfPath → HalfPath) :
        MeasurableSpace.comap f ContinuousMap.measurableSpace =
          MeasurableSpace.comap (fun q t => f q t) MeasurableSpace.pi := by
      rw [comap_coe_halfPath, MeasurableSpace.comap_comp]
      rfl
    rw [e (fun q => (theta a q).1), e (fun q => (theta a q).2)]
    exact hi
  have := (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hi'
  show two.map (fun q => ((theta a q).1, (theta a q).2)) = two
  rw [this, map_eq_wiener hXm.aemeasurable hX, map_eq_wiener hYm.aemeasurable hY]
  rfl

/-! ## Growth -/

/-- Zero at zero and sublinear growth, for both halves. -/
def Good (q : HalfPath × HalfPath) : Prop :=
  q.1 0 = 0 ∧ q.2 0 = 0 ∧ Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * q.1 t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * q.2 t) atTop (𝓝 0)

theorem ae_good_half : ∀ᵐ b ∂wiener, b 0 = 0 ∧
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * b t) atTop (𝓝 0) := by
  refine (pre_wiener.eval_zero_ae_eq_zero).and ?_
  exact QuantumZipper.BMLLN.ae_tendsto_div_atTop (B := fun t (b : HalfPath) => b t) isWiener_wiener

theorem ae_good : ∀ᵐ q ∂two, Good q := by
  have h1 := mp_fst.quasiMeasurePreserving.ae ae_good_half
  have h2 := mp_snd.quasiMeasurePreserving.ae ae_good_half
  filter_upwards [h1, h2] with q a b
  exact ⟨a.1, b.1, a.2, b.2⟩

end MoT.Pf.S17_N17_5a
