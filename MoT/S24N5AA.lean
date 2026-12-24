import MoT.S02C10BA
import MoT.S02CEB
import MoT.S04B1E

/-!
# 24.N5a, part A: the killed motion: Markov property, one-point density, scaling

* `lint_stop_incr`: under planar Wiener measure the path up to `T` and the increments afterwards are independent, the latter again Brownian.
* `lint_scl`: planar Wiener measure is invariant under Brownian scaling.
* `killed_one`: the last point of the killed motion has the density `coneKernel` (2.C2).
* `killedInt_markov`, `killedInt_scale`: the Markov property and the scaling of `killedInt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.S02CE InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.Pf.S02_C2i MoT.S02C10B

/-- The paths in the plane. -/
abbrev PathC : Type := C(ℝ≥0, ℂ)

/-- The path stopped at `T`. -/
def stopC (T : ℝ≥0) (w : PathC) : PathC := ⟨fun u => w (min u T), by fun_prop⟩

/-- The increments after `T`. -/
def incrC (T : ℝ≥0) (w : PathC) : PathC := ⟨fun u => w (T + u) - w T, by fun_prop⟩

/-- Brownian scaling of a path: `u ↦ c w(u/c²)`. -/
def scl (c : ℝ≥0) (w : PathC) : PathC := ⟨fun u => ((c : ℝ) : ℂ) * w (u / c ^ 2), by fun_prop⟩

lemma measurable_evalC (t : ℝ≥0) : Measurable fun w : PathC => w t := ContinuousMap.measurable_eval t

lemma measurable_stopC (T : ℝ≥0) : Measurable (stopC T) := ContinuousMap.measurable_iff_eval.2 fun _ => measurable_evalC _

lemma measurable_incrC (T : ℝ≥0) : Measurable (incrC T) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (measurable_evalC _).sub (measurable_evalC _)

lemma measurable_scl (c : ℝ≥0) : Measurable (scl c) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (measurable_evalC _).const_mul _

lemma lint_wienerC {F : PathC → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂wienerC = ∫⁻ a, ∫⁻ b, F (toCx (a, b)) ∂Lev.wiener ∂Lev.wiener := by
  have h : wienerC = WW.map toCx := rfl
  rw [h, lintegral_map hF measurable_toCx]
  exact lintegral_prod _ (hF.comp measurable_toCx).aemeasurable

/-- Markov property of planar Wiener measure at a fixed time. -/
theorem lint_stop_incr (T : ℝ≥0) {F : PathC × PathC → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (stopC T w, incrC T w) ∂wienerC = ∫⁻ w, ∫⁻ w', F (stopC T w, w') ∂wienerC ∂wienerC := by
  have m1 : Measurable fun w => F (stopC T w, incrC T w) := hF.comp ((measurable_stopC T).prodMk (measurable_incrC T))
  have m2 : Measurable fun w => ∫⁻ w', F (stopC T w, w') ∂wienerC := hF.lintegral_prod_right'.comp (measurable_stopC T)
  have e1 : ∀ a b, stopC T (toCx (a, b)) = toCx (S04L1.stopPath T a, S04L1.stopPath T b) := fun a b => by
    ext u; rw [toCx_apply]; exact toCx_apply _ _
  have e2 : ∀ a b, incrC T (toCx (a, b)) = toCx (S04L1.incr T a, S04L1.incr T b) := fun a b => by
    ext u
    rw [toCx_apply]
    change toCx (a, b) (T + u) - toCx (a, b) T = _
    rw [toCx_apply, toCx_apply]
    simp only [S04L1.incr, ContinuousMap.coe_mk]
    push_cast; ring
  -- a function of four real paths
  set G : (HalfPath × HalfPath) × (HalfPath × HalfPath) → ℝ≥0∞ := fun q => F (toCx (q.1.1, q.2.1), toCx (q.1.2, q.2.2)) with hG
  have mG : Measurable G := by
    refine hF.comp ((measurable_toCx.comp ?_).prodMk (measurable_toCx.comp ?_))
    · exact measurable_fst.fst.prodMk measurable_snd.fst
    · exact measurable_fst.snd.prodMk measurable_snd.snd
  rw [lint_wienerC m1, lint_wienerC m2]
  have s1 : ∀ a, ∫⁻ b, F (stopC T (toCx (a, b)), incrC T (toCx (a, b))) ∂Lev.wiener =
      ∫⁻ b, ∫⁻ b', G ((S04L1.stopPath T a, S04L1.incr T a), (S04L1.stopPath T b, b')) ∂Lev.wiener ∂Lev.wiener := fun a => by
    rw [← S04L1.lintegral_stop_incr T (F := fun r => G ((S04L1.stopPath T a, S04L1.incr T a), r)) (mG.comp (measurable_const.prodMk measurable_id))]
    exact lintegral_congr fun b => by rw [e1, e2]
  have mH : Measurable fun r : HalfPath × HalfPath => ∫⁻ b, ∫⁻ b', G (r, (S04L1.stopPath T b, b')) ∂Lev.wiener ∂Lev.wiener := by
    have h1 : Measurable fun q : ((HalfPath × HalfPath) × HalfPath) × HalfPath => G (q.1.1, (S04L1.stopPath T q.1.2, q.2)) :=
      mG.comp (measurable_fst.fst.prodMk (((S04L1.measurable_stopPath T).comp measurable_fst.snd).prodMk measurable_snd))
    exact (h1.lintegral_prod_right').lintegral_prod_right'
  simp only [s1]
  rw [S04L1.lintegral_stop_incr T mH]
  refine lintegral_congr fun a => ?_
  have mK : Measurable fun q : (HalfPath × HalfPath) × HalfPath => G ((S04L1.stopPath T a, q.1.1), (S04L1.stopPath T q.1.2, q.2)) :=
    mG.comp ((measurable_const.prodMk measurable_fst.fst).prodMk (((S04L1.measurable_stopPath T).comp measurable_fst.snd).prodMk measurable_snd))
  rw [lintegral_lintegral_swap (f := fun a' b => ∫⁻ b', G ((S04L1.stopPath T a, a'), (S04L1.stopPath T b, b')) ∂Lev.wiener)
    mK.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [e1]
  exact (lint_wienerC (F := fun w' => F (toCx (S04L1.stopPath T a, S04L1.stopPath T b), w')) (hF.comp (measurable_const.prodMk measurable_id))).symm

/-- Brownian scaling of planar Wiener measure. -/
theorem lint_scl {c : ℝ≥0} (hc : 0 < c) {F : PathC → ℝ≥0∞} (hF : Measurable F) : ∫⁻ w, F (scl c w) ∂wienerC = ∫⁻ w, F w ∂wienerC := by
  let r : HalfPath → HalfPath := fun w => ⟨fun u => (c : ℝ) * w (u / c ^ 2), by fun_prop⟩
  have hc2 : (c ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hc.ne')
  have hr : MeasurePreserving r Lev.wiener Lev.wiener := by
    obtain ⟨h1, h2⟩ := S04B1.map_toPath_eq_wiener (S04L1.isPreBrownianReal_wiener.smul hc2)
      (fun t => (S04L1.measurable_eval _).const_mul _) (F := r) fun w t => by
        have e : (Real.sqrt ((c ^ 2)⁻¹ : ℝ≥0))⁻¹ = c := by
          rw [NNReal.coe_inv, NNReal.coe_pow, Real.sqrt_inv, inv_inv, Real.sqrt_sq (NNReal.coe_nonneg c)]
        simp only [r, ContinuousMap.coe_mk, e, div_eq_inv_mul]
    exact ⟨h1, h2.trans S04L1.wiener_eq'⟩
  have e : ∀ a b, scl c (toCx (a, b)) = toCx (r a, r b) := fun a b => by
    ext u
    rw [toCx_apply]
    change ((c : ℝ) : ℂ) * toCx (a, b) _ = _
    rw [toCx_apply]
    simp only [r, ContinuousMap.coe_mk]
    push_cast; ring
  rw [lint_wienerC (F := fun w => F (scl c w)) (hF.comp (measurable_scl c)), lint_wienerC hF]
  simp only [e]
  have mF : Measurable fun q : HalfPath × HalfPath => F (toCx q) := hF.comp measurable_toCx
  have h1 : ∀ a, ∫⁻ b, F (toCx (r a, r b)) ∂Lev.wiener = ∫⁻ b, F (toCx (r a, b)) ∂Lev.wiener := fun a =>
    hr.lintegral_comp (mF.comp (measurable_const.prodMk measurable_id))
  simp only [h1]
  exact hr.lintegral_comp mF.lintegral_prod_right'

/-! ## The coordinate process -/

/-- The past up to `t`. -/
def pastC : Filtration ℝ≥0 (inferInstance : MeasurableSpace PathC) where
  seq t := MeasurableSpace.comap (stopC t) inferInstance
  mono' s t hst := by
    have e : stopC s = stopC s ∘ stopC t := by
      funext w; ext u
      change w (min u s) = w (min (min u s) t)
      rw [min_eq_left ((min_le_right u s).trans hst)]
    change MeasurableSpace.comap (stopC s) inferInstance ≤ MeasurableSpace.comap (stopC t) inferInstance
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_stopC s).comap_le
  le' t := (measurable_stopC t).comap_le

lemma indep_stop_incr (T : ℝ≥0) : IndepFun (incrC T) (stopC T) wienerC := by
  refine (IndepFun_iff _ _ _).2 ?_
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have h := lint_stop_incr T (F := (B ×ˢ A).indicator 1) (measurable_one.indicator (hB.prod hA))
  have h' := lint_stop_incr T (F := (univ ×ˢ A).indicator 1) (measurable_one.indicator (MeasurableSet.univ.prod hA))
  have i1 : ∀ (B A : Set PathC) (w w' : PathC), (B ×ˢ A).indicator (1 : PathC × PathC → ℝ≥0∞) (w, w') = B.indicator 1 w * A.indicator 1 w' := by
    intro B A w w'
    by_cases h1 : w ∈ B <;> by_cases h2 : w' ∈ A <;> simp [h1, h2]
  have i2 : ∀ (B : Set PathC) (w : PathC), B.indicator (1 : PathC → ℝ≥0∞) (stopC T w) = (stopC T ⁻¹' B).indicator 1 w := fun _ _ => rfl
  have i3 : ∀ (B : Set PathC) (w : PathC), B.indicator (1 : PathC → ℝ≥0∞) (incrC T w) = (incrC T ⁻¹' B).indicator 1 w := fun _ _ => rfl
  have mB := measurable_stopC T hB
  have mA := measurable_incrC T hA
  simp only [i1, i2, i3] at h h'
  have e : ∀ w, (stopC T ⁻¹' B).indicator (1 : PathC → ℝ≥0∞) w * (incrC T ⁻¹' A).indicator 1 w = (incrC T ⁻¹' A ∩ stopC T ⁻¹' B).indicator 1 w := by
    intro w
    by_cases h1 : w ∈ stopC T ⁻¹' B <;> by_cases h2 : w ∈ incrC T ⁻¹' A <;> simp [h1, h2]
  simp only [e, preimage_univ, indicator_univ, Pi.one_apply, one_mul, lintegral_const_mul _ (measurable_one.indicator hA)] at h h'
  rw [lintegral_indicator_one (mA.inter mB), lintegral_mul_const _ (measurable_one.indicator mB), lintegral_indicator_one mB,
    lintegral_indicator_one hA] at h
  rw [lintegral_indicator_one mA, lintegral_indicator_one hA, lintegral_const, measure_univ, mul_one] at h'
  rw [h, h', mul_comm]

lemma map_evalC (t : ℝ≥0) : wienerC.map (fun w => w t) = planarGaussian t := by
  have h : wienerC = WW.map toCx := rfl
  have e : (fun w : PathC => w t) ∘ toCx = Complex.measurableEquivRealProd.symm ∘ Prod.map (fun a : HalfPath => a t) fun b : HalfPath => b t := by
    funext w
    simp only [Function.comp_apply, toCx_apply]
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rw [h, Measure.map_map (measurable_evalC t) measurable_toCx, e, ← Measure.map_map (MeasurableEquiv.measurable _)
    ((S04L1.measurable_eval t).prodMap (S04L1.measurable_eval t)), ← Measure.map_prod_map _ _ (S04L1.measurable_eval t) (S04L1.measurable_eval t),
    S04L1.map_eval, planarGaussian]

/-- The coordinate process of planar Wiener measure is a planar Brownian motion. -/
theorem planar_coord (y : ℂ) : IsPlanarBrownian pastC (fun t (w : PathC) => y + (w t - w 0)) wienerC := by
  have key : ∀ s t : ℝ≥0, s ≤ t → (fun w : PathC => y + (w t - w 0) - (y + (w s - w 0))) = (fun w : PathC => w (t - s)) ∘ incrC s := by
    intro s t hst
    funext w
    change _ = w (s + (t - s)) - w s
    rw [add_tsub_cancel_of_le hst]; ring
  refine ⟨fun t => ?_, fun w => by fun_prop, fun s t hst => ?_, fun s t hst => ?_⟩
  · have e : (fun w : PathC => y + (w t - w 0)) = (fun x : PathC => y + (x t - x 0)) ∘ stopC t := by
      funext w
      change _ = y + (w (min t t) - w (min 0 t))
      rw [min_self, min_eq_left zero_le]
    rw [e]
    exact (((measurable_evalC t).sub (measurable_evalC 0)).const_add y).comp (comap_measurable _)
  · rw [key s t hst, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).1 (indep_stop_incr s)) (MeasurableSpace.comap_mono (measurable_evalC _).comap_le)
  · rw [key s t hst, ← Measure.map_map (measurable_evalC _) (measurable_incrC s)]
    have h : wienerC.map (incrC s) = wienerC := by
      ext A hA
      have h' := lint_stop_incr s (F := fun q => A.indicator 1 q.2) ((measurable_one.indicator hA).comp measurable_snd)
      simp only [lintegral_indicator_one hA, lintegral_const, measure_univ, mul_one] at h'
      rw [Measure.map_apply (measurable_incrC s) hA, ← h', ← lintegral_indicator_one (measurable_incrC s hA)]
      rfl
    rw [h, map_evalC]

lemma ae_zero : ∀ᵐ w ∂wienerC, w 0 = 0 := by
  have h := map_evalC 0
  have h2 : planarGaussian 0 = Measure.dirac 0 := by
    rw [planarGaussian, gaussianReal_zero_var, Measure.dirac_prod_dirac, Measure.map_dirac' (MeasurableEquiv.measurable _)]
    rfl
  rw [h2] at h
  have h3 : ∀ᵐ z ∂(wienerC.map fun w => w 0), z = 0 := by
    rw [h, ae_dirac_eq]; rfl
  exact ae_of_ae_map (measurable_evalC 0).aemeasurable h3

lemma lt_exit_iff {D : Set ℂ} (hD : IsOpen D) {g : ℝ≥0 → ℂ} (hg : Continuous g) (t : ℝ≥0) :
    (t : ℝ≥0∞) < exitTime D g ↔ ∀ u ≤ t, g u ∈ D := by
  constructor
  · intro h u hu
    exact mem_of_lt_exitTime ((ENNReal.coe_le_coe.2 hu).trans_lt h)
  · intro h
    by_contra hn
    rw [not_lt] at hn
    obtain ⟨u, hu, hu'⟩ := exists_eq_exitTime hD hg (ne_top_of_le_ne_top ENNReal.coe_ne_top hn)
    rw [hu, ENNReal.coe_le_coe] at hn
    exact hu' (h u hn)

variable {θ : ℝ}

/-- The last point of the killed motion has the density `coneKernel`. -/
theorem killed_one (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ Lev.sector θ) {t : ℝ≥0} (ht : 0 < t) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, {w : PathC | ∀ u ≤ t, y + w u ∈ Lev.sector θ}.indicator (fun w => g (y + w t)) w ∂wienerC =
      ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ t y z) * g z := by
  have hB := planar_coord y
  have hC := Pf.S02_C2iii.C2_killed_density hθ hB (fun w => by simp) hy t ht
  have hm : Measurable fun w : PathC => y + (w t - w 0) := ((measurable_evalC t).sub (measurable_evalC 0)).const_add y
  have hS : MeasurableSet {w : PathC | (t : ℝ≥0∞) < exitTime (Lev.sector θ) fun s => y + (w s - w 0)} :=
    measurableSet_lt measurable_const (measurable_exitTime (fun t => ((measurable_evalC t).sub (measurable_evalC 0)).const_add y)
      (fun w => by fun_prop) (isOpen_sec hθ))
  have h1 : ∫⁻ z, g z ∂((wienerC.restrict {w : PathC | (t : ℝ≥0∞) < exitTime (Lev.sector θ) fun s => y + (w s - w 0)}).map
      fun w => y + (w t - w 0)) = ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ t y z) * g z := by
    rw [hC, lintegral_withDensity_eq_lintegral_mul _ (measurable_coneKernel hθ y).ennreal_ofReal hg]
    rfl
  rw [← h1, lintegral_map hg hm, ← lintegral_indicator hS]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_zero] with w hw
  have e : w ∈ {w : PathC | (t : ℝ≥0∞) < exitTime (Lev.sector θ) fun s => y + (w s - w 0)} ↔ w ∈ {w : PathC | ∀ u ≤ t, y + w u ∈ Lev.sector θ} := by
    refine (lt_exit_iff (isOpen_sec hθ) (by fun_prop) t).trans ?_
    simp only [hw, sub_zero, mem_ofPred_eq]
  by_cases h : w ∈ {w : PathC | ∀ u ≤ t, y + w u ∈ Lev.sector θ}
  · rw [indicator_of_mem h, indicator_of_mem (e.2 h), hw, sub_zero]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (e.1 h')]

lemma killedInt_one (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ Lev.sector θ) {t : ℝ≥0} (ht : 0 < t) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    killedInt θ t y (fun x => g (x t)) = ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ t y z) * g z := by
  rw [← killed_one hθ hy ht hg, killedInt]
  simp only [stp_eq]
  refine congrArg (fun F => ∫⁻ w, F w ∂wienerC) (indicator_congr fun w _ => ?_)
  change g (y + w (min t t)) = _
  rw [min_self]

lemma measurable_kerInt (b : ℝ) {G : PathC × ℂ → ℝ≥0∞} (hG : Measurable G) (a : ℝ≥0) :
    Measurable fun x : PathC => ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ b (x a) z) * G (x, z) := by
  have hk : Measurable fun q : ℂ × ℂ => coneKernel θ b q.1 q.2 := by
    have hb : ∀ j : ℕ, Measurable (besselI (((j : ℝ) + 1) * (π / θ))) := fun j => by
      unfold besselI; exact Measurable.tsum fun m => by fun_prop
    unfold coneKernel
    refine Measurable.mul (by fun_prop) (Measurable.tsum fun j => ?_)
    have := hb j
    fun_prop
  exact Measurable.lintegral_prod_right' (f := fun q : PathC × ℂ => ENNReal.ofReal (coneKernel θ b (q.1 a) q.2) * G q)
    ((hk.comp (((measurable_evalC a).comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal.mul hG)

/-- **Markov property of the killed motion**: the path up to `a` and the point at `a + b`. -/
theorem killedInt_markov (hθ : θ ∈ Ioo 0 π) (y : ℂ) (a : ℝ≥0) {b : ℝ≥0} (hb : 0 < b) {G : PathC × ℂ → ℝ≥0∞} (hG : Measurable G) :
    killedInt θ (a + b) y (fun x => G (stopC a x, x (a + b))) =
      killedInt θ a y fun x => ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ b (x a) z) * G (x, z) := by
  rw [killedInt_eq, killedInt_eq]
  have hA := measurableSet_alive hθ
  have hs : ∀ t, Measurable fun w : PathC => stp t (y, w) := fun t => (continuous_stp t).measurable.comp (measurable_const.prodMk measurable_id)
  set H : PathC × PathC → ℝ≥0∞ := fun q => (alive θ a).indicator 1 (stp a (y, q.1)) *
    {w : PathC | ∀ u ≤ b, stp a (y, q.1) a + w u ∈ Lev.sector θ}.indicator (fun w => G (stp a (y, q.1), stp a (y, q.1) a + w b)) q.2 with hH
  have mH : Measurable H := by
    have m1 : Measurable fun q : PathC × PathC => stp a (y, q.1) := (hs a).comp measurable_fst
    have m2 : Measurable fun q : PathC × PathC => stp a (y, q.1) a := (measurable_evalC a).comp m1
    refine ((measurable_one.indicator (hA a)).comp m1).mul ?_
    have mS : MeasurableSet {q : PathC × PathC | ∀ u ≤ b, stp a (y, q.1) a + q.2 u ∈ Lev.sector θ} := by
      have e : {q : PathC × PathC | ∀ u ≤ b, stp a (y, q.1) a + q.2 u ∈ Lev.sector θ} =
          (fun q : PathC × PathC => stp b (stp a (y, q.1) a, q.2)) ⁻¹' alive θ b := by
        ext q
        refine ⟨fun h u hu => h _ (min_le_right u b), fun h u hu => ?_⟩
        have h' : stp a (y, q.1) a + q.2 (min u b) ∈ Lev.sector θ := h ⟨zero_le, hu⟩
        rwa [min_eq_left hu] at h'
      rw [e]
      exact ((continuous_stp b).measurable.comp (m2.prodMk measurable_snd)) (hA b)
    have mg : Measurable fun q : PathC × PathC => G (stp a (y, q.1), stp a (y, q.1) a + q.2 b) :=
      hG.comp (m1.prodMk (m2.add ((measurable_evalC b).comp measurable_snd)))
    exact mg.indicator mS
  have e0 : ∀ w, stp a (y, stopC a w) = stp a (y, w) := fun w => by
    ext u
    change y + w (min (min u a) a) = y + w (min u a)
    rw [min_assoc, min_self]
  have e1 : ∀ w, (alive θ (a + b)).indicator (fun x => G (stopC a x, x (a + b))) (stp (a + b) (y, w)) = H (stopC a w, incrC a w) := by
    intro w
    have hx : stopC a (stp (a + b) (y, w)) = stp a (y, w) := by
      ext u
      change y + w (min (min u a) (a + b)) = y + w (min u a)
      rw [min_eq_left ((min_le_right u a).trans le_self_add)]
    have hy1 : ∀ u, stp a (y, w) a + incrC a w u = y + w (a + u) := fun u => by
      change y + w (min a a) + (w (a + u) - w a) = _
      rw [min_self]; ring
    have hy2 : ∀ u, u ≤ a + b → stp (a + b) (y, w) u = y + w u := fun u hu => by
      change y + w (min u (a + b)) = _
      rw [min_eq_left hu]
    have hiff : stp (a + b) (y, w) ∈ alive θ (a + b) ↔ stp a (y, w) ∈ alive θ a ∧ ∀ u ≤ b, stp a (y, w) a + incrC a w u ∈ Lev.sector θ := by
      constructor
      · intro h
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · have := h (x := u) ⟨zero_le, hu.2.trans le_self_add⟩
          rw [hy2 u (hu.2.trans le_self_add)] at this
          change y + w (min u a) ∈ _
          rwa [min_eq_left hu.2]
        · have := h (x := a + u) ⟨zero_le, add_le_add le_rfl hu⟩
          rw [hy2 _ (add_le_add le_rfl hu)] at this
          rwa [hy1]
      · rintro ⟨h1, h2⟩ u hu
        rw [hy2 u hu.2]
        rcases le_total u a with h | h
        · have := h1 (x := u) ⟨zero_le, h⟩
          change y + w (min u a) ∈ _ at this
          rwa [min_eq_left h] at this
        · have := h2 (u - a) (tsub_le_iff_left.2 hu.2)
          rwa [hy1, add_tsub_cancel_of_le h] at this
    simp only [hH, e0]
    by_cases h1 : stp a (y, w) ∈ alive θ a
    · by_cases h2 : ∀ u ≤ b, stp a (y, w) a + incrC a w u ∈ Lev.sector θ
      · have h3 : incrC a w ∈ {w' : PathC | ∀ u ≤ b, stp a (y, w) a + w' u ∈ Lev.sector θ} := h2
        rw [indicator_of_mem (hiff.2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h3, hx, hy2 _ le_rfl, hy1]
        simp
      · have h3 : incrC a w ∉ {w' : PathC | ∀ u ≤ b, stp a (y, w) a + w' u ∈ Lev.sector θ} := h2
        rw [indicator_of_notMem (fun h => h2 (hiff.1 h).2), indicator_of_notMem h3, mul_zero]
    · rw [indicator_of_notMem (fun h => h1 (hiff.1 h).1), indicator_of_notMem h1, zero_mul]
  simp only [e1]
  rw [lint_stop_incr a mH]
  refine lintegral_congr fun w => ?_
  simp only [hH, e0]
  by_cases h1 : stp a (y, w) ∈ alive θ a
  · rw [indicator_of_mem h1, indicator_of_mem h1]
    simp only [Pi.one_apply, one_mul]
    exact killed_one hθ (h1 ⟨zero_le, le_rfl⟩) hb (hG.comp (measurable_const.prodMk measurable_id))
  · rw [indicator_of_notMem h1, indicator_of_notMem h1]
    simp

lemma smul_sector {c : ℝ} (hc : 0 < c) (z : ℂ) : (c : ℂ) * z ∈ Lev.sector θ ↔ z ∈ Lev.sector θ := Pf.S02_C3.smul_mem_sector_iff hc z

/-- **Brownian scaling of the killed motion.** -/
theorem killedInt_scale (hθ : θ ∈ Ioo 0 π) {R : ℝ≥0} (hR : 0 < R) (t : ℝ≥0) (y : ℂ) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    killedInt θ (R ^ 2 * t) (((R : ℝ) : ℂ) * y) Φ = killedInt θ t y fun x => Φ (scl R x) := by
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  rw [killedInt_eq, killedInt_eq]
  have m : Measurable fun w : PathC => (alive θ (R ^ 2 * t)).indicator Φ (stp (R ^ 2 * t) (((R : ℝ) : ℂ) * y, w)) :=
    (hΦ.indicator (measurableSet_alive hθ _)).comp ((continuous_stp _).measurable.comp (measurable_const.prodMk measurable_id))
  rw [← lint_scl hR m]
  refine lintegral_congr fun w => ?_
  have hd : ∀ u : ℝ≥0, min u (R ^ 2 * t) / R ^ 2 = min (u / R ^ 2) t := fun u => by
    rw [← min_div_div_right (zero_le (a := R ^ 2)), mul_div_cancel_left₀ _ hR2]
  have e : stp (R ^ 2 * t) (((R : ℝ) : ℂ) * y, scl R w) = scl R (stp t (y, w)) := by
    ext u
    change ((R : ℝ) : ℂ) * y + ((R : ℝ) : ℂ) * w (min u (R ^ 2 * t) / R ^ 2) = ((R : ℝ) : ℂ) * (y + w (min (u / R ^ 2) t))
    rw [hd]; ring
  have e2 : scl R (stp t (y, w)) ∈ alive θ (R ^ 2 * t) ↔ stp t (y, w) ∈ alive θ t := by
    constructor
    · intro h u hu
      have h1 : ((R : ℝ) : ℂ) * stp t (y, w) (R ^ 2 * u / R ^ 2) ∈ Lev.sector θ := h (x := R ^ 2 * u) ⟨zero_le, by gcongr; exact hu.2⟩
      rw [mul_div_cancel_left₀ _ hR2] at h1
      exact (smul_sector (NNReal.coe_pos.2 hR) _).1 h1
    · intro h u hu
      refine (smul_sector (NNReal.coe_pos.2 hR) _).2 (h ⟨zero_le, ?_⟩)
      exact div_le_of_le_mul₀ zero_le zero_le (by rw [mul_comm]; exact hu.2)
  rw [e]
  by_cases h : stp t (y, w) ∈ alive θ t
  · rw [indicator_of_mem h, indicator_of_mem (e2.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (e2.1 h')]

end MoT.S24N5A
