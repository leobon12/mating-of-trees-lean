import MoT.Pf.S17_N17_3a
import MoT.Anc4Def
import MoT.Anc3Def
import MoT.SrfGroup
import MoT.Pf.S17_N17_2
import MoT.Pf.S17_N1
import MoT.S03F1Def
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.PlaneFieldChartCore
import QuantumZipper.Proofs.GFF.K3.GreenLower3

/-!
# The radial part of the cone, the area under a change of the field and under dilations, and the area as a kernel
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.Pf.S17_N17_3b

open MoT MoT.Sfc MoT.Anc

/-- The drift of the radial part of the cone of weight `4 - γ²`. -/
def dr (γ : ℝ) : ℝ := coneDrift γ (4 - γ ^ 2)

def R (γ : ℝ) (b : TwoSided) : ℝ → ℝ := firstHit 1 (dr γ) b

/-- The radial function added to the lateral field. -/
def gR (γ : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℝ := f (Real.log ‖z‖) - Q γ * Real.log ‖z‖

def coneF (γ : ℝ) (p : TwoSided × PlaneField) : PlaneField := radField γ (R γ p.1) p.2

theorem coneField_eq (γ : ℝ) : coneField γ (4 - γ ^ 2) = (fieldSample ⊤ latC).map (coneF γ) := rfl

/-! ## The paths -/

theorem wiener_zero : ∀ᵐ b ∂wiener, b 0 = 0 := by
  filter_upwards [isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero] with b hb using hb

theorem wiener_abs (t : ℝ≥0) : ∫⁻ b, ENNReal.ofReal |b t| ∂wiener ≤ ENNReal.ofReal (1 + t) := by
  have hl := isWiener_wiener.toIsPreBrownianReal.hasLaw_eval t
  have h1 : ∫⁻ b, ENNReal.ofReal |b t| ∂wiener = ∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 t := by
    rw [← hl.map_eq, lintegral_map' (by fun_prop) hl.aemeasurable]
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 t) :=
    (memLp_id_gaussianReal (μ := 0) (v := t) 2).integrable_sq
  have h3 : ∫ x, x ^ 2 ∂gaussianReal 0 t = t := by
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 t) (X := fun x : ℝ => x) aemeasurable_id (by simp)
    rw [show Var[fun x : ℝ => x; gaussianReal 0 t] = t from variance_id_gaussianReal] at h
    exact h.symm
  rw [h1]
  calc ∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 t ≤ ∫⁻ x, ENNReal.ofReal (1 + x ^ 2) ∂gaussianReal 0 t := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
    _ = ENNReal.ofReal (1 + t) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => 1 + x ^ 2) ((integrable_const 1).add h2)
          (ae_of_all _ fun x => by positivity), integral_add (integrable_const 1) h2, h3]
        simp

/-- The paths start at `0`. -/
def Start (b : TwoSided) : Prop := b.1 0 = 0 ∧ ∀ i, b.2.1 i 0 = 0

theorem mp_fst : MeasurePreserving (fun b : TwoSided => b.1) twoSided wiener := by
  unfold twoSided; exact measurePreserving_fst

theorem mp_neg (i : Fin 3) : MeasurePreserving (fun b : TwoSided => b.2.1 i) twoSided wiener := by
  have h1 : MeasurePreserving (fun b : TwoSided => b.2) twoSided
      ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)) := by
    unfold twoSided; exact measurePreserving_snd
  exact ((measurePreserving_eval (fun _ : Fin 3 => wiener) i).comp measurePreserving_fst).comp h1

theorem ae_start : ∀ᵐ b ∂twoSided, Start b := by
  have h1 := mp_fst.quasiMeasurePreserving.ae wiener_zero
  have h2 : ∀ᵐ b ∂twoSided, ∀ i, b.2.1 i 0 = 0 :=
    ae_all_iff.2 fun i => (mp_neg i).quasiMeasurePreserving.ae wiener_zero
  filter_upwards [h1, h2] with b a c using ⟨a, c⟩

theorem cont_R (γ : ℝ) {b : TwoSided} (h : Start b) : Continuous (R γ b) := by
  unfold R firstHit
  have hc : Continuous fun x : ℝ => condPos 1 (dr γ) b.2.1 (-x).toNNReal :=
    (continuous_condPos _ _ _).comp (continuous_real_toNNReal.comp continuous_neg)
  refine continuous_if_le continuous_const continuous_id
    (((continuous_const.mul (b.1.continuous.comp continuous_real_toNNReal)).add
      (continuous_const.mul continuous_id)).continuousOn) hc.neg.continuousOn ?_
  rintro x rfl
  simp [condPos, h.1, h.2]

theorem abs_R (γ : ℝ) (b : TwoSided) {t : ℝ} (ht : 0 ≤ t) :
    |R γ b (-t)| ≤ |b.1 0| + |b.2.1 0 t.toNNReal| + |b.2.1 1 t.toNNReal| + |b.2.1 2 t.toNNReal| + |dr γ| * t := by
  have hd : 0 ≤ |dr γ| * t := mul_nonneg (abs_nonneg _) ht
  rcases ht.eq_or_lt with rfl | ht'
  · simp only [R, firstHit, neg_zero, le_refl, ite_true, Real.toNNReal_zero, Real.sqrt_one, one_mul, mul_zero, add_zero]
    have := abs_nonneg (b.2.1 0 0)
    have := abs_nonneg (b.2.1 1 0)
    have := abs_nonneg (b.2.1 2 0)
    linarith
  · have hn : ¬(0 : ℝ) ≤ -t := by linarith
    simp only [R, firstHit, hn, ite_false, neg_neg, abs_neg]
    rw [abs_of_nonneg (condPos_nonneg _ _ _ _)]
    set x := b.2.1 0 t.toNNReal
    set y := b.2.1 1 t.toNNReal
    set z := b.2.1 2 t.toNNReal
    have e : condPos 1 (dr γ) b.2.1 t.toNNReal = Real.sqrt ((x + dr γ * t) ^ 2 + y ^ 2 + z ^ 2) := by
      simp [condPos, x, y, z, Real.coe_toNNReal t ht]
    have h1 : |x + dr γ * t| ≤ |x| + |dr γ| * t := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg ht]
    rw [e]
    have h2 : Real.sqrt ((x + dr γ * t) ^ 2 + y ^ 2 + z ^ 2) ≤ |x + dr γ * t| + |y| + |z| := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [← sq_abs (x + dr γ * t), ← sq_abs y, ← sq_abs z]
      nlinarith [abs_nonneg (x + dr γ * t), abs_nonneg y, abs_nonneg z,
        mul_nonneg (abs_nonneg (x + dr γ * t)) (abs_nonneg y), mul_nonneg (abs_nonneg (x + dr γ * t)) (abs_nonneg z),
        mul_nonneg (abs_nonneg y) (abs_nonneg z)]
    have := abs_nonneg (b.1 0)
    linarith

theorem meas_gR (γ : ℝ) : Measurable fun p : TwoSided × ℂ => gR γ (R γ p.1) p.2 := by
  have hl : Measurable fun p : TwoSided × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
  exact ((measurable_firstHit 1 (dr γ)).comp (measurable_fst.prodMk hl)).sub (measurable_const.mul hl)

theorem moment_gR (γ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∫⁻ b, ENNReal.ofReal |gR γ (R γ b) z| ∂twoSided ≤
      ENNReal.ofReal (4 + (4 + |dr γ| + |Q γ|) * |Real.log ‖z‖|) := by
  have hlog : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hz
  set t := -Real.log ‖z‖ with ht
  have ht0 : 0 ≤ t := by linarith
  have hta : |Real.log ‖z‖| = t := abs_of_nonpos hlog
  have hw : ∀ (f : TwoSided → HalfPath) (s : ℝ≥0), MeasurePreserving f twoSided wiener →
      ∫⁻ b, ENNReal.ofReal |f b s| ∂twoSided ≤ ENNReal.ofReal (1 + s) := fun f s hf => by
    have h := lintegral_map (μ := twoSided) (f := fun w : HalfPath => ENNReal.ofReal |w s|) (g := f)
      (((continuous_abs.comp (continuous_eval_const s)).measurable).ennreal_ofReal) hf.measurable
    rw [hf.map_eq] at h
    rw [← h]; exact wiener_abs s
  have hm : ∀ (f : TwoSided → HalfPath) (s : ℝ≥0), Measurable f → Measurable fun b => ENNReal.ofReal |f b s| :=
    fun f s hf => (((continuous_abs.comp (continuous_eval_const s)).measurable.comp hf)).ennreal_ofReal
  set K := |dr γ| * t + |Q γ| * t with hK
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg (abs_nonneg _) ht0) (mul_nonneg (abs_nonneg _) ht0)
  have hpt : ∀ b : TwoSided, ENNReal.ofReal |gR γ (R γ b) z| ≤
      ENNReal.ofReal |b.1 0| + ENNReal.ofReal |b.2.1 0 t.toNNReal| + ENNReal.ofReal |b.2.1 1 t.toNNReal| +
        ENNReal.ofReal |b.2.1 2 t.toNNReal| + ENNReal.ofReal K := by
    intro b
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := abs_R γ b ht0
    have h2 : Real.log ‖z‖ = -t := by rw [ht, neg_neg]
    have h3 : |gR γ (R γ b) z| ≤ |R γ b (-t)| + |Q γ| * t := by
      rw [gR, h2]
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_neg, abs_of_nonneg ht0]
    linarith
  have m1 := hm (fun b => b.1) 0 mp_fst.measurable
  have m2 := hm (fun b => b.2.1 0) t.toNNReal (mp_neg 0).measurable
  have m3 := hm (fun b => b.2.1 1) t.toNNReal (mp_neg 1).measurable
  have m4 := hm (fun b => b.2.1 2) t.toNNReal (mp_neg 2).measurable
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ m4, lintegral_add_right _ m3,
    lintegral_add_right _ m2, lintegral_const, measure_univ, mul_one]
  have hs : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  refine (add_le_add (add_le_add (add_le_add (add_le_add (hw _ 0 mp_fst) (hw _ _ (mp_neg 0))) (hw _ _ (mp_neg 1)))
    (hw _ _ (mp_neg 2))) le_rfl).trans ?_
  rw [hs, NNReal.coe_zero, add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hK0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hta, hK]
  nlinarith

/-- The radial function is integrable near the origin. -/
theorem ae_int (γ : ℝ) : ∀ᵐ b ∂twoSided, IntegrableOn (gR γ (R γ b)) (closedBall 0 1) := by
  set B : Set ℂ := closedBall 0 1 with hB
  have hm : Measurable fun p : TwoSided × ℂ => ENNReal.ofReal |gR γ (R γ p.1) p.2| :=
    (meas_gR γ).norm.ennreal_ofReal
  have hlog : IntegrableOn (fun z : ℂ => 4 + (4 + |dr γ| + |Q γ|) * |Real.log ‖z‖|) B := by
    refine (integrableOn_const (hs := (isCompact_closedBall _ _).measure_lt_top.ne)).add (Integrable.const_mul ?_ _)
    exact (QuantumZipper.K3.locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have hfin : ∫⁻ b, ∫⁻ z in B, ENNReal.ofReal |gR γ (R γ b) z| ∂volume ∂twoSided ≠ ⊤ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine ne_top_of_le_ne_top (b := ∫⁻ z in B, ENNReal.ofReal (4 + (4 + |dr γ| + |Q γ|) * |Real.log ‖z‖|)) ?_ ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal hlog (ae_of_all _ fun z => by positivity)]
      exact ENNReal.ofReal_ne_top
    · refine setLIntegral_mono' isClosed_closedBall.measurableSet fun z hz => ?_
      exact moment_gR γ (mem_closedBall_zero_iff.1 hz)
  filter_upwards [ae_lt_top (hm.lintegral_prod_right') hfin] with b hb
  have hmb : Measurable fun z => gR γ (R γ b) z := (meas_gR γ).comp measurable_prodMk_left
  refine ⟨hmb.aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs] using hb

theorem contOn_gR (γ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : ContinuousOn (gR γ f) {0}ᶜ := by
  have h : ContinuousOn (fun z : ℂ => Real.log ‖z‖) {0}ᶜ :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz
  exact (hf.comp_continuousOn h).sub (continuousOn_const.mul h)

theorem locInt {g : ℂ → ℝ} (hc : ContinuousOn g {0}ᶜ) (hi : IntegrableOn g (closedBall 0 1)) : LocallyIntegrable g := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have h2 : IsCompact (K ∩ (ball (0 : ℂ) 1)ᶜ) := hK.inter_right isOpen_ball.isClosed_compl
  have h3 : IntegrableOn g (K ∩ (ball (0 : ℂ) 1)ᶜ) :=
    (hc.mono fun z hz h0 => hz.2 (by rw [mem_singleton_iff.1 h0]; exact mem_ball_self one_pos)).integrableOn_compact h2
  refine (hi.union h3).mono_set fun z hz => ?_
  by_cases h : z ∈ ball (0 : ℂ) 1
  · exact Or.inl (ball_subset_closedBall h)
  · exact Or.inr ⟨hz, h⟩

/-! ## Changes of the field and dilations -/

theorem points_D : points deletedPlane = ({0} : Set ℂ)ᶜ := by
  unfold deletedPlane
  exact isClosed_singleton.isOpen_compl.interior_eq

theorem le_D : deletedPlane ≤ (⊤ : Window) := le_top

/-- The test function moved by `z ↦ α z`. -/
theorem pull_mul {U : Window} {α : ℝ} (hα : 0 < α) (hU : points U = univ ∨ points U = ({0} : Set ℂ)ᶜ)
    (g : ℂ → ℝ) (hg : ContinuousOn g (points U)) (h : Fld U) (φ : Test U) :
    ∃ ψ : Test U, (∀ z, ψ z = (α ^ 2)⁻¹ * φ ((α : ℂ)⁻¹ * z)) ∧ mass ψ = mass φ ∧
      pullAdd U (mulChart α) g h φ = h ψ + ∫ z, g z * φ z := by
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  set f : ℂ → ℂ := mulChart α with hf
  have hinj : Function.Injective f := fun x y hxy => mul_left_cancel₀ ha hxy
  have hmap : MapsTo f (points U) (points U) := by
    rcases hU with e | e <;> rw [e]
    · exact mapsTo_univ _ _
    · exact fun z hz h0 => hz ((mul_eq_zero.1 h0).resolve_left ha)
  have himg : f '' points U = points U := by
    refine Subset.antisymm hmap.image_subset fun y hy => ⟨(α : ℂ)⁻¹ * y, ?_, mul_inv_cancel_left₀ ha y⟩
    rcases hU with e | e <;> rw [e] at hy ⊢
    · exact mem_univ _
    · exact fun h0 => hy ((mul_eq_zero.1 h0).resolve_left (inv_ne_zero ha))
  have hdiff : DifferentiableOn ℂ f (points U) := (differentiable_id.const_mul (α : ℂ)).differentiableOn
  obtain ⟨P, hP, hmass, hform⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := U) (V := U) (f := f) hdiff
    hinj.injOn hmap
  refine ⟨P φ, fun z => ?_, hmass φ, hform g hg h φ⟩
  rw [hP, himg]
  have hinv : ∀ y ∈ points U, Function.invFunOn f (points U) y = (α : ℂ)⁻¹ * y := by
    intro y hy
    have h1 : ∃ x ∈ points U, f x = y := by rw [← himg] at hy; exact hy
    exact hinj ((Function.invFunOn_eq h1).trans (mul_inv_cancel_left₀ ha y).symm)
  by_cases hz : z ∈ points U
  · have h3 : deriv (Function.invFunOn f (points U)) z = (α : ℂ)⁻¹ := by
      have e : Function.invFunOn f (points U) =ᶠ[𝓝 z] fun y => (α : ℂ)⁻¹ * y :=
        Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hz) hinv
      rw [e.deriv_eq]
      simpa using ((hasDerivAt_id z).const_mul (α : ℂ)⁻¹).deriv
    rw [indicator_of_mem hz, h3, hinv z hz, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le, inv_pow]
  · have h1 : (α : ℂ)⁻¹ * z ∉ points U := by
      intro h
      apply hz
      have := hmap h
      rwa [hf, mulChart, mul_inv_cancel_left₀ ha] at this
    simp [indicator_of_notMem hz, φ.zero_on_compl h1]

/-! ## The area of the cone in terms of the lateral field -/

/-- The quantum area of the lateral field off the origin. -/
def A0 (γ : ℝ) (Y : PlaneField) : Measure ℂ := qArea γ (restrictField deletedPlane Y)

theorem qArea_compl (γ : ℝ) {U : Window} (h : Fld U) : qArea γ h (points U)ᶜ = 0 := by
  unfold qArea
  split
  · rename_i H; exact H.choose_spec.1
  · simp

theorem qArea_fin (γ : ℝ) {U : Window} (h : Fld U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    qArea γ h K < ⊤ := by
  unfold qArea
  split
  · rename_i H; exact H.choose_spec.2.1 K hK hKU
  · simp

theorem A0_compl (γ : ℝ) (Y : PlaneField) : A0 γ Y ({0} : Set ℂ) = 0 := by
  have h := qArea_compl γ (restrictField deletedPlane Y)
  rwa [points_D, compl_compl] at h

/-- The density `e^{γ g_f}`. -/
def E (γ : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ * gR γ f z))

theorem meas_E (γ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Measurable (E γ f) := by
  have hl : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm
  exact (Real.measurable_exp.comp (((hf.measurable.comp hl).sub (measurable_const.mul hl)).const_mul γ)).ennreal_ofReal

theorem plane_eq (γ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hg : LocallyIntegrable (gR γ f)) (Y : PlaneField)
    (hr : AreaRule γ deletedPlane (restrictField deletedPlane Y)) :
    planeArea γ (radField γ f Y) = (A0 γ Y).withDensity (E γ f) ∧
      diffuseSupport (points deletedPlane) (planeArea γ (radField γ f Y)) := by
  have htop : LocallyIntegrableOn (gR γ f) (points (⊤ : Window)) := hg.locallyIntegrableOn _
  have e : restrictField deletedPlane (radField γ f Y) =
      restrictField deletedPlane Y + regular deletedPlane (gR γ f) := by
    rw [← IGBlueprint.Lib.N4_1.restrictField_regular le_D htop, ← IGBlueprint.Lib.N4_1.restrictField_add le_D]
    rfl
  have hc : ContinuousOn (gR γ f) (points deletedPlane) := by rw [points_D]; exact contOn_gR γ hf
  have hconf : Conf id deletedPlane deletedPlane := ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  obtain ⟨-, hd, hform⟩ := hr (gR γ f) hc deletedPlane id hconf
  rw [chg_id] at hd hform
  unfold planeArea
  rw [e]
  refine ⟨Measure.ext fun B hB => ?_, hd⟩
  set k := restrictField deletedPlane Y with hk
  set μ := qArea γ (k + regular deletedPlane (gR γ f)) with hμ
  have h1 : μ (points deletedPlane)ᶜ = 0 := qArea_compl γ _
  have h2 : A0 γ Y (points deletedPlane)ᶜ = 0 := qArea_compl γ _
  have hDm : MeasurableSet (points deletedPlane) := deletedPlane.isOpen.measurableSet
  have h3 := hform (B ∩ points deletedPlane) inter_subset_right (hB.inter hDm)
  rw [image_id] at h3
  rw [withDensity_apply _ hB]
  calc μ B = μ (B ∩ points deletedPlane) := (measure_inter_conull h1).symm
    _ = ∫⁻ z in B ∩ points deletedPlane, E γ f z ∂A0 γ Y := h3
    _ = ∫⁻ z in B, E γ f z ∂A0 γ Y := by
        refine setLIntegral_congr ?_
        exact inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 h2)

/-! ## Finiteness near the origin -/

/-- `sup_{t ∈ [j, j+1]} e^{-γ R_t}` for the backward radial path. -/
def Sj (γ : ℝ) (j : ℕ) (b : Fin 3 → HalfPath) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-γ * condPos 1 (dr γ) b t))

theorem meas_Sj (γ : ℝ) (j : ℕ) : Measurable (Sj γ j) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_biSup fun t _ => Continuous.lowerSemicontinuous ?_
  have hc : Continuous fun b : Fin 3 → HalfPath => condPos 1 (dr γ) b t := by
    have h0 : ∀ i, Continuous fun b : Fin 3 → HalfPath => b i t := fun i =>
      (continuous_eval_const t).comp (continuous_apply i)
    unfold condPos
    exact Continuous.sqrt (((((continuous_const.mul (h0 0)).add continuous_const).pow 2).add
      (continuous_const.mul ((h0 1).pow 2))).add (continuous_const.mul ((h0 2).pow 2)))
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hc))

theorem meas_band (x : ℝ) : MeasurableSet (band x) := (isClosed_Icc.preimage continuous_norm).measurableSet

theorem ball_sub : closedBall (0 : ℂ) 1 ⊆ {0} ∪ ⋃ j : ℕ, band (-((j : ℝ) + 1)) := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact Or.inl rfl
  refine Or.inr (mem_iUnion.2 ?_)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hlog : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hn.le (mem_closedBall_zero_iff.1 hz)
  refine ⟨⌊-Real.log ‖z‖⌋₊, ?_⟩
  have h1 := Nat.floor_le (neg_nonneg.2 hlog)
  have h2 := Nat.lt_floor_add_one (-Real.log ‖z‖)
  have e : ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hn).symm
  show ‖z‖ ∈ Icc _ _
  constructor
  · conv_rhs => rw [e]
    exact Real.exp_le_exp.2 (by linarith)
  · conv_lhs => rw [e]
    exact Real.exp_le_exp.2 (by linarith)

/-- On a band the cone's area is at most the sup of the radial weight times the lateral area. -/
theorem band_le {γ : ℝ} {b : TwoSided} (hb : Start b) (Y : PlaneField) (j : ℕ) :
    (A0 γ Y).withDensity (E γ (R γ b)) (band (-((j : ℝ) + 1))) ≤
      Sj γ j b.2.1 * (A0 γ Y).withDensity (E γ fun _ => 0) (band (-((j : ℝ) + 1))) := by
  have hm0 : Measurable (E γ fun _ => (0 : ℝ)) := meas_E γ continuous_const
  rw [withDensity_apply _ (meas_band _), withDensity_apply _ (meas_band _), ← lintegral_const_mul _ hm0]
  refine setLIntegral_mono' (meas_band _) fun z hz => ?_
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos _) hz.1
  set t := -Real.log ‖z‖ with ht
  have h1 : -((j : ℝ) + 1) ≤ Real.log ‖z‖ := by
    have := Real.log_le_log (Real.exp_pos _) hz.1
    rwa [Real.log_exp] at this
  have h2 : Real.log ‖z‖ ≤ -((j : ℝ) + 1) + 1 := by
    have := Real.log_le_log hn hz.2
    rwa [Real.log_exp] at this
  have ht0 : 0 ≤ t := by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  have hR : R γ b (-t) = -condPos 1 (dr γ) b.2.1 t.toNNReal := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; simp [R, firstHit, condPos, hb.1, hb.2]
    · have hn' : ¬(0 : ℝ) ≤ -t := by linarith
      simp [R, firstHit, hn']
  have hl : Real.log ‖z‖ = -t := by rw [ht, neg_neg]
  have hE : E γ (R γ b) z = ENNReal.ofReal (Real.exp (-γ * condPos 1 (dr γ) b.2.1 t.toNNReal)) *
      E γ (fun _ => 0) z := by
    unfold E gR
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hl, hR]
    congr 2
    ring
  rw [hE]
  refine mul_le_mul_left (le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ∈ Icc (j : ℝ≥0) (j + 1)) =>
    ENNReal.ofReal (Real.exp (-γ * condPos 1 (dr γ) b.2.1 s))) t.toNNReal ?_) _
  constructor
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0]; push_cast; linarith
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0]; push_cast; linarith

/-! ## The lateral area as a kernel -/

/-- The annuli `e^n ≤ |z| < e^{n+1}`. -/
def An (n : ℤ) : Set ℂ := (fun z => ‖z‖) ⁻¹' Ico (Real.exp n) (Real.exp (n + 1))

theorem meas_An (n : ℤ) : MeasurableSet (An n) := measurableSet_Ico.preimage measurable_norm

theorem An_disj : Pairwise (Function.onFun Disjoint An) := by
  intro n m h
  refine disjoint_left.2 fun z hn hm => h ?_
  have e : ∀ k : ℤ, z ∈ An k → ⌊Real.log ‖z‖⌋ = k := fun k hk => by
    have h0 : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos _) hk.1
    rw [Int.floor_eq_iff]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) hk.1
      rwa [Real.log_exp] at this
    · have := Real.log_lt_log h0 hk.2
      rwa [Real.log_exp] at this
  rw [← e n hn, ← e m hm]

theorem An_union : ⋃ n, An n = ({0} : Set ℂ)ᶜ := by
  refine Subset.antisymm (iUnion_subset fun n z hz h0 => ?_) fun z hz => mem_iUnion.2 ⟨⌊Real.log ‖z‖⌋, ?_⟩
  · have : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos _) hz.1
    rw [mem_singleton_iff.1 h0, norm_zero] at this
    exact lt_irrefl _ this
  · have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have e : Real.exp (Real.log ‖z‖) = ‖z‖ := Real.exp_log h0
    show ‖z‖ ∈ Ico _ _
    constructor
    · conv_rhs => rw [← e]
      exact Real.exp_le_exp.2 (Int.floor_le _)
    · conv_lhs => rw [← e]
      exact Real.exp_lt_exp.2 (Int.lt_floor_add_one _)

theorem A0_An (γ : ℝ) (Y : PlaneField) (n : ℤ) : A0 γ Y (An n) < ⊤ := by
  set K : Set ℂ := (fun z => ‖z‖) ⁻¹' Icc (Real.exp n) (Real.exp (n + 1)) with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (Real.exp (n + 1))).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
  refine lt_of_le_of_lt (measure_mono (preimage_mono Ico_subset_Icc_self)) (qArea_fin γ _ hKc ?_)
  rw [points_D]
  intro z hz h0
  have : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos _) hz.1
  rw [mem_singleton_iff.1 h0, norm_zero] at this
  exact lt_irrefl _ this

theorem meas_A0 {γ : ℝ} (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ)) : Measurable (A0 γ) :=
  hm.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField le_D)

theorem sfinite {γ : ℝ} (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ)) :
    ∃ κ : Kernel PlaneField ℂ, IsSFiniteKernel κ ∧ ∀ Y, κ Y = A0 γ Y := by
  classical
  have hA : ∀ n, Measurable fun Y => A0 γ Y (An n) := fun n =>
    (Measure.measurable_coe (meas_An n)).comp (meas_A0 hm)
  have hS : ∀ i : ℤ × ℕ, MeasurableSet {Y : PlaneField | (i.2 : ℝ≥0∞) ≤ A0 γ Y (An i.1) ∧ A0 γ Y (An i.1) < i.2 + 1} :=
    fun i => (measurableSet_le measurable_const (hA i.1)).inter (measurableSet_lt (hA i.1) measurable_const)
  have hres : ∀ n, Measurable fun Y => (A0 γ Y).restrict (An n) := fun n => by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.restrict_apply hB]
    exact (Measure.measurable_coe (hB.inter (meas_An n))).comp (meas_A0 hm)
  let k : ℤ × ℕ → Kernel PlaneField ℂ := fun i =>
    ⟨fun Y => if (i.2 : ℝ≥0∞) ≤ A0 γ Y (An i.1) ∧ A0 γ Y (An i.1) < i.2 + 1 then (A0 γ Y).restrict (An i.1) else 0,
      Measurable.ite (hS i) (hres i.1) measurable_const⟩
  have hk : ∀ i, IsFiniteKernel (k i) := fun i => by
    refine ⟨⟨i.2 + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩, fun Y => ?_⟩⟩
    show (if _ then _ else _ : Measure ℂ) univ ≤ _
    split
    · rename_i h
      rw [Measure.restrict_apply_univ]; exact h.2.le
    · simp
  refine ⟨Kernel.sum k, inferInstance, fun Y => ?_⟩
  have h1 : ∀ n : ℤ, Measure.sum (fun m : ℕ => k (n, m) Y) = (A0 γ Y).restrict (An n) := by
    intro n
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (m : ℝ≥0∞) ≤ A0 γ Y (An n) ∧ A0 γ Y (An n) < m + 1 := by
      have hfin := (A0_An γ Y n).ne
      set x := (A0 γ Y (An n)).toNNReal with hx
      have e : A0 γ Y (An n) = x := (ENNReal.coe_toNNReal hfin).symm
      refine ⟨⌊x⌋₊, ?_, ?_⟩
      · rw [e]; exact_mod_cast Nat.floor_le zero_le
      · rw [e]; exact_mod_cast Nat.lt_floor_add_one x
    refine Measure.ext fun B hB => ?_
    rw [Measure.sum_apply _ hB, tsum_eq_single m]
    · show (if _ then _ else _ : Measure ℂ) B = _
      rw [ite_eq_left ⟨hm1, hm2⟩]
    · intro m' hm'
      show (if _ then _ else _ : Measure ℂ) B = 0
      rw [ite_eq_right]
      · rfl
      rintro ⟨a, b⟩
      have e1 : (m' : ℝ≥0∞) < m + 1 := a.trans_lt hm2
      have e2 : (m : ℝ≥0∞) < m' + 1 := hm1.trans_lt b
      norm_cast at e1 e2
      omega
  refine Measure.ext fun B hB => ?_
  rw [Kernel.sum_apply, Measure.sum_apply _ hB, ENNReal.tsum_prod']
  have h2 : ∀ n : ℤ, ∑' m : ℕ, k (n, m) Y B = (A0 γ Y).restrict (An n) B := fun n => by
    rw [← h1 n, Measure.sum_apply _ hB]
  simp only [h2]
  rw [← Measure.sum_apply _ hB, ← Measure.restrict_iUnion An_disj meas_An, An_union,
    Measure.restrict_eq_self_of_ae_mem]
  rw [ae_iff]
  simpa using A0_compl γ Y

/-! ## Visited sets -/

/-- The closure of the points visited at the rational times of `I`: measurable in the curve, and the visited set when the curve is proper. -/
def Hs (c : Contour) (I : Set ℝ) : Set ℂ := closure (c.η '' (I ∩ range ((↑) : ℚ → ℝ)))

theorem meas_Hs (I : Set ℝ) : MeasurableSet {q : Contour × ℂ | q.2 ∈ Hs q.1 I} := by
  have e : {q : Contour × ℂ | q.2 ∈ Hs q.1 I} =
      ⋂ j : ℕ, ⋃ (s : ℚ) (_ : (s : ℝ) ∈ I), {q | dist q.2 (q.1.η s) < 1 / ((j : ℝ) + 1)} := by
    ext q
    simp only [Hs, mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.mem_closure_iff]
    constructor
    · intro h j
      obtain ⟨b, ⟨t, ⟨ht, s, rfl⟩, rfl⟩, hd⟩ := h _ (Nat.one_div_pos_of_nat (n := j))
      exact ⟨s, ht, hd⟩
    · intro h ε hε
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      obtain ⟨s, hs, hd⟩ := h j
      exact ⟨_, mem_image_of_mem _ ⟨hs, s, rfl⟩, hd.trans hj⟩
  rw [e]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt (measurable_snd.dist ((IGBlueprint.Lib.N32_2Fin.meas_eval _).comp measurable_fst))
    measurable_const

theorem sub_Iic (a : ℝ) : Iic a ⊆ closure (Iic a ∩ range ((↑) : ℚ → ℝ)) := by
  have h := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio (a := a))
  conv_lhs => rw [← closure_Iio a]
  exact closure_minimal (h.trans (closure_mono (inter_subset_inter_left _ Iio_subset_Iic_self))) isClosed_closure

theorem sub_Ici (a : ℝ) : Ici a ⊆ closure (Ici a ∩ range ((↑) : ℚ → ℝ)) := by
  have h := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioi (a := a))
  conv_lhs => rw [← closure_Ioi a]
  exact closure_minimal (h.trans (closure_mono (inter_subset_inter_left _ Ioi_subset_Ici_self))) isClosed_closure

theorem Hs_cont {c : Contour} (hc : Continuous c.η) {I : Set ℝ} (hI : I ⊆ closure (I ∩ range ((↑) : ℚ → ℝ))) :
    Hs c I = closure (c.η '' I) :=
  Subset.antisymm (closure_mono (image_mono inter_subset_left))
    (closure_minimal ((image_mono hI).trans (image_closure_subset_closure_image hc)) isClosed_closure)

theorem Hs_eq {c : Contour} (hc : c.proper) {I : Set ℝ} (hIc : IsClosed I)
    (hI : I ⊆ closure (I ∩ range ((↑) : ℚ → ℝ))) : Hs c I = c.η '' I := by
  rw [Hs_cont hc.1 hI, (MoT.Pf.S17_N1.isClosed_image hc hIc).closure_eq]

/-- The points visited both up to `q` and from a later `r`. -/
def Mu (c : Contour) : Set ℂ := ⋃ (q : ℚ) (r : ℚ) (_ : q < r), Hs c (Iic q) ∩ Hs c (Ici r)

theorem meas_Mu_comp {α : Type*} [MeasurableSpace α] {c : α → Contour} {z : α → ℂ} (hc : Measurable c)
    (hz : Measurable z) : MeasurableSet {a | z a ∈ Mu (c a)} := by
  have h : ∀ I, MeasurableSet {a | z a ∈ Hs (c a) I} := fun I => (meas_Hs I).preimage (hc.prodMk hz)
  have e : {a | z a ∈ Mu (c a)} = ⋃ (q : ℚ) (r : ℚ) (_ : q < r),
      {a | z a ∈ Hs (c a) (Iic q)} ∩ {a | z a ∈ Hs (c a) (Ici r)} := by
    ext a; simp only [Mu, mem_iUnion, mem_ofPred_eq, mem_inter_iff]
  rw [e]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => (h _).inter (h _)

attribute [local irreducible] Mu

theorem measA0Mu {γ : ℝ} (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ)) :
    Measurable fun q : PlaneField × Contour => A0 γ q.1 (Mu q.2) := by
  obtain ⟨κ, hκ, hκe⟩ := sfinite hm
  have hT : MeasurableSet {x : (PlaneField × Contour) × ℂ | x.2 ∈ Mu x.1.2} :=
    meas_Mu_comp (measurable_snd.comp measurable_fst) measurable_snd
  obtain ⟨κ', hκ', hκ'e⟩ : ∃ κ' : Kernel (PlaneField × Contour) ℂ, IsSFiniteKernel κ' ∧ ∀ q, κ' q = A0 γ q.1 :=
    ⟨κ.comap Prod.fst measurable_fst, inferInstance, fun q => hκe q.1⟩
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ') hT
  simp only [hκ'e] at h
  exact h

attribute [local semireducible] Mu

theorem mult_sub {c : Contour} (hc : Continuous c.η) : {z | (c.η ⁻¹' {z}).Nontrivial} ⊆ Mu c := by
  intro z hz
  obtain ⟨s, hs, t, ht, hst⟩ : ∃ s, c.η s = z ∧ ∃ t, c.η t = z ∧ s < t := by
    obtain ⟨x, hx, y, hy, hne⟩ := hz
    rcases hne.lt_or_gt with h | h
    exacts [⟨x, hx, y, hy, h⟩, ⟨y, hy, x, hx, h⟩]
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hst
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq2
  have hqr : q < r := by exact_mod_cast hr1
  refine mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨r, mem_iUnion.2 ⟨hqr, ?_, ?_⟩⟩⟩
  · rw [Hs_cont hc (sub_Iic _)]; exact subset_closure ⟨s, hq1.le, hs⟩
  · rw [Hs_cont hc (sub_Ici _)]; exact subset_closure ⟨t, hr2.le, ht⟩

theorem Mu_sub {c : Contour} (hc : c.proper) : Mu c ⊆ {z | (c.η ⁻¹' {z}).Nontrivial} := by
  intro z hz
  simp only [Mu, mem_iUnion] at hz
  obtain ⟨q, r, hqr, h1, h2⟩ := hz
  rw [Hs_eq hc isClosed_Iic (sub_Iic _)] at h1
  rw [Hs_eq hc isClosed_Ici (sub_Ici _)] at h2
  obtain ⟨s, hs, hsz⟩ := h1
  obtain ⟨t, ht, htz⟩ := h2
  have hqr' : (q : ℝ) < r := by exact_mod_cast hqr
  exact ⟨s, hsz, t, htz, ((hs.trans_lt hqr').trans_le ht).ne⟩

/-! ## The inputs from the field theory -/

/-- What is used of the lateral field and of the radial process. -/
structure Inputs (γ : ℝ) : Prop where
  meas : Measurable (qArea γ : Fld deletedPlane → Measure ℂ)
  rules : ∀ᵐ Y ∂gaussField ⊤ latC, AreaRule γ deletedPlane (restrictField deletedPlane Y)
  null : ∀ N : Set ℂ, MeasurableSet N → N ⊆ points deletedPlane → volume N = 0 →
    ∀ᵐ Y ∂gaussField ⊤ latC, qArea γ (restrictField deletedPlane Y) N = 0
  moment : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x, ∫⁻ Y, planeArea γ (latField γ Y) (band x) ∂gaussField ⊤ latC ≤ C
  decay : ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ,
    ∫⁻ b, (⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-γ * condPos 1 (coneDrift γ (4 - γ ^ 2)) b t)))
      ∂(Measure.pi fun _ : Fin 3 => wiener) ≤ ENNReal.ofReal (C * Real.exp (-c * j))
  level : ∀ a : ℝ, HasLawOn (fieldSample ⊤ latC)
    (fun p => seenFrom (firstHit 1 (coneDrift γ (4 - γ ^ 2)) p.1) p.2
      (firstTime (firstHit 1 (coneDrift γ (4 - γ ^ 2)) p.1) a) a)
    ((fieldSample ⊤ latC).map fun p => (toR (firstHit 1 (coneDrift γ (4 - γ ^ 2)) p.1), p.2))

/-! ## Finite area near the origin -/

theorem meas_add_const (g : Fld (⊤ : Window)) : Measurable fun Y : PlaneField => Y + g := by
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  exact ((IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id) φ).add_const (g φ)

theorem locInt0 (γ : ℝ) : LocallyIntegrable (gR γ fun _ => 0) := by
  have e : gR γ (fun _ => 0) = fun z : ℂ => (-Q γ) • Real.log ‖z‖ := by
    funext z; simp [gR]
  rw [e]
  exact QuantumZipper.K3.locallyIntegrable_log_norm.smul (-Q γ)

theorem ae_ball {γ : ℝ} (hI : Inputs γ) : ∀ᵐ p ∂twoSided.prod (gaussField ⊤ latC),
    ∑' j : ℕ, Sj γ j p.1.2.1 * planeArea γ (latField γ p.2) (band (-((j : ℝ) + 1))) < ⊤ := by
  have hm : ∀ j : ℕ, Measurable fun Y : PlaneField => planeArea γ (latField γ Y) (band (-((j : ℝ) + 1))) := by
    intro j
    have h1 : Measurable fun Y : PlaneField => latField γ Y := meas_add_const _
    exact (Measure.measurable_coe (meas_band _)).comp
      (hI.meas.comp ((IGBlueprint.Lib.N2_3R.measurable_restrictField le_D).comp h1))
  have hmp : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ : Fin 3 => wiener) := by
    have h1 : MeasurePreserving (fun b : TwoSided => b.2) twoSided
        ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)) := by
      unfold twoSided; exact measurePreserving_snd
    exact measurePreserving_fst.comp h1
  have hS : ∀ j : ℕ, Measurable fun b : TwoSided => Sj γ j b.2.1 := fun j => (meas_Sj γ j).comp hmp.measurable
  have hF : ∀ j : ℕ, Measurable fun p : TwoSided × PlaneField =>
      Sj γ j p.1.2.1 * planeArea γ (latField γ p.2) (band (-((j : ℝ) + 1))) := fun j =>
    ((hS j).comp measurable_fst).mul ((hm j).comp measurable_snd)
  refine ae_lt_top (Measurable.ennreal_tsum hF) ?_
  rw [lintegral_tsum fun j => (hF j).aemeasurable]
  obtain ⟨C', hC', hmom⟩ := hI.moment
  obtain ⟨C, c, hc, hdec⟩ := hI.decay
  have hle : ∀ j : ℕ, ∫⁻ p : TwoSided × PlaneField,
      Sj γ j p.1.2.1 * planeArea γ (latField γ p.2) (band (-((j : ℝ) + 1))) ∂twoSided.prod (gaussField ⊤ latC) ≤
        ENNReal.ofReal (max C 0 * Real.exp (-c) ^ j) * C' := by
    intro j
    rw [lintegral_prod_mul (hS j).aemeasurable (hm j).aemeasurable]
    refine mul_le_mul' ?_ (hmom _)
    have e : ∫⁻ b, Sj γ j b.2.1 ∂twoSided = ∫⁻ b, Sj γ j b ∂(Measure.pi fun _ : Fin 3 => wiener) := by
      rw [← hmp.map_eq, lintegral_map (meas_Sj γ j) hmp.measurable]
    rw [e]
    refine (hdec j).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_nat_mul, show (j : ℝ) * -c = -c * j by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_ne_top ?_ hC'.ne
  have hs : Summable fun j : ℕ => max C 0 * Real.exp (-c) ^ j :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_neg_of_pos hc))).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (le_max_right _ _) (pow_nonneg (Real.exp_pos _).le _)) hs]
  exact ENNReal.ofReal_ne_top

/-- What holds of one sample of the radial paths and the lateral field. -/
structure GoodSample (γ : ℝ) (p : TwoSided × PlaneField) : Prop where
  start : Start p.1
  loc : LocallyIntegrable (gR γ (R γ p.1))
  rule : AreaRule γ deletedPlane (restrictField deletedPlane p.2)
  ball : planeArea γ (coneF γ p) (closedBall 0 1) < ⊤

theorem ae_sample {γ : ℝ} (hI : Inputs γ) : ∀ᵐ p ∂fieldSample ⊤ latC, GoodSample γ p := by
  unfold fieldSample
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (twoSided.prod (gaussField ⊤ latC)) twoSided :=
    Measure.quasiMeasurePreserving_fst
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd (twoSided.prod (gaussField ⊤ latC)) (gaussField ⊤ latC) :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [hfst.ae ae_start, hfst.ae (ae_int γ), hsnd.ae hI.rules, ae_ball hI] with p hs hi hr hb
  have hc : Continuous (R γ p.1) := cont_R γ hs
  have hl : LocallyIntegrable (gR γ (R γ p.1)) := locInt (contOn_gR γ hc) hi
  refine ⟨hs, hl, hr, ?_⟩
  obtain ⟨e1, d1⟩ := plane_eq γ hc hl p.2 hr
  obtain ⟨e0, -⟩ := plane_eq γ (f := fun _ => 0) continuous_const (locInt0 γ) p.2 hr
  have hband : ∀ j : ℕ, planeArea γ (coneF γ p) (band (-((j : ℝ) + 1))) ≤
      Sj γ j p.1.2.1 * planeArea γ (latField γ p.2) (band (-((j : ℝ) + 1))) := by
    intro j
    have h := band_le (γ := γ) hs p.2 j
    rw [← e1, ← e0] at h
    exact h
  refine lt_of_le_of_lt (measure_mono ball_sub) (lt_of_le_of_lt (measure_union_le _ _) ?_)
  have h0 : planeArea γ (coneF γ p) {0} = 0 := d1.1 0
  rw [h0, zero_add]
  exact lt_of_le_of_lt ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hband)) hb

/-! ## No mass at the multiple points -/

theorem curve_prob {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (curveLaw γ) := by
  have h : Measurable (planeContour (γ ^ 2)) := (IGBlueprint.n32_2 _ (MoT.Sfc.flowing_sq hγ)).1.1
  have hk := MoT.Sfc.flowing_sq hγ
  have hper := IGBlueprint.Lib.N29_11Fin.sd_r hk
  have : IsProbabilityMeasure (IGBlueprint.wpField (period (γ ^ 2))) :=
    by
      have e : period (γ ^ 2) = (IGBlueprint.Lib.N28_4Fin.sd (γ ^ 2)).r := hper.symm
      rw [e]
      exact (IGBlueprint.Lib.N21_2.wpField_isWP _ (IGBlueprint.Lib.PlaneTurn.flow_good hk)).1
  unfold curveLaw contourLaw
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

attribute [local irreducible] Mu A0 Hs

theorem ae_mult {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hI : Inputs γ) :
    ∀ᵐ q ∂(gaussField ⊤ latC).prod (curveLaw γ), A0 γ q.1 (Mu q.2) = 0 := by
  have := curve_prob hγ
  have hS : MeasurableSet {q : PlaneField × Contour | A0 γ q.1 (Mu q.2) = 0} :=
    measA0Mu hI.meas (measurableSet_singleton 0)
  have h : ∀ᵐ c ∂curveLaw γ, ∀ᵐ Y ∂gaussField ⊤ latC, A0 γ Y (Mu c) = 0 := by
    filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ] with c hc
    have hm : MeasurableSet (Mu c) := meas_Mu_comp (c := fun _ : ℂ => c) (z := id) measurable_const measurable_id
    have hD : MeasurableSet (points deletedPlane) := deletedPlane.isOpen.measurableSet
    have hv : volume (Mu c ∩ points deletedPlane) = 0 :=
      measure_mono_null (inter_subset_left.trans (Mu_sub hc.1.1)) hc.2.2.multiple_null
    filter_upwards [hI.null _ (hm.inter hD) inter_subset_right hv] with Y hY
    have h1 : A0 γ Y (points deletedPlane)ᶜ = 0 := by
      unfold A0; exact qArea_compl γ _
    rw [← measure_inter_conull h1]
    unfold A0
    exact hY
  have hS' : MeasurableSet {q : Contour × PlaneField | A0 γ q.2 (Mu q.1) = 0} :=
    hS.preimage (measurable_swap (α := Contour) (β := PlaneField))
  have h' : ∀ᵐ Y ∂gaussField ⊤ latC, ∀ᵐ c ∂curveLaw γ, A0 γ Y (Mu c) = 0 :=
    (Measure.ae_ae_comm (μ := curveLaw γ) (ν := gaussField ⊤ latC) (p := fun c Y => A0 γ Y (Mu c) = 0) hS').1 h
  exact (Measure.ae_prod_iff_ae_ae (μ := gaussField ⊤ latC) (ν := curveLaw γ)
    (p := fun q : PlaneField × Contour => A0 γ q.1 (Mu q.2) = 0) hS).2 h'

attribute [local semireducible] Mu A0 Hs

/-! ## Infinite area of the past and of the future -/

/-- The area of the visited set, the radial part given by `f`. -/
def mass_of (γ : ℝ) (I : Set ℝ) (f : ℝ → ℝ) (Y : PlaneField) (c : Contour) : ℝ≥0∞ :=
  ∫⁻ z in Hs c I, E γ f z ∂A0 γ Y

theorem meas_mass {γ : ℝ} (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ)) (I : Set ℝ)
    {α : Type*} [MeasurableSpace α] {f : α → ℝ → ℝ} {Y : α → PlaneField} {c : α → Contour}
    (hf : Measurable fun x : α × ℂ => gR γ (f x.1) x.2) (hY : Measurable Y) (hc : Measurable c) :
    Measurable fun a => mass_of γ I (f a) (Y a) (c a) := by
  obtain ⟨κ, hκ, hκe⟩ := sfinite hm
  have hT : MeasurableSet {x : α × ℂ | x.2 ∈ Hs (c x.1) I} :=
    (meas_Hs I).preimage ((hc.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable fun x : α × ℂ =>
      {x : α × ℂ | x.2 ∈ Hs (c x.1) I}.indicator (fun x => E γ (f x.1) x.2) x :=
    ((Real.measurable_exp.comp (hf.const_mul γ)).ennreal_ofReal).indicator hT
  have h := Measurable.lintegral_kernel_prod_right' (κ := κ.comap Y hY) hF
  have e : (fun a => ∫⁻ z, {x : α × ℂ | x.2 ∈ Hs (c x.1) I}.indicator (fun x => E γ (f x.1) x.2) (a, z)
      ∂(κ.comap Y hY) a) = fun a => mass_of γ I (f a) (Y a) (c a) := by
    funext a
    have hH : MeasurableSet (Hs (c a) I) := isClosed_closure.measurableSet
    rw [Kernel.comap_apply, hκe, mass_of, ← lintegral_indicator hH]
    rfl
  rw [e] at h
  exact h

theorem comp_area {γ : ℝ} {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : α = Real.exp T) (Y : PlaneField)
    (hr : AreaRule γ deletedPlane (restrictField deletedPlane Y)) :
    A0 γ (S03F1.comp ⊤ (mulChart α) Y) =
      ENNReal.ofReal (Real.exp (-(γ * Q γ * T))) • (A0 γ Y).map (fun z => (α : ℂ)⁻¹ * z) := by
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  set ψ : ℂ → ℂ := mulChart α with hψ
  set k := restrictField deletedPlane Y with hk
  set u : ℂ → ℝ := fun _ => -(Q γ * T) with hu
  have hconf : Conf ψ deletedPlane deletedPlane := by
    refine ⟨(differentiable_id.const_mul (α : ℂ)).differentiableOn,
      (mul_right_injective₀ ha).injOn, fun z hz => ?_⟩
    rw [points_D] at hz ⊢
    exact fun h0 => hz ((mul_eq_zero.1 h0).resolve_left ha)
  have hcorr : corr γ ψ = fun _ => Q γ * T := by
    funext z
    have hd : deriv ψ z = (α : ℂ) := by
      have h := (hasDerivAt_id z).const_mul (α : ℂ)
      rw [mul_one] at h
      exact h.deriv
    rw [corr, hd, Complex.norm_real, Real.norm_of_nonneg hα.le, hT, Real.log_exp]
  have hul : ∀ W : Window, LocallyIntegrableOn u (points W) := fun W =>
    (locallyIntegrable_const _).locallyIntegrableOn _
  have hkey : restrictField deletedPlane (S03F1.comp ⊤ ψ Y) =
      chg γ deletedPlane ψ (k + regular deletedPlane u) := by
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply le_D]
    obtain ⟨ψ1, h1, -, e1⟩ := pull_mul (U := (⊤ : Window)) hα (Or.inl rfl) (fun _ => 0) continuousOn_const Y
      (asTest (⊤ : Window) φ)
    obtain ⟨ψ2, h2, m2, e2⟩ := pull_mul (U := deletedPlane) hα (Or.inr points_D) (fun _ => Q γ * T)
      continuousOn_const (k + regular deletedPlane u) φ
    unfold S03F1.comp chg
    rw [hcorr, e1, e2]
    have e3 : (k + regular deletedPlane u) ψ2 = k ψ2 + regular deletedPlane u ψ2 := rfl
    have e4 : regular deletedPlane u ψ2 = -(Q γ * T) * mass ψ2 := by
      rw [IGBlueprint.Lib.N25_2.regular_apply (hul _), hu, mass, integral_const_mul]
    have e5 : k ψ2 = Y (asTest (⊤ : Window) ψ2) :=
      IGBlueprint.Lib.N2_3R.restrictField_apply le_D _ _
    have e6 : asTest (⊤ : Window) ψ2 = ψ1 := by
      ext z
      rw [IGBlueprint.Lib.N2_3R.asTest_eq le_D, h1, IGBlueprint.Lib.N2_3R.asTest_eq le_D]
      simp only [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply, le_D, le_refl, and_self, ite_true]
      exact h2 z
    rw [e3, e4, e5, e6, m2, mass]
    simp only [zero_mul, integral_zero, add_zero, integral_const_mul]
    ring
  obtain ⟨-, -, hform⟩ := hr u continuousOn_const deletedPlane ψ hconf
  refine Measure.ext fun B hB => ?_
  have hD : MeasurableSet (points deletedPlane) := deletedPlane.isOpen.measurableSet
  have h1 : A0 γ (S03F1.comp ⊤ ψ Y) (points deletedPlane)ᶜ = 0 := qArea_compl γ _
  have h2 : A0 γ Y (points deletedPlane)ᶜ = 0 := qArea_compl γ _
  have h3 := hform (B ∩ points deletedPlane) inter_subset_right (hB.inter hD)
  have himg : ∀ S : Set ℂ, ψ '' S = (fun z => (α : ℂ)⁻¹ * z) ⁻¹' S := fun S =>
    congrFun (image_eq_preimage_of_inverse (f := ψ) (g := fun z => (α : ℂ)⁻¹ * z)
      (fun z => inv_mul_cancel_left₀ ha z) (fun z => mul_inv_cancel_left₀ ha z)) S
  have hpre : (fun z => (α : ℂ)⁻¹ * z) ⁻¹' points deletedPlane = points deletedPlane := by
    rw [points_D]
    ext z
    simp [ha]
  rw [Measure.smul_apply, Measure.map_apply (measurable_const_mul _) hB, smul_eq_mul]
  unfold A0
  rw [hkey]
  rw [← measure_inter_conull (show qArea γ (chg γ deletedPlane ψ (k + regular deletedPlane u))
    (points deletedPlane)ᶜ = 0 from qArea_compl γ _)]
  rw [h3, hu, setLIntegral_const, himg, preimage_inter, hpre,
    show qArea γ k = A0 γ Y from rfl, measure_inter_conull h2]
  congr 2
  ring

theorem mass_seen {γ : ℝ} {I : Set ℝ} (hIl : ∀ l : ℝ, 0 < l → ∀ t, l * t ∈ I ↔ t ∈ I)
    (hIq : I ⊆ closure (I ∩ range ((↑) : ℚ → ℝ))) {f : ℝ → ℝ} (hf : Continuous f) {Y : PlaneField}
    (hr : AreaRule γ deletedPlane (restrictField deletedPlane Y)) {c : Contour} (hc : Continuous c.η)
    (hd : c ∈ MoT.Pf.S17_N17_2.Md) (T a : ℝ) :
    mass_of γ I (fun x => f (T + x) - a) (S03F1.comp ⊤ (mulChart (Real.exp T)) Y)
        (clocked volume (dilate ((Real.exp T : ℂ))⁻¹ c)) =
      ENNReal.ofReal (Real.exp (-(γ * a))) * mass_of γ I f Y c := by
  set α := Real.exp T with hα
  have hα0 : 0 < α := Real.exp_pos _
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
  have hb : ((α : ℂ))⁻¹ ≠ 0 := inv_ne_zero ha
  set c' := clocked volume (dilate ((α : ℂ))⁻¹ c) with hc'
  set l : ℝ := (‖((α : ℂ))⁻¹‖ ^ 2)⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 (pow_pos (norm_pos_iff.2 hb) 2)
  have he : c' = retime (dilate ((α : ℂ))⁻¹ c) (fun t => l * t) := MoT.Pf.S17_N17_2.clocked_dilate hd hb
  have hη : c'.η = fun t => (α : ℂ)⁻¹ * c.η (l * t) := by rw [he]; rfl
  have hc'c : Continuous c'.η := by
    rw [hη]; exact continuous_const.mul (hc.comp (continuous_const.mul continuous_id))
  have hlI : (fun t => l * t) '' I = I := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => (hIl l hl0 t).2 ht) fun t ht => ?_
    refine ⟨l⁻¹ * t, (hIl l⁻¹ (inv_pos.2 hl0) t).2 ht, mul_inv_cancel_left₀ hl0.ne' t⟩
  have hH : Hs c' I = (fun z => (α : ℂ)⁻¹ * z) '' Hs c I := by
    have e : c'.η '' I = (fun z => (α : ℂ)⁻¹ * z) '' (c.η '' I) := by
      conv_rhs => rw [← hlI]
      rw [hη, image_image, image_image]
    rw [Hs_cont hc'c hIq, Hs_cont hc hIq, e]
    exact ((Homeomorph.mulLeft₀ _ hb).image_closure _).symm
  have himg : (fun z => (α : ℂ)⁻¹ * z) '' Hs c I = (fun z => (α : ℂ) * z) ⁻¹' Hs c I :=
    congrFun (image_eq_preimage_of_inverse (f := fun z => (α : ℂ)⁻¹ * z) (g := fun z => (α : ℂ) * z)
      (fun z => mul_inv_cancel_left₀ ha z) (fun z => inv_mul_cancel_left₀ ha z)) _
  have hHm : MeasurableSet (Hs c I) := isClosed_closure.measurableSet
  have hHm' : MeasurableSet ((fun z => (α : ℂ)⁻¹ * z) '' Hs c I) := by
    rw [himg]; exact hHm.preimage (measurable_const_mul _)
  have hfa : Continuous fun x => f (T + x) - a := (hf.comp (continuous_const.add continuous_id)).sub continuous_const
  have hpre : (fun z => (α : ℂ)⁻¹ * z) ⁻¹' ((fun z => (α : ℂ)⁻¹ * z) '' Hs c I) = Hs c I :=
    preimage_image_eq _ (mul_right_injective₀ hb)
  have hpt : ∀ w : ℂ, w ≠ 0 → E γ (fun x => f (T + x) - a) ((α : ℂ)⁻¹ * w) =
      ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal (Real.exp (γ * Q γ * T)) * E γ f w := by
    intro w hw
    have hlog : Real.log ‖(α : ℂ)⁻¹ * w‖ = Real.log ‖w‖ - T := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα0.le,
        Real.log_mul (inv_ne_zero hα0.ne') (norm_ne_zero_iff.2 hw), Real.log_inv, hα, Real.log_exp]
      ring
    have e : f (T + (Real.log ‖w‖ - T)) = f (Real.log ‖w‖) := by rw [add_sub_cancel]
    simp only [E, gR, hlog, e]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hae : ∀ᵐ w ∂(A0 γ Y).restrict (Hs c I), E γ (fun x => f (T + x) - a) ((α : ℂ)⁻¹ * w) =
      ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal (Real.exp (γ * Q γ * T)) * E γ f w := by
    refine ae_restrict_of_ae ?_
    have h0 : ∀ᵐ w ∂A0 γ Y, w ≠ 0 := by
      rw [ae_iff]; simpa using A0_compl γ Y
    filter_upwards [h0] with w hw using hpt w hw
  unfold mass_of
  rw [comp_area hα0 hα Y hr, hH, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_map hHm' (meas_E γ hfa) (measurable_const_mul _), hpre, lintegral_congr_ae hae,
    lintegral_const_mul _ (meas_E γ hf), smul_eq_mul]
  have hk : ENNReal.ofReal (Real.exp (-(γ * Q γ * T))) * ENNReal.ofReal (Real.exp (γ * Q γ * T)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  calc _ = (ENNReal.ofReal (Real.exp (-(γ * Q γ * T))) * ENNReal.ofReal (Real.exp (γ * Q γ * T))) *
        (ENNReal.ofReal (Real.exp (-(γ * a))) * ∫⁻ z in Hs c I, E γ f z ∂A0 γ Y) := by ring
    _ = _ := by rw [hk, one_mul]

theorem aemeas_toR (γ : ℝ) : AEMeasurable (fun b : TwoSided => toR (R γ b)) twoSided := by
  classical
  have h0 : ∀ f : TwoSided → HalfPath, Measurable f → MeasurableSet {b | f b 0 = 0} := fun f hf =>
    measurableSet_eq_fun ((continuous_eval_const (0 : ℝ≥0)).measurable.comp hf) measurable_const
  have hS : MeasurableSet {b : TwoSided | Start b} := by
    have e : {b : TwoSided | Start b} = {b | b.1 0 = 0} ∩ ⋂ i, {b | b.2.1 i 0 = 0} := by
      ext b; simp only [Start, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact (h0 _ mp_fst.measurable).inter (MeasurableSet.iInter fun i => h0 _ (mp_neg i).measurable)
  set g : TwoSided → C(ℝ, ℝ) := fun b => if h : Start b then ⟨R γ b, cont_R γ h⟩ else 0 with hg
  have hgm : Measurable g := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    have e : (fun b => g b x) = fun b => if Start b then R γ b x else 0 := by
      funext b
      by_cases h : Start b <;> simp [hg, h]
    rw [e]
    exact Measurable.ite hS ((measurable_firstHit 1 (dr γ)).comp (measurable_id.prodMk measurable_const))
      measurable_const
  refine ⟨g, hgm, ?_⟩
  filter_upwards [ae_start] with b hb
  simp [hg, hb, toR, cont_R γ hb]

theorem mass_infinite {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hI : Inputs γ) {I : Set ℝ}
    (hIl : ∀ l : ℝ, 0 < l → ∀ t, l * t ∈ I ↔ t ∈ I) (hIq : I ⊆ closure (I ∩ range ((↑) : ℚ → ℝ)))
    (hint : ∀ᵐ c ∂curveLaw γ, (interior (Hs c I)).Nonempty) :
    ∀ᵐ q ∂(fieldSample ⊤ latC).prod (curveLaw γ), planeArea γ (coneF γ q.1) (Hs q.2 I) = ⊤ := by
  have := curve_prob hγ
  have hγ0 : 0 < γ := hγ.1
  set lam := fieldSample ⊤ latC with hlam
  have : IsProbabilityMeasure lam := by rw [hlam]; infer_instance
  set N : (TwoSided × PlaneField) × Contour → ℝ≥0∞ := fun q => mass_of γ I (R γ q.1.1) q.1.2 q.2 with hN
  have hNm : Measurable N := by
    refine meas_mass hI.meas I ?_ (measurable_snd.comp measurable_fst) measurable_snd
    exact (meas_gR γ).comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  -- the curves used
  have hcur : ∀ᵐ c ∂curveLaw γ, Continuous c.η ∧ c ∈ MoT.Pf.S17_N17_2.Md ∧ (interior (Hs c I)).Nonempty := by
    have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md (MoT.Sfc.flowing_sq hγ)
    filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ, hmd, hint] with c h1 h2 h3 using ⟨h1.1.1.1, h2, h3⟩
  -- the area of the cone is the mass
  have hmass : ∀ p, GoodSample γ p → ∀ c, planeArea γ (coneF γ p) (Hs c I) = N (p, c) := by
    intro p hp c
    obtain ⟨e1, -⟩ := plane_eq γ (cont_R γ hp.start) hp.loc p.2 hp.rule
    have e : coneF γ p = radField γ (R γ p.1) p.2 := rfl
    rw [e, e1, withDensity_apply _ (show MeasurableSet (Hs c I) from isClosed_closure.measurableSet)]
    rfl
  have hpos : ∀ᵐ q ∂lam.prod (curveLaw γ), N q ≠ 0 := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := lam) (ν := curveLaw γ)).ae (ae_sample hI)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := lam) (ν := curveLaw γ)).ae hcur
    filter_upwards [h1, h2] with q hp hc
    obtain ⟨-, d1⟩ := plane_eq γ (cont_R γ hp.start) hp.loc q.1.2 hp.rule
    have hU : (interior (Hs q.2 I) ∩ points deletedPlane).Nonempty := by
      rw [points_D]
      exact (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ isOpen_interior hc.2.2
    have h3 := d1.2 _ inter_subset_right (isOpen_interior.inter deletedPlane.isOpen) hU
    rw [← hmass q.1 hp q.2]
    exact (lt_of_lt_of_le h3 (measure_mono (inter_subset_left.trans interior_subset))).ne'
  -- the law of the mass is not changed by the constant factor `e^{-γ a}`
  have hshift : ∀ (a : ℝ) (M : ℝ≥0∞), (lam.prod (curveLaw γ)) {q | N q ≤ M} =
      (lam.prod (curveLaw γ)) {q | N q ≤ ENNReal.ofReal (Real.exp (γ * a)) * M} := by
    intro a M
    set G : C(ℝ, ℝ) × PlaneField → ℝ≥0∞ := fun g => curveLaw γ {c | mass_of γ I g.1 g.2 c ≤ M} with hG
    have hGm : Measurable G := by
      have h : Measurable fun x : (C(ℝ, ℝ) × PlaneField) × Contour => mass_of γ I x.1.1 x.1.2 x.2 := by
        refine meas_mass hI.meas I ?_ (measurable_snd.comp measurable_fst) measurable_snd
        have hl : Measurable fun x : ((C(ℝ, ℝ) × PlaneField) × Contour) × ℂ => Real.log ‖x.2‖ :=
          Real.measurable_log.comp measurable_snd.norm
        have hev : Measurable fun x : C(ℝ, ℝ) × ℝ => x.1 x.2 := continuous_eval.measurable
        exact (hev.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk hl)).sub
          (measurable_const.mul hl)
      exact measurable_measure_prodMk_left (ν := curveLaw γ) (measurableSet_le h measurable_const)
    set seen := fun p : TwoSided × PlaneField =>
      seenFrom (R γ p.1) p.2 (firstTime (R γ p.1) a) a with hseen
    set base := fun p : TwoSided × PlaneField => (toR (R γ p.1), p.2) with hbase
    have hlev : HasLawOn lam seen (lam.map base) := hI.level a
    have hae : AEMeasurable base lam := by
      rw [hlam]
      unfold fieldSample
      exact ((aemeas_toR γ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable
    have heq : ∫⁻ p, G (seen p) ∂lam = ∫⁻ p, G (base p) ∂lam := by
      rw [← lintegral_map' hGm.aemeasurable hlev.1, hlev.2, lintegral_map' hGm.aemeasurable hae]
    have hb : ∀ᵐ p ∂lam, G (base p) = curveLaw γ {c | N (p, c) ≤ M} := by
      filter_upwards [ae_sample hI] with p hp
      have e : ⇑(toR (R γ p.1)) = R γ p.1 := by simp [toR, cont_R γ hp.start]
      simp only [hG, hbase, e, hN]
    have hs : ∀ᵐ p ∂lam, G (seen p) =
        curveLaw γ {c | N (p, c) ≤ ENNReal.ofReal (Real.exp (γ * a)) * M} := by
      filter_upwards [ae_sample hI] with p hp
      set f := R γ p.1 with hf
      have hfc : Continuous f := cont_R γ hp.start
      set T := firstTime f a with hT
      have hfa : Continuous fun x => f (T + x) - a := (hfc.comp (continuous_const.add continuous_id)).sub continuous_const
      have e1 : ⇑(seen p).1 = fun x => f (T + x) - a := by
        simp [hseen, seenFrom, toR, hfa, ← hf, ← hT]
      have e2 : (seen p).2 = S03F1.comp ⊤ (mulChart (Real.exp T)) p.2 := rfl
      have ha : ((Real.exp T : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Real.exp_pos T).ne')
      have hlaw := MoT.Pf.S17_N17_2.curveLaw_dilate γ hγ _ ha
      have hSm : MeasurableSet {c | mass_of γ I (seen p).1 (seen p).2 c ≤ M} := by
        refine measurableSet_le (meas_mass hI.meas I ?_ measurable_const measurable_id) measurable_const
        have hl : Measurable fun x : Contour × ℂ => Real.log ‖x.2‖ := Real.measurable_log.comp measurable_snd.norm
        exact ((seen p).1.continuous.measurable.comp hl).sub (measurable_const.mul hl)
      have h1 : G (seen p) = curveLaw γ ((fun c => clocked volume (dilate ((Real.exp T : ℂ))⁻¹ c)) ⁻¹'
          {c | mass_of γ I (seen p).1 (seen p).2 c ≤ M}) := by
        have e := Measure.map_apply_of_aemeasurable hlaw.1 hSm
        rw [hlaw.2] at e
        exact e
      rw [h1]
      refine measure_congr (eventuallyEq_set.2 ?_)
      filter_upwards [hcur] with c hc
      have hsc := mass_seen (γ := γ) hIl hIq hfc hp.rule hc.1 hc.2.1 T a
      simp only [mem_preimage, mem_ofPred_eq, e1, e2, hsc, hN, ← hf]
      set x := mass_of γ I f p.2 c with hx
      have hk : ENNReal.ofReal (Real.exp (γ * a)) * ENNReal.ofReal (Real.exp (-(γ * a))) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          ENNReal.ofReal_one]
      constructor
      · intro h
        calc x = ENNReal.ofReal (Real.exp (γ * a)) * (ENNReal.ofReal (Real.exp (-(γ * a))) * x) := by
              rw [← mul_assoc, hk, one_mul]
          _ ≤ _ := mul_le_mul' le_rfl h
      · intro h
        calc ENNReal.ofReal (Real.exp (-(γ * a))) * x
            ≤ ENNReal.ofReal (Real.exp (-(γ * a))) * (ENNReal.ofReal (Real.exp (γ * a)) * M) := mul_le_mul' le_rfl h
          _ = M := by rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (-(γ * a)))), hk, one_mul]
    rw [Measure.prod_apply (measurableSet_le hNm measurable_const),
      Measure.prod_apply (measurableSet_le hNm measurable_const)]
    calc ∫⁻ p, curveLaw γ (Prod.mk p ⁻¹' {q | N q ≤ M}) ∂lam = ∫⁻ p, G (base p) ∂lam :=
          lintegral_congr_ae (hb.mono fun p h => h.symm)
      _ = ∫⁻ p, G (seen p) ∂lam := heq.symm
      _ = _ := lintegral_congr_ae hs
  -- hence the mass is infinite
  have hfin : ∀ n : ℕ, (lam.prod (curveLaw γ)) {q | N q ≤ (n : ℝ≥0∞)} = 0 := by
    intro n
    set ε : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (γ * -(k : ℝ))) with hε
    have hanti : Antitone fun k => {q | N q ≤ ε k * n} := by
      intro i j hij q hq
      refine le_trans (b := ε j * (n : ℝ≥0∞)) hq (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 ?_)) le_rfl)
      exact mul_le_mul_of_nonneg_left (neg_le_neg (by exact_mod_cast hij)) hγ0.le
    have hlim : Tendsto (fun k => ε k * (n : ℝ≥0∞)) atTop (𝓝 0) := by
      have h1 : Tendsto ε atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
        exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).const_mul_atBot hγ0
      have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr (ENNReal.natCast_ne_top n))
      rwa [zero_mul] at h2
    have hcap : (lam.prod (curveLaw γ)) (⋂ k, {q | N q ≤ ε k * n}) =
        (lam.prod (curveLaw γ)) {q | N q ≤ (n : ℝ≥0∞)} := by
      rw [hanti.measure_iInter (fun k => (measurableSet_le hNm measurable_const).nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩]
      have e : ∀ k : ℕ, (lam.prod (curveLaw γ)) {q | N q ≤ ε k * n} =
          (lam.prod (curveLaw γ)) {q | N q ≤ (n : ℝ≥0∞)} := fun k => (hshift _ _).symm
      simp only [e, ciInf_const]
    rw [← hcap]
    refine measure_mono_null (fun q hq => ?_) (ae_iff.1 hpos)
    have h0 : N q ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun k => mem_iInter.1 hq k)
    show ¬N q ≠ 0
    exact not_not.2 (nonpos_iff_eq_zero.1 h0)
  have htop : ∀ᵐ q ∂lam.prod (curveLaw γ), N q = ⊤ := by
    have h : ∀ᵐ q ∂lam.prod (curveLaw γ), ∀ n : ℕ, ¬N q ≤ (n : ℝ≥0∞) := by
      refine ae_all_iff.2 fun n => ?_
      rw [ae_iff]
      simpa only [not_not] using hfin n
    filter_upwards [h] with q hq
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
    exact hq n hn.le
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := lam) (ν := curveLaw γ)).ae (ae_sample hI)
  filter_upwards [htop, h1] with q hq hp
  rw [hmass q.1 hp q.2]
  exact hq

/-! ## The area of the cone is good for the curve -/

theorem ae_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hI : Inputs γ) :
    ∀ᵐ q ∂(fieldSample ⊤ latC).prod (curveLaw γ), MoT.Pf.S17_N17_3a.GoodArea q.2 (planeArea γ (coneF γ q.1)) := by
  have := curve_prob hγ
  have hint : ∀ I : Set ℝ, (0 : ℝ) ∈ I → IsClosed I → I ⊆ closure (I ∩ range ((↑) : ℚ → ℝ)) →
      (∀ c : Contour, ContourFacts c → c.η '' I = closure (interior (c.η '' I))) →
      ∀ᵐ c ∂curveLaw γ, (interior (Hs c I)).Nonempty := by
    intro I h0 hIc hIq hreg
    filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ] with c hc
    rw [Hs_eq hc.1.1 hIc hIq]
    by_contra h
    have h1 := hreg c hc.2.2
    rw [not_nonempty_iff_eq_empty.1 h, closure_empty] at h1
    exact (eq_empty_iff_forall_notMem.1 h1 (c.η 0)) (mem_image_of_mem _ h0)
  have hscale : ∀ l : ℝ, 0 < l → ∀ t : ℝ, l * t ∈ Iic (0 : ℝ) ↔ t ∈ Iic (0 : ℝ) := fun l hl t => by
    simp only [mem_Iic]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hl, fun h => mul_nonpos_of_nonneg_of_nonpos hl.le h⟩
  have hscale' : ∀ l : ℝ, 0 < l → ∀ t : ℝ, l * t ∈ Ici (0 : ℝ) ↔ t ∈ Ici (0 : ℝ) := fun l hl t => by
    simp only [mem_Ici]
    exact mul_nonneg_iff_of_pos_left hl
  have hpast := mass_infinite hγ hI hscale (sub_Iic 0)
    (hint _ self_mem_Iic isClosed_Iic (sub_Iic 0) fun c h => h.past_regular 0)
  have hfut := mass_infinite hγ hI hscale' (sub_Ici 0)
    (hint _ self_mem_Ici isClosed_Ici (sub_Ici 0) fun c h => h.future_regular 0)
  have hm : ∀ᵐ q ∂(fieldSample ⊤ latC).prod (curveLaw γ), A0 γ q.1.2 (Mu q.2) = 0 := by
    have h := ae_mult hγ hI
    have mp : MeasurePreserving (fun q : (TwoSided × PlaneField) × Contour => (q.1.2, q.2))
        ((fieldSample ⊤ latC).prod (curveLaw γ)) ((gaussField ⊤ latC).prod (curveLaw γ)) := by
      have h1 : MeasurePreserving (Prod.snd : TwoSided × PlaneField → PlaneField) (fieldSample ⊤ latC)
          (gaussField ⊤ latC) := by
        unfold fieldSample; exact measurePreserving_snd
      exact h1.prod (MeasurePreserving.id _)
    exact mp.quasiMeasurePreserving.ae h
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := fieldSample ⊤ latC) (ν := curveLaw γ)).ae (ae_sample hI)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := fieldSample ⊤ latC) (ν := curveLaw γ)).ae
    (MoT.Pf.S17_N1.n17_1 γ hγ)
  filter_upwards [h1, h2, hm, hpast, hfut] with q hp hc hmu hP hF
  obtain ⟨e1, d1⟩ := plane_eq γ (cont_R γ hp.start) hp.loc q.1.2 hp.rule
  have e : coneF γ q.1 = radField γ (R γ q.1.1) q.1.2 := rfl
  have hprop : q.2.proper := hc.1.1
  refine ⟨fun K hK => ?_, d1.1, fun U hU hne => ?_, ?_, ?_, ?_⟩
  · have h3 : IsCompact (K ∩ (ball (0 : ℂ) 1)ᶜ) := hK.inter_right isOpen_ball.isClosed_compl
    have h4 : planeArea γ (coneF γ q.1) (K ∩ (ball (0 : ℂ) 1)ᶜ) < ⊤ := by
      refine qArea_fin γ _ h3 ?_
      rw [points_D]
      exact fun z hz h0 => hz.2 (by rw [mem_singleton_iff.1 h0]; exact mem_ball_self one_pos)
    refine lt_of_le_of_lt (measure_mono (t := closedBall 0 1 ∪ (K ∩ (ball (0 : ℂ) 1)ᶜ)) fun z hz => ?_)
      (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.2 ⟨hp.ball, h4⟩))
    by_cases h : z ∈ ball (0 : ℂ) 1
    · exact Or.inl (ball_subset_closedBall h)
    · exact Or.inr ⟨hz, h⟩
  · have h3 : (U ∩ points deletedPlane).Nonempty := by
      rw [points_D]
      exact (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ hU hne
    exact lt_of_lt_of_le (d1.2 _ inter_subset_right (hU.inter deletedPlane.isOpen) h3)
      (measure_mono inter_subset_left)
  · refine measure_mono_null (mult_sub hprop.1) ?_
    rw [e, e1]
    exact withDensity_absolutelyContinuous _ _ hmu
  · rw [past, ← Hs_eq hprop isClosed_Iic (sub_Iic 0)]; exact hP
  · rw [future, ← Hs_eq hprop isClosed_Ici (sub_Ici 0)]; exact hF

end MoT.Pf.S17_N17_3b
