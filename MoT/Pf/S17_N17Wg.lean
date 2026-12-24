import IGBlueprint.S76QuantumData
import Mathlib
import MoT.SrfRad
import MoT.SrfBase

/-!
# Node 17.N17.W, the radial part of the cone is locally integrable

The function `z ↦ R(log |z|) - Q log |z|` of the radial path `R` of a cone of any weight is integrable near the origin, almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S17_N17W

open MoT

/-- The radial path with drift `d`. -/
def R (d : ℝ) (b : TwoSided) : ℝ → ℝ := firstHit 1 d b

/-- The radial function of the field. -/
def gR (γ : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℝ := f (Real.log ‖z‖) - Q γ * Real.log ‖z‖

theorem mp_fst : MeasurePreserving (fun b : TwoSided => b.1) twoSided wiener := by
  unfold twoSided; exact measurePreserving_fst

theorem mp_neg (i : Fin 3) : MeasurePreserving (fun b : TwoSided => b.2.1 i) twoSided wiener := by
  have h1 : MeasurePreserving (fun b : TwoSided => b.2) twoSided
      ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)) := by
    unfold twoSided; exact measurePreserving_snd
  exact ((measurePreserving_eval (fun _ : Fin 3 => wiener) i).comp measurePreserving_fst).comp h1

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

theorem abs_R (d : ℝ) (b : TwoSided) {t : ℝ} (ht : 0 ≤ t) :
    |R d b (-t)| ≤ |b.1 0| + |b.2.1 0 t.toNNReal| + |b.2.1 1 t.toNNReal| + |b.2.1 2 t.toNNReal| + |d| * t := by
  have hd : 0 ≤ |d| * t := mul_nonneg (abs_nonneg _) ht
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
    have e : condPos 1 (d) b.2.1 t.toNNReal = Real.sqrt ((x + d * t) ^ 2 + y ^ 2 + z ^ 2) := by
      simp [condPos, x, y, z, Real.coe_toNNReal t ht]
    have h1 : |x + d * t| ≤ |x| + |d| * t := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg ht]
    rw [e]
    have h2 : Real.sqrt ((x + d * t) ^ 2 + y ^ 2 + z ^ 2) ≤ |x + d * t| + |y| + |z| := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [← sq_abs (x + d * t), ← sq_abs y, ← sq_abs z]
      nlinarith [abs_nonneg (x + d * t), abs_nonneg y, abs_nonneg z,
        mul_nonneg (abs_nonneg (x + d * t)) (abs_nonneg y), mul_nonneg (abs_nonneg (x + d * t)) (abs_nonneg z),
        mul_nonneg (abs_nonneg y) (abs_nonneg z)]
    have := abs_nonneg (b.1 0)
    linarith

theorem meas_gR (γ d : ℝ) : Measurable fun p : TwoSided × ℂ => gR γ (R d p.1) p.2 := by
  have hl : Measurable fun p : TwoSided × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
  exact ((measurable_firstHit 1 (d)).comp (measurable_fst.prodMk hl)).sub (measurable_const.mul hl)

theorem moment_gR (γ d : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∫⁻ b, ENNReal.ofReal |gR γ (R d b) z| ∂twoSided ≤
      ENNReal.ofReal (4 + (4 + |d| + |Q γ|) * |Real.log ‖z‖|) := by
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
  set K := |d| * t + |Q γ| * t with hK
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg (abs_nonneg _) ht0) (mul_nonneg (abs_nonneg _) ht0)
  have hpt : ∀ b : TwoSided, ENNReal.ofReal |gR γ (R d b) z| ≤
      ENNReal.ofReal |b.1 0| + ENNReal.ofReal |b.2.1 0 t.toNNReal| + ENNReal.ofReal |b.2.1 1 t.toNNReal| +
        ENNReal.ofReal |b.2.1 2 t.toNNReal| + ENNReal.ofReal K := by
    intro b
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := abs_R d b ht0
    have h2 : Real.log ‖z‖ = -t := by rw [ht, neg_neg]
    have h3 : |gR γ (R d b) z| ≤ |R d b (-t)| + |Q γ| * t := by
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
theorem ae_int (γ d : ℝ) : ∀ᵐ b ∂twoSided, IntegrableOn (gR γ (R d b)) (closedBall 0 1) := by
  set B : Set ℂ := closedBall 0 1 with hB
  have hm : Measurable fun p : TwoSided × ℂ => ENNReal.ofReal |gR γ (R d p.1) p.2| :=
    (meas_gR γ d).norm.ennreal_ofReal
  have hlog : IntegrableOn (fun z : ℂ => 4 + (4 + |d| + |Q γ|) * |Real.log ‖z‖|) B := by
    refine (integrableOn_const (hs := (isCompact_closedBall _ _).measure_lt_top.ne)).add (Integrable.const_mul ?_ _)
    exact (QuantumZipper.K3.locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have hfin : ∫⁻ b, ∫⁻ z in B, ENNReal.ofReal |gR γ (R d b) z| ∂volume ∂twoSided ≠ ⊤ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine ne_top_of_le_ne_top (b := ∫⁻ z in B, ENNReal.ofReal (4 + (4 + |d| + |Q γ|) * |Real.log ‖z‖|)) ?_ ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal hlog (ae_of_all _ fun z => by positivity)]
      exact ENNReal.ofReal_ne_top
    · refine setLIntegral_mono' isClosed_closedBall.measurableSet fun z hz => ?_
      exact moment_gR γ d (mem_closedBall_zero_iff.1 hz)
  filter_upwards [ae_lt_top (hm.lintegral_prod_right') hfin] with b hb
  have hmb : Measurable fun z => gR γ (R d b) z := (meas_gR γ d).comp measurable_prodMk_left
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

end MoT.Pf.S17_N17W
