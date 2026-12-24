import MoT.Pf.S04_L2b
import MoT.Pf.S04_L2c

/-!
# 4.L2 at drift zero, the norm of a Brownian motion in space

The finite dimensional densities of the norm, its Markov property at a fixed time, and its description as the motion on the
line killed at zero and weighted by the position.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Pf.S04_L2

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev Om := Path × Path × Path

/-- Three independent motions on the line. -/
def W3 : Measure Om := wiener.prod (wiener.prod wiener)

instance : IsProbabilityMeasure W3 := by unfold W3; infer_instance

/-- The motion in space. -/
def W (ω : Om) (t : ℝ≥0) : E3 := !₂[ω.1 t, ω.2.1 t, ω.2.2 t]

def shf3 (d : ℝ≥0) (ω : Om) : Om := (shf d ω.1, shf d ω.2.1, shf d ω.2.2)

def stp3 (d : ℝ≥0) (ω : Om) : Om := (stp d ω.1, stp d ω.2.1, stp d ω.2.2)

lemma cont_W (ω : Om) : Continuous (W ω) := by
  unfold W
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma meas_W (t : ℝ≥0) : Measurable fun ω : Om => W ω t := by
  unfold W
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · exact (meas_ev t).comp measurable_fst
  · exact (meas_ev t).comp (measurable_fst.comp measurable_snd)
  · exact (meas_ev t).comp (measurable_snd.comp measurable_snd)

lemma meas_shf3 (d : ℝ≥0) : Measurable (shf3 d) :=
  ((meas_shf d).comp measurable_fst).prodMk
    (((meas_shf d).comp (measurable_fst.comp measurable_snd)).prodMk
      ((meas_shf d).comp (measurable_snd.comp measurable_snd)))

lemma meas_stp3 (d : ℝ≥0) : Measurable (stp3 d) :=
  ((meas_stp d).comp measurable_fst).prodMk
    (((meas_stp d).comp (measurable_fst.comp measurable_snd)).prodMk
      ((meas_stp d).comp (measurable_snd.comp measurable_snd)))

lemma W_shf (d s : ℝ≥0) (ω : Om) : W (shf3 d ω) s = W ω (d + s) - W ω d := by
  unfold W shf3
  ext i
  fin_cases i <;> simp

lemma W_stp (d : ℝ≥0) (ω : Om) : W (stp3 d ω) d = W ω d := by
  unfold W stp3
  simp

/-! ## The Markov property -/

/-- `s` is the past and `h` the future of a sample: the future is a fresh sample independent of the past. -/
def Fresh {α : Type*} [MeasurableSpace α] (μ : Measure α) (s h : α → α) : Prop :=
  ∀ F : α × α → ℝ≥0∞, Measurable F → ∫⁻ a, F (s a, h a) ∂μ = ∫⁻ a, ∫⁻ a', F (s a, a') ∂μ ∂μ

lemma Fresh.prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] {s h : α → α} {s' h' : β → β} (hs : Measurable s) (hh : Measurable h) (hs' : Measurable s')
    (hh' : Measurable h') (H : Fresh μ s h) (H' : Fresh ν s' h') :
    Fresh (μ.prod ν) (Prod.map s s') (Prod.map h h') := by
  intro F hF
  have hF4 : Measurable fun q : (α × α) × (β × β) => F ((q.1.1, q.2.1), (q.1.2, q.2.2)) :=
    hF.comp (by fun_prop)
  have h1 : Measurable fun p : α × β => F (Prod.map s s' p, Prod.map h h' p) :=
    hF.comp ((hs.prodMap hs').prodMk (hh.prodMap hh'))
  have h2 : Measurable fun p : α × β => ∫⁻ q, F (Prod.map s s' p, q) ∂μ.prod ν :=
    (Measurable.lintegral_prod_right' (ν := μ.prod ν) hF).comp (hs.prodMap hs')
  rw [lintegral_prod _ h1.aemeasurable, lintegral_prod _ h2.aemeasurable]
  -- freshness of the second sample
  have step1 : ∀ a, ∫⁻ b, F (Prod.map s s' (a, b), Prod.map h h' (a, b)) ∂ν
      = ∫⁻ b, ∫⁻ b', F ((s a, s' b), (h a, b')) ∂ν ∂ν := fun a =>
    H' (fun q => F ((s a, q.1), (h a, q.2))) (hF.comp (by fun_prop))
  simp only [step1]
  have hG : Measurable fun p : α × β => ∫⁻ b', F ((s p.1, s' p.2), (h p.1, b')) ∂ν :=
    Measurable.lintegral_prod_right' (ν := ν) (f := fun q : (α × β) × β => F ((s q.1.1, s' q.1.2), (h q.1.1, q.2)))
      (hF.comp (by fun_prop))
  rw [lintegral_lintegral_swap (f := fun a b => ∫⁻ b', F ((s a, s' b), (h a, b')) ∂ν) hG.aemeasurable]
  -- freshness of the first sample
  have step2 : ∀ b, ∫⁻ a, ∫⁻ b', F ((s a, s' b), (h a, b')) ∂ν ∂μ
      = ∫⁻ a, ∫⁻ a', ∫⁻ b', F ((s a, s' b), (a', b')) ∂ν ∂μ ∂μ := fun b =>
    H (fun q => ∫⁻ b', F ((q.1, s' b), (q.2, b')) ∂ν)
      (Measurable.lintegral_prod_right' (ν := ν) (f := fun r : (α × α) × β => F ((r.1.1, s' b), (r.1.2, r.2)))
        (hF.comp (by fun_prop)))
  simp only [step2]
  have hK : Measurable fun p : α × β => ∫⁻ a', ∫⁻ b', F ((s p.1, s' p.2), (a', b')) ∂ν ∂μ := by
    have : Measurable fun r : (α × β) × α => ∫⁻ b', F ((s r.1.1, s' r.1.2), (r.2, b')) ∂ν :=
      Measurable.lintegral_prod_right' (ν := ν)
        (f := fun q : ((α × β) × α) × β => F ((s q.1.1.1, s' q.1.1.2), (q.1.2, q.2))) (hF.comp (by fun_prop))
    exact Measurable.lintegral_prod_right' (ν := μ) this
  rw [lintegral_lintegral_swap (f := fun b a => ∫⁻ a', ∫⁻ b', F ((s a, s' b), (a', b')) ∂ν ∂μ)
    (hK.comp measurable_swap).aemeasurable]
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  rw [lintegral_prod (fun q : α × β => F (Prod.map s s' (a, b), q)) (hF.comp (by fun_prop)).aemeasurable]
  rfl

lemma fresh_line (d : ℝ≥0) : Fresh wiener (stp d) (shf d) := fun _ hF => markov d hF

lemma markov3 (d : ℝ≥0) {F : Om × Om → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (stp3 d ω, shf3 d ω) ∂W3 = ∫⁻ ω, ∫⁻ ω', F (stp3 d ω, ω') ∂W3 ∂W3 :=
  (Fresh.prod (meas_stp d) (meas_shf d) ((meas_stp d).prodMap (meas_stp d)) ((meas_shf d).prodMap (meas_shf d))
    (fresh_line d) (Fresh.prod (meas_stp d) (meas_shf d) (meas_stp d) (meas_shf d) (fresh_line d) (fresh_line d))) F hF

/-! ## The density of the norm -/

/-- The law of `√t` times a standard Gaussian vector. -/
def G3 (t : ℝ≥0) : Measure E3 := (Measure.pi fun _ : Fin 3 => gaussianReal 0 t).map (WithLp.toLp 2)

lemma G3_eq (t : ℝ≥0) : G3 t = (stdGaussian E3).map (fun z => √t • z) := by
  have h1 : (Measure.pi fun _ : Fin 3 => gaussianReal 0 t)
      = (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).map (fun v i => √t * v i) := by
    have : ∀ _ : Fin 3, gaussianReal 0 t = (gaussianReal 0 1).map (√t * ·) := fun _ => by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.eq (Real.sq_sqrt t.2).symm
    conv_lhs => enter [1, i]; rw [this i]
    exact (Measure.pi_map_pi (fun _ => (measurable_const_mul _).aemeasurable)).symm
  have hm : Measurable fun v : Fin 3 → ℝ => fun i => √t * v i :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).const_mul _
  have hl : Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) := (PiLp.continuous_toLp 2 _).measurable
  unfold G3
  rw [h1, Measure.map_map hl hm, ← map_pi_eq_stdGaussian, Measure.map_map (measurable_const_smul _) hl]
  rfl

lemma meas_ev3 (t : ℝ≥0) : Measurable fun ω : Om => ![ω.1 t, ω.2.1 t, ω.2.2 t] := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact (meas_ev t).comp measurable_fst
  · exact (meas_ev t).comp (measurable_fst.comp measurable_snd)
  · exact (meas_ev t).comp (measurable_snd.comp measurable_snd)

lemma pi3 (t : ℝ≥0) : (Measure.pi fun _ : Fin 3 => gaussianReal 0 t) = W3.map (fun ω => ![ω.1 t, ω.2.1 t, ω.2.2 t]) := by
  have h1 : wiener.map (fun ω : Path => ω t) = gaussianReal 0 t := (pre.hasLaw_eval t).map_eq
  refine (Measure.pi_eq fun s hs => ?_)
  rw [Measure.map_apply (meas_ev3 t) (MeasurableSet.univ_pi hs)]
  have e : (fun ω : Om => ![ω.1 t, ω.2.1 t, ω.2.2 t]) ⁻¹' (univ.pi s)
      = ((fun ω : Path => ω t) ⁻¹' s 0) ×ˢ (((fun ω : Path => ω t) ⁻¹' s 1) ×ˢ ((fun ω : Path => ω t) ⁻¹' s 2)) := by
    ext ω
    simp [Fin.forall_fin_succ, Set.mem_pi]
  rw [e, W3, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, ← h1, Measure.map_apply (meas_ev t) (hs 0),
    Measure.map_apply (meas_ev t) (hs 1), Measure.map_apply (meas_ev t) (hs 2), mul_assoc]

lemma map_W (t : ℝ≥0) : W3.map (fun ω => W ω t) = G3 t := by
  unfold G3
  rw [pi3, Measure.map_map (PiLp.continuous_toLp 2 _).measurable (meas_ev3 t)]
  rfl

lemma norm_axis (x : ℝ) (v : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 ![x, 0, 0] : E3) + WithLp.toLp 2 v‖ = √((x + v 0) ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [sq_abs]

lemma G3_lint_axis {t : ℝ≥0} (ht : t ≠ 0) {x : ℝ} (hx : 0 ≤ x) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H ‖(WithLp.toLp 2 ![x, 0, 0] : E3) + z‖ ∂G3 t = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (rho t x r) * H r := by
  have hl : Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) := (PiLp.continuous_toLp 2 _).measurable
  have hf : Measurable fun z : E3 => H ‖(WithLp.toLp 2 ![x, 0, 0] : E3) + z‖ :=
    hH.comp (measurable_const.add measurable_id).norm
  rw [G3, lintegral_map hf hl, ← radial_axis ht hx hH]
  simp only [norm_axis]
  set I : ℝ × ℝ × ℝ → ℝ≥0∞ := fun q => H (√((x + q.1) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) with hI
  have hIm : Measurable I := hH.comp (by fun_prop)
  have hg : Measurable fun a : ℝ => ENNReal.ofReal (g t a) :=
    ENNReal.measurable_ofReal.comp (measurable_g.comp (f := fun a : ℝ => (t, a)) (by fun_prop))
  have hlaw : (Measure.pi fun _ : Fin 3 => gaussianReal 0 t).map (fun v => (v 0, (v 1, v 2)))
      = (gaussianReal 0 t).prod ((gaussianReal 0 t).prod (gaussianReal 0 t)) := by
    have hm : Measurable fun v : Fin 3 → ℝ => (v 0, (v 1, v 2)) := by fun_prop
    have h1 : wiener.map (fun ω : Path => ω t) = gaussianReal 0 t := (pre.hasLaw_eval t).map_eq
    rw [pi3, Measure.map_map hm (meas_ev3 t), ← h1, Measure.map_prod_map _ _ (meas_ev t) (meas_ev t),
      Measure.map_prod_map _ _ (meas_ev t) ((meas_ev t).prodMap (meas_ev t))]
    rfl
  have h1 : ∫⁻ v, H (√((x + v 0) ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ∂Measure.pi (fun _ : Fin 3 => gaussianReal 0 t)
      = ∫⁻ q, I q ∂(gaussianReal 0 t).prod ((gaussianReal 0 t).prod (gaussianReal 0 t)) := by
    have hm : Measurable fun v : Fin 3 → ℝ => (v 0, (v 1, v 2)) := by fun_prop
    rw [← hlaw, lintegral_map hIm hm]
  rw [h1, lintegral_prod _ hIm.aemeasurable]
  have e : gaussianReal 0 t = volume.withDensity (fun a => ENNReal.ofReal (g t a)) := by
    rw [gaussianReal_of_var_ne_zero _ ht]; rfl
  have h2 : ∀ a, ∫⁻ p, I (a, p) ∂(gaussianReal 0 t).prod (gaussianReal 0 t)
      = ∫⁻ p : ℝ × ℝ, I (a, p) * ENNReal.ofReal (g t p.1 * g t p.2) := by
    intro a
    have hIa : Measurable fun p : ℝ × ℝ => I (a, p) := hIm.comp measurable_prodMk_left
    rw [e, prod_withDensity hg hg, ← Measure.volume_eq_prod,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hIa]
    refine lintegral_congr fun p => ?_
    rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul (g_nonneg _ _)]
  simp only [h2]
  have h3 : Measurable fun a => ∫⁻ p : ℝ × ℝ, I (a, p) * ENNReal.ofReal (g t p.1 * g t p.2) := by
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure (ℝ × ℝ)))
      (f := fun q : ℝ × (ℝ × ℝ) => I q * ENNReal.ofReal (g t q.2.1 * g t q.2.2)) (hIm.mul ?_)
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact measurable_g.comp (f := fun q : ℝ × (ℝ × ℝ) => (t, q.2.1)) (by fun_prop)
    · exact measurable_g.comp (f := fun q : ℝ × (ℝ × ℝ) => (t, q.2.2)) (by fun_prop)
  conv_lhs => rw [e]
  rw [lintegral_withDensity_eq_lintegral_mul _ hg h3]
  refine lintegral_congr fun a => ?_
  rw [Pi.mul_apply, mul_comm]
  simp only [hI]
  rw [← lintegral_mul_const']
  exact ENNReal.ofReal_ne_top

/-- The law of the norm of `a + √t Z`. -/
lemma G3_lint {t : ℝ≥0} (ht : t ≠ 0) (a : E3) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H ‖a + z‖ ∂G3 t = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (rho t ‖a‖ r) * H r := by
  set e : E3 := WithLp.toLp 2 ![‖a‖, 0, 0] with he
  have hn : ‖a‖ = ‖e‖ := by
    have := norm_axis ‖a‖ 0
    have e0 : (WithLp.toLp 2 (0 : Fin 3 → ℝ) : E3) = 0 := rfl
    rw [e0, add_zero] at this
    rw [he, this]
    simp [Real.sqrt_sq (norm_nonneg a)]
  set R := (Submodule.span ℝ {a - e})ᗮ.reflection with hR
  have hRa : R a = e := Submodule.reflection_sub hn
  have hinv : (G3 t).map R = G3 t := by
    have hm : Measurable fun z : E3 => √t • z := measurable_const_smul _
    rw [G3_eq, Measure.map_map R.continuous.measurable hm]
    have hcomp : (R : E3 → E3) ∘ (fun z => √t • z) = (fun z => √t • z) ∘ R := by
      funext z; simp
    rw [hcomp, ← Measure.map_map hm R.continuous.measurable, stdGaussian_map]
  have hf : Measurable fun z : E3 => H ‖e + z‖ := hH.comp (measurable_const.add measurable_id).norm
  rw [← G3_lint_axis ht (norm_nonneg a) hH]
  conv_rhs => rw [← he, ← hinv, lintegral_map hf R.continuous.measurable]
  refine lintegral_congr fun z => ?_
  rw [← hRa, ← map_add, R.norm_map]

lemma step3 {t : ℝ≥0} (ht : t ≠ 0) (a : E3) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H ‖a + W ω t‖ ∂W3 = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (rho t ‖a‖ r) * H r := by
  have hf : Measurable fun z : E3 => H ‖a + z‖ := hH.comp (measurable_const.add measurable_id).norm
  rw [← G3_lint ht a hH, ← map_W t, lintegral_map hf (meas_W t)]

/-! ## Finite dimensional densities of the norm -/

def KR : (n : ℕ) → (Fin n → ℝ≥0) → ℝ → ((Fin n → ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, Φ => Φ Fin.elim0
  | n + 1, d, x, Φ => ∫⁻ r in Ioi 0, ENNReal.ofReal (rho (d 0) x r) * KR n (Fin.tail d) r (fun v => Φ (Fin.cons r v))

def rval (n : ℕ) (d : Fin n → ℝ≥0) (a : E3) (ω : Om) : Fin n → ℝ := fun i => ‖a + W ω (∑ j ∈ Finset.Iic i, d j)‖

lemma meas_rval (n : ℕ) (d : Fin n → ℝ≥0) (a : E3) : Measurable (rval n d a) :=
  measurable_pi_iff.2 fun _ => (measurable_const.add (meas_W _)).norm

lemma rval_succ (n : ℕ) (d : Fin (n + 1) → ℝ≥0) (a : E3) (ω : Om) :
    rval (n + 1) d a ω = Fin.cons ‖a + W ω (d 0)‖ (rval n (Fin.tail d) (a + W ω (d 0)) (shf3 (d 0) ω)) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    have : Finset.Iic (0 : Fin (n + 1)) = {0} := by
      ext j; simp
    simp [rval, this]
  | succ i =>
    simp only [rval, Fin.cons_succ, W_shf, sum_Iic_succ]
    rw [add_add_sub_cancel]

lemma meas_KR {α : Type*} [MeasurableSpace α] : ∀ (n : ℕ) (d : Fin n → ℝ≥0) {Φ : α × (Fin n → ℝ) → ℝ≥0∞},
    Measurable Φ → Measurable fun p : α × ℝ => KR n d p.2 (fun v => Φ (p.1, v)) := by
  intro n
  induction n generalizing α with
  | zero => intro d Φ hΦ; exact hΦ.comp (f := fun p : α × ℝ => (p.1, Fin.elim0)) (by fun_prop)
  | succ n ih =>
    intro d Φ hΦ
    simp only [KR]
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
      (f := fun q : (α × ℝ) × ℝ => ENNReal.ofReal (rho (d 0) q.1.2 q.2)
        * KR n (Fin.tail d) q.2 (fun v => Φ (q.1.1, Fin.cons q.2 v))) ?_
    refine Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp
        (measurable_rho.comp (f := fun q : (α × ℝ) × ℝ => (d 0, q.1.2, q.2)) (by fun_prop))
    · have hΨ : Measurable fun p : (α × ℝ) × (Fin n → ℝ) => Φ (p.1.1, Fin.cons p.1.2 p.2) :=
        hΦ.comp ((measurable_fst.comp measurable_fst).prodMk
          ((meas_cons n).comp (f := fun p : (α × ℝ) × (Fin n → ℝ) => (p.1.2, p.2)) (by fun_prop)))
      exact (ih (α := α × ℝ) (Fin.tail d) hΨ).comp (f := fun q : (α × ℝ) × ℝ => ((q.1.1, q.2), q.2)) (by fun_prop)

lemma rad_fdd : ∀ (n : ℕ) (d : Fin n → ℝ≥0), (∀ i, d i ≠ 0) → ∀ (a : E3) {Φ : (Fin n → ℝ) → ℝ≥0∞}, Measurable Φ →
    ∫⁻ ω, Φ (rval n d a ω) ∂W3 = KR n d ‖a‖ Φ := by
  intro n
  induction n with
  | zero =>
    intro d _ a Φ _
    have : ∀ ω, rval 0 d a ω = Fin.elim0 := fun ω => funext fun i => i.elim0
    simp [this, KR]
  | succ n ih =>
    intro d hd a Φ hΦ
    have hcm : Measurable fun p : Om × Om => a + W p.1 (d 0) := measurable_const.add ((meas_W _).comp measurable_fst)
    set F : Om × Om → ℝ≥0∞ := fun p => Φ (Fin.cons ‖a + W p.1 (d 0)‖ (rval n (Fin.tail d) (a + W p.1 (d 0)) p.2))
      with hF
    have hFm : Measurable F := by
      refine hΦ.comp ((meas_cons n).comp (hcm.norm.prodMk (measurable_pi_iff.2 fun i => ?_)))
      exact (hcm.add ((meas_W _).comp measurable_snd)).norm
    have e1 : ∀ ω, Φ (rval (n + 1) d a ω) = F (stp3 (d 0) ω, shf3 (d 0) ω) := fun ω => by
      simp only [hF, W_stp, rval_succ]
    set H : ℝ → ℝ≥0∞ := fun r => KR n (Fin.tail d) r (fun v => Φ (Fin.cons r v)) with hH
    have hHm : Measurable H :=
      (meas_KR n (Fin.tail d) (α := ℝ) (Φ := fun p => Φ (Fin.cons p.1 p.2)) (hΦ.comp (meas_cons n))).comp
        (f := fun r : ℝ => (r, r)) (by fun_prop)
    have e2 : ∀ ω, ∫⁻ ω', F (stp3 (d 0) ω, ω') ∂W3 = H ‖a + W ω (d 0)‖ := fun ω => by
      simp only [hF, W_stp, hH]
      exact ih (Fin.tail d) (fun i => hd _) (a + W ω (d 0))
        (hΦ.comp ((meas_cons n).comp (f := fun v : Fin n → ℝ => (‖a + W ω (d 0)‖, v)) (by fun_prop)))
    simp only [e1]
    rw [markov3 (d 0) hFm]
    simp only [e2]
    rw [step3 (hd 0) a hHm]
    rfl

/-- From a positive start the densities of the norm are those of the killed motion weighted by the position. -/
lemma KR_eq : ∀ (n : ℕ) (d : Fin n → ℝ≥0) {x : ℝ}, 0 < x → ∀ {Φ : (Fin n → ℝ) → ℝ≥0∞}, Measurable Φ →
    KR n d x Φ = ENNReal.ofReal x⁻¹ * K n d x (fun v => Φ v * ENNReal.ofReal (vlast x v)) := by
  intro n
  induction n with
  | zero =>
    intro d x hx Φ _
    have : vlast x (Fin.elim0 : Fin 0 → ℝ) = x := rfl
    simp only [KR, K, this]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 hx.le), inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one, mul_one]
  | succ n ih =>
    intro d x hx Φ hΦ
    simp only [KR, K]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0:ℝ) < r := hr
    have hΦr : Measurable fun v : Fin n → ℝ => Φ (Fin.cons r v) :=
      hΦ.comp ((meas_cons n).comp (f := fun v : Fin n → ℝ => (r, v)) (by fun_prop))
    rw [ih (Fin.tail d) hr0 hΦr]
    simp only [vlast_cons]
    have e : ENNReal.ofReal (rho (d 0) x r) * ENNReal.ofReal r⁻¹
        = ENNReal.ofReal x⁻¹ * ENNReal.ofReal (k (d 0) x r) := by
      rw [← ENNReal.ofReal_mul (rho_nonneg _ hx.le hr0.le), ← ENNReal.ofReal_mul (inv_nonneg.2 hx.le), rho,
        if_neg hx.ne']
      congr 1
      have := hr0.ne'; have := hx.ne'
      field_simp
    rw [← mul_assoc, e, mul_assoc]

/-! ## The norm as a path -/

def rpath (a : E3) (ω : Om) : Path := ⟨fun t => ‖a + W ω t‖, (continuous_const.add (cont_W ω)).norm⟩

@[simp] lemma rpath_apply (a : E3) (ω : Om) (t : ℝ≥0) : rpath a ω t = ‖a + W ω t‖ := rfl

lemma meas_rpath (a : E3) : Measurable (rpath a) := meas_path fun t => (measurable_const.add (meas_W t)).norm

lemma W_zero_ae : ∀ᵐ ω ∂W3, W ω 0 = 0 := by
  have h1 : ∀ᵐ ω ∂W3, ω.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae zero_ae
  have h2 : ∀ᵐ ω ∂W3, ω.2.1 0 = 0 := by
    have : ∀ᵐ p ∂wiener.prod wiener, p.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae zero_ae
    exact Measure.quasiMeasurePreserving_snd.ae this
  have h3 : ∀ᵐ ω ∂W3, ω.2.2 0 = 0 := by
    have : ∀ᵐ p ∂wiener.prod wiener, p.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae zero_ae
    exact Measure.quasiMeasurePreserving_snd.ae this
  filter_upwards [h1, h2, h3] with ω e1 e2 e3
  ext i
  fin_cases i <;> simp [W, e1, e2, e3]

end MoT.Pf.S04_L2
