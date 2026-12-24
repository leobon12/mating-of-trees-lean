import MoT.Pf.S02_C8b2a

/-!
# Finite dimensional densities of the gap measure, with the exit point

The exit point from age `u`, the transition step, the joint density of the positions at ages `t₀ < ⋯ < t_m`, and the law of the
exit point.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.Pf.S02_C2i
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8b2

lemma measurable_snoc {β : Type*} [MeasurableSpace β] {m : ℕ} {f : β → Fin m → ℂ} {g : β → ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun b => Fin.snoc (α := fun _ => ℂ) (f b) (g b) := by
  refine measurable_pi_iff.2 fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hg
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact measurable_pi_iff.1 hf i

/-- The Markov property at age `u`, in the form of the typed statement. -/
def GapMarkov (θ : ℝ) (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) : Prop :=
  ∀ u : ℝ≥0, 0 < u → ∀ Φ : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) → ℝ≥0∞, Measurable Φ →
    ∫⁻ q in {q | u < q.2}, Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∂n
      = ∫⁻ q in {q | u < q.2}, ∫⁻ w, Φ (window (fun s => q.1 s) 0 u, exitRun θ (q.1 u) w) ∂wienerC ∂n

lemma window_apply (x : C(ℝ≥0, ℂ)) {s u : ℝ≥0} (h : s ≤ u) : window (fun r => x r) 0 u s = x s := by
  have hc : Continuous fun r => x (0 + min r u) := x.continuous.comp (by fun_prop)
  unfold window toC
  rw [dif_pos hc]
  simp [min_eq_left h]

lemma toC_shift_apply (x : C(ℝ≥0, ℂ)) (u s : ℝ≥0) : toC (fun r => x (u + r)) s = x (u + s) := by
  have hc : Continuous fun r => x (u + r) := x.continuous.comp (by fun_prop)
  unfold toC
  rw [dif_pos hc]
  rfl

lemma exitRun_snd (θ : ℝ) (y : ℂ) (w : C(ℝ≥0, ℂ)) : (exitRun θ y w).2 = exitAge θ y w := rfl

lemma exitRun_fst_apply (θ : ℝ) (y : ℂ) (w : C(ℝ≥0, ℂ)) (s : ℝ≥0) :
    (exitRun θ y w).1 s = y + w (min s (exitAge θ y w)) := by
  have hc : Continuous fun r => y + w (min r (exitAge θ y w)) :=
    continuous_const.add (w.continuous.comp (by fun_prop))
  simp only [exitRun, toC, dif_pos hc, ContinuousMap.coe_mk]

lemma exitRun_end (θ : ℝ) (y : ℂ) (w : C(ℝ≥0, ℂ)) :
    (exitRun θ y w).1 (exitRun θ y w).2 = exitPoint (sector θ) fun s => y + w s := by
  rw [exitRun_snd, exitRun_fst_apply, min_self]
  rfl

lemma measurable_eval₂ : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 q.2 :=
  (by fun_prop : Continuous fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 q.2).measurable

/-- The integral over the two boundary rays, written out. -/
lemma lintegral_onSides {θ : ℝ} {g : ℂ → ℝ} (hg : Measurable g) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f ξ ∂onSides θ g
      = (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r) * f r)
        + ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g (r * Complex.exp (θ * Complex.I)))
            * f (r * Complex.exp (θ * Complex.I)) := by
  have h1 : Measurable fun r : ℝ => (r : ℂ) := Complex.measurable_ofReal
  have h2 : Measurable fun r : ℝ => r * Complex.exp (θ * Complex.I) := h1.mul_const _
  have m1 : Measurable fun r : ℝ => ENNReal.ofReal (g r) := (hg.comp h1).ennreal_ofReal
  have m2 : Measurable fun r : ℝ => ENNReal.ofReal (g (r * Complex.exp (θ * Complex.I))) :=
    (hg.comp h2).ennreal_ofReal
  have f1 : Measurable fun r : ℝ => f r := hf.comp h1
  have f2 : Measurable fun r : ℝ => f (r * Complex.exp (θ * Complex.I)) := hf.comp h2
  unfold onSides
  rw [lintegral_add_measure, lintegral_map hf h1, lintegral_map hf h2,
    lintegral_withDensity_eq_lintegral_mul _ m1 f1, lintegral_withDensity_eq_lintegral_mul _ m2 f2]
  rfl

lemma measurable_harm (p : ℝ) : Measurable (harm p) := by
  unfold harm
  exact (measurable_norm.pow_const _).mul (Real.measurable_sin.comp (measurable_const.mul Complex.measurable_arg))

lemma measurable_exitDens₂ (p : ℝ) : Measurable fun q : ℂ × ℂ => exitDens p q.1 q.2 := by
  unfold exitDens
  have h1 : Measurable fun q : ℂ × ℂ => harm p q.2 := (measurable_harm p).comp measurable_snd
  have h2 : Measurable fun q : ℂ × ℂ => q.2 ^ (p : ℂ) - q.1 ^ (p : ℂ) :=
    (measurable_snd.pow_const _).sub (measurable_fst.pow_const _)
  exact (((measurable_const.mul (measurable_fst.norm.pow_const _)).div_const _).mul h1).div (h2.norm.pow_const _)

attribute [local irreducible] exitDens coneKernel entrance harm

/-- `∫ Φ(v, ξ)` against the exit law from the point `z v` is measurable in `v`. -/
lemma measurable_lintegral_exit {β : Type*} [MeasurableSpace β] {θ p : ℝ} {Φ : β × ℂ → ℝ≥0∞} (hΦ : Measurable Φ)
    {z : β → ℂ} (hz : Measurable z) :
    Measurable fun v => ∫⁻ ξ, Φ (v, ξ) ∂onSides θ (fun ξ => exitDens p ξ (z v)) := by
  have hg : ∀ y : ℂ, Measurable fun ξ => exitDens p ξ y := fun y =>
    (measurable_exitDens₂ p).comp (measurable_id.prodMk measurable_const)
  have e : (fun v => ∫⁻ ξ, Φ (v, ξ) ∂onSides θ (fun ξ => exitDens p ξ (z v)))
      = fun v => (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitDens p r (z v)) * Φ (v, r))
        + ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitDens p (r * Complex.exp (θ * Complex.I)) (z v))
            * Φ (v, r * Complex.exp (θ * Complex.I)) :=
    funext fun v => lintegral_onSides (hg (z v)) (hΦ.comp measurable_prodMk_left)
  rw [e]
  have key : ∀ c : ℝ → ℂ, Measurable c →
      Measurable fun v => ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitDens p (c r) (z v)) * Φ (v, c r) := by
    intro c hc
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun q : β × ℝ => ENNReal.ofReal (exitDens p (c q.2) (z q.1)) * Φ (q.1, c q.2)) ?_
    refine Measurable.mul (Measurable.ennreal_ofReal ?_)
      (hΦ.comp (measurable_fst.prodMk (hc.comp measurable_snd)))
    exact (measurable_exitDens₂ p).comp ((hc.comp measurable_snd).prodMk (hz.comp measurable_fst))
  exact (key _ Complex.measurable_ofReal).add (key _ (Complex.measurable_ofReal.mul_const _))

/-- The exit step: given the path up to age `t_m`, the exit point has the exit law from the position at that age. -/
lemma lintegral_exit_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}
    (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ) (hmk : GapMarkov θ n)
    {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (h0 : 0 < t 0) (ht : StrictMono t) {Φ : (Fin (m + 1) → ℂ) × ℂ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ q in {q | t (Fin.last m) < q.2}, Φ (fun i => q.1 (t i), q.1 q.2) ∂n
      = ∫⁻ q in {q | t (Fin.last m) < q.2},
          ∫⁻ ξ, Φ (fun i => q.1 (t i), ξ) ∂onSides θ (fun ξ => exitDens (π / θ) ξ (q.1 (t (Fin.last m)))) ∂n := by
  set u := t (Fin.last m) with hu
  have hu0 : 0 < u := h0.trans_le (ht.monotone (Fin.zero_le _))
  have hti : ∀ i, t i ≤ u := fun i => ht.monotone (Fin.le_last i)
  set Ψ : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) → ℝ≥0∞ := fun a => Φ (fun i => a.1 (t i), a.2.1 a.2.2) with hΨ
  have hΨm : Measurable Ψ := by
    refine hΦ.comp (Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) (measurable_eval₂.comp measurable_snd))
    exact (ContinuousMap.measurable_eval (t i)).comp measurable_fst
  have hv : ∀ q : C(ℝ≥0, ℂ) × ℝ≥0, (fun i => window (fun s => q.1 s) 0 u (t i)) = fun i => q.1 (t i) :=
    fun q => funext fun i => window_apply q.1 (hti i)
  have h1 : ∫⁻ q in {q | u < q.2}, Φ (fun i => q.1 (t i), q.1 q.2) ∂n
      = ∫⁻ q in {q | u < q.2}, Ψ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∂n := by
    refine setLIntegral_congr_fun (measurableSet_alive u) fun q hq => ?_
    simp only [hΨ, hv, toC_shift_apply]
    rw [add_tsub_cancel_of_le (le_of_lt hq)]
  rw [h1, hmk u hu0 Ψ hΨm]
  refine lintegral_congr_ae ?_
  refine (ae_restrict_iff' (measurableSet_alive u)).2 (hpath.mono fun q hq hqu => ?_)
  have hy : q.1 u ∈ sector θ := hq.2 u ⟨hu0, hqu⟩
  have h2 : ∀ w : C(ℝ≥0, ℂ), Ψ (window (fun s => q.1 s) 0 u, exitRun θ (q.1 u) w)
      = Φ (fun i => q.1 (t i), exitPoint (sector θ) fun s => q.1 u + w s) := by
    intro w
    simp only [hΨ, hv, exitRun_end]
  simp only [h2]
  rw [← exit_wiener hθ hy]
  exact (lintegral_map (f := fun ξ => Φ (fun i => q.1 (t i), ξ)) (hΦ.comp measurable_prodMk_left)
    (measurable_exitPoint_right (MoT.Pf.S02_C1.isOpen_sector hθ) _)).symm

lemma entrance_nonneg' {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {t : ℝ} (ht : 0 ≤ t) {y : ℂ} (hy : y ∈ sector θ) :
    0 ≤ entrance (π / θ) t y := by
  have hp := one_le_expo hθ
  have hb : 0 ≤ bConst (π / θ) := by
    unfold bConst
    have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < π / θ + 1)
    positivity
  unfold entrance
  exact mul_nonneg (mul_nonneg (mul_nonneg hb (Real.rpow_nonneg ht _))
    (MoT.Pf.S02_C3.harm_pos hθ hy).le) (Real.exp_pos _).le

end MoT.Pf.S02_C8b2
