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

/-- The transition step: from age `u` to age `u + Δ` the points move by the killed kernel. -/
lemma lintegral_step {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}
    (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ) (hmk : GapMarkov θ n)
    {m : ℕ} (t : Fin (m + 2) → ℝ≥0) (h0 : 0 < t 0) (ht : StrictMono t) {Ψ : (Fin (m + 2) → ℂ) → ℝ≥0∞}
    (hΨ : Measurable Ψ) :
    ∫⁻ q in {q | t (Fin.last (m + 1)) < q.2}, Ψ (fun i => q.1 (t i)) ∂n
      = ∫⁻ q in {q | t (Fin.last m).castSucc < q.2},
          (∫⁻ z in sector θ, ENNReal.ofReal (coneKernel θ (t (Fin.last (m + 1)) - t (Fin.last m).castSucc : ℝ)
              (q.1 (t (Fin.last m).castSucc)) z)
            * Ψ (Fin.snoc (α := fun _ => ℂ) (fun i => q.1 (t i.castSucc)) z)) ∂n := by
  set u := t (Fin.last m).castSucc with hu
  set v := t (Fin.last (m + 1)) with hv
  have hu0 : 0 < u := h0.trans_le (ht.monotone (Fin.zero_le _))
  have huv : u < v := ht (Fin.castSucc_lt_last _)
  set Δ : ℝ≥0 := v - u with hΔ
  have hΔ0 : 0 < Δ := tsub_pos_of_lt huv
  have huΔ : u + Δ = v := add_tsub_cancel_of_le huv.le
  have hΔr : (Δ : ℝ) = v - u := NNReal.coe_sub huv.le
  have hti : ∀ i : Fin (m + 1), t i.castSucc ≤ u := fun i =>
    ht.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))
  have hsnoc : Measurable fun a : (Fin (m + 1) → ℂ) × ℂ => Fin.snoc (α := fun _ => ℂ) a.1 a.2 :=
    measurable_snoc measurable_fst measurable_snd
  set Φ : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) → ℝ≥0∞ := fun a =>
    {b : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) | Δ < b.2.2}.indicator
      (fun b => Ψ (Fin.snoc (α := fun _ => ℂ) (fun i => b.1 (t i.castSucc)) (b.2.1 Δ))) a with hΦ
  have hΦm : Measurable Φ := by
    have m1 : Measurable fun b : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) => fun i : Fin (m + 1) => b.1 (t i.castSucc) :=
      measurable_pi_iff.2 fun i => (ContinuousMap.measurable_eval _).comp measurable_fst
    have m2 : Measurable fun b : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) => b.2.1 Δ :=
      (ContinuousMap.measurable_eval _).comp (measurable_fst.comp measurable_snd)
    exact Measurable.indicator (hΨ.comp (measurable_snoc m1 m2))
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
  have hw : ∀ q : C(ℝ≥0, ℂ) × ℝ≥0, (fun i : Fin (m + 1) => window (fun s => q.1 s) 0 u (t i.castSucc))
      = fun i => q.1 (t i.castSucc) := fun q => funext fun i => window_apply q.1 (hti i)
  have h1 : ∫⁻ q in {q | v < q.2}, Ψ (fun i => q.1 (t i)) ∂n
      = ∫⁻ q in {q | u < q.2}, Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∂n := by
    have hsub : {q : C(ℝ≥0, ℂ) × ℝ≥0 | v < q.2} ⊆ {q | u < q.2} := fun q hq => huv.trans hq
    have e : (fun q : C(ℝ≥0, ℂ) × ℝ≥0 => Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)))
        = {q | v < q.2}.indicator fun q => Ψ (fun i => q.1 (t i)) := by
      funext q
      have hiff : Δ < q.2 - u ↔ v < q.2 := by rw [lt_tsub_iff_left, huΔ]
      simp only [hΦ, indicator_apply, mem_setOf_eq, hiff, hw, toC_shift_apply, huΔ]
      refine if_congr Iff.rfl (congrArg Ψ (funext fun i => ?_)) rfl
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]
      | cast i => rw [Fin.snoc_castSucc]
    rw [e, setLIntegral_indicator (measurableSet_alive v), inter_eq_self_of_subset_left hsub]
  rw [h1, hmk u hu0 Φ hΦm]
  refine lintegral_congr_ae ?_
  refine (ae_restrict_iff' (measurableSet_alive u)).2 (hpath.mono fun q hq hqu => ?_)
  have hy : q.1 u ∈ sector θ := hq.2 u ⟨hu0, hqu⟩
  dsimp only
  set y := q.1 u with hy'
  set F : ℂ → ℝ≥0∞ := fun z => Ψ (Fin.snoc (α := fun _ => ℂ) (fun i => q.1 (t i.castSucc)) z) with hF
  have hFm : Measurable F := hΨ.comp (measurable_snoc measurable_const measurable_id)
  set S : Set C(ℝ≥0, ℂ) := {w | (Δ : ℝ≥0∞) < exitTime (sector θ) fun s => y + w s} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_exit_right (MoT.Pf.S02_C1.isOpen_sector hθ) y)
  have h2 : (fun w : C(ℝ≥0, ℂ) => Φ (window (fun s => q.1 s) 0 u, exitRun θ y w))
      =ᵐ[wienerC] S.indicator fun w => F (y + w Δ) := by
    filter_upwards [ae_exit_wiener hθ hy] with w hfin
    have hiff : Δ < exitAge θ y w ↔ w ∈ S := by
      unfold exitAge
      rw [hS, mem_setOf_eq, ← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin.ne]
    simp only [hΦ, indicator_apply, mem_setOf_eq, exitRun_snd, hiff, hw]
    split_ifs with h
    · rw [exitRun_fst_apply, min_eq_left (hiff.2 h).le]
    · rfl
  rw [lintegral_congr_ae h2, lintegral_indicator hSm]
  have h3 := killed_wiener hθ hy hΔ0
  have h4 : ∫⁻ w in S, F (y + w Δ) ∂wienerC
      = ∫⁻ z, F z ∂((wienerC.restrict S).map fun w => y + w Δ) :=
    (lintegral_map hFm (measurable_const.add (ContinuousMap.measurable_eval _))).symm
  rw [h4, h3, hΔr, lintegral_withDensity_eq_lintegral_mul _ (by
    exact (measurable_coneKernel hθ y).ennreal_ofReal) hFm]
  rfl

lemma fddDens_snoc (θ : ℝ) {m : ℕ} (t : Fin (m + 2) → ℝ≥0) (y : Fin (m + 1) → ℂ) (z : ℂ) :
    fddDens θ t (Fin.snoc (α := fun _ => ℂ) y z) = fddDens θ (fun i : Fin (m + 1) => t i.castSucc) y
      * coneKernel θ ((t (Fin.last (m + 1)) : ℝ) - t (Fin.last m).castSucc) (y (Fin.last m)) z := by
  have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
  have e0 : Fin.snoc (α := fun _ => ℂ) y z 0 = y 0 := by
    rw [h0, Fin.snoc_castSucc]
  unfold fddDens
  rw [Fin.prod_univ_castSucc, e0, mul_assoc]
  simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.castSucc_zero]

lemma measurable_fddDens {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) :
    Measurable (fddDens θ t) := by
  unfold fddDens
  have h1 : Measurable fun y : Fin (m + 1) → ℂ => entrance (π / θ) (t 0) (y 0) := by
    have h2 : Measurable fun y : Fin (m + 1) → ℂ => harm (π / θ) (y 0) :=
      (measurable_harm _).comp (measurable_pi_apply _)
    unfold entrance
    exact (measurable_const.mul h2).mul (by fun_prop)
  refine h1.mul (Finset.measurable_prod _ fun i _ => ?_)
  have m : Measurable fun y : Fin (m + 1) → ℂ => (y i.castSucc, y i.succ) :=
    (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
  exact (measurable_coneKernel₂ hθ).comp m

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

lemma fddDens_nonneg {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {m : ℕ} {t : Fin (m + 1) → ℝ≥0} (ht : StrictMono t)
    {y : Fin (m + 1) → ℂ} (hy : ∀ i, y i ∈ sector θ) : 0 ≤ fddDens θ t y := by
  refine mul_nonneg (entrance_nonneg' hθ (t 0).2 (hy 0)) (Finset.prod_nonneg fun i _ => ?_)
  refine MoT.Pf.S02_C2iii.coneKernel_nonneg hθ ?_ (hy _) (hy _)
  exact sub_pos.2 (NNReal.coe_lt_coe.2 (ht i.castSucc_lt_succ))

/-- Integration over the last coordinate of a product of copies of `G` taken separately. -/
lemma setLIntegral_pi_snoc (G : Set ℂ) (hG : MeasurableSet G) {m : ℕ} {f : (Fin (m + 2) → ℂ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y in univ.pi fun _ => G, f y
      = ∫⁻ v in univ.pi fun _ : Fin (m + 1) => G, ∫⁻ z in G, f (Fin.snoc (α := fun _ => ℂ) v z) := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℂ) (Fin.last (m + 1))).symm with he
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℂ) (Fin.last (m + 1))).symm _
  have hap : ∀ a : ℂ × (Fin (m + 1) → ℂ), e a = Fin.snoc (α := fun _ => ℂ) a.2 a.1 := by
    intro a
    change Fin.insertNth (α := fun _ => ℂ) (Fin.last (m + 1)) a.1 a.2 = _
    rw [Fin.insertNth_last']
  have hpre : e ⁻¹' (univ.pi fun _ => G) = G ×ˢ univ.pi fun _ : Fin (m + 1) => G := by
    ext a
    simp only [mem_preimage, mem_univ_pi, mem_prod, hap]
    constructor
    · intro h
      refine ⟨by simpa using h (Fin.last _), fun i => by simpa using h i.castSucc⟩
    · rintro ⟨h1, h2⟩ i
      induction i using Fin.lastCases with
      | last => simpa using h1
      | cast i => simpa using h2 i
  rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_symm _ (by exact (hf.comp e.measurable).aemeasurable)]
  simp only [hap]

/-- The joint density of the positions at the ages `t₀ < ⋯ < t_m`, among excursions alive at `t_m`. -/
lemma lintegral_positions {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}
    (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ) (hmk : GapMarkov θ n)
    {H : ℝ} (hH0 : 0 ≤ H)
    (hent : ∀ t : ℝ≥0, 0 < t → ageMeas n t = (volume.restrict (sector θ)).withDensity fun y =>
      ENNReal.ofReal (H * entrance (π / θ) t y)) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), 0 < t 0 → StrictMono t → ∀ Ψ : (Fin (m + 1) → ℂ) → ℝ≥0∞, Measurable Ψ →
      ∫⁻ q in {q | t (Fin.last m) < q.2}, Ψ (fun i => q.1 (t i)) ∂n
        = ∫⁻ y in univ.pi fun _ => sector θ, ENNReal.ofReal (H * fddDens θ t y) * Ψ y := by
  have hGm := MoT.Pf.S02_C2iii.measurableSet_sector θ
  intro m
  induction m with
  | zero =>
    intro t h0 ht Ψ hΨ
    have hconst : Measurable fun z : ℂ => Ψ (fun _ => z) := hΨ.comp (measurable_pi_iff.2 fun _ => measurable_id)
    have e1 : ∀ q : C(ℝ≥0, ℂ) × ℝ≥0, (fun i => q.1 (t i)) = fun _ => q.1 (t 0) := fun q =>
      funext fun i => by rw [Fin.eq_zero i]
    have h1 : ∫⁻ q in {q | t (Fin.last 0) < q.2}, Ψ (fun i => q.1 (t i)) ∂n
        = ∫⁻ z, Ψ (fun _ => z) ∂ageMeas n (t 0) := by
      simp only [e1]
      exact (lintegral_map hconst (measurable_eval_fst _)).symm
    have hm : Measurable fun y : ℂ => ENNReal.ofReal (H * entrance (π / θ) (t 0) y) := by
      have h2 := measurable_harm (π / θ)
      unfold entrance
      exact (measurable_const.mul ((measurable_const.mul h2).mul (by fun_prop))).ennreal_ofReal
    rw [h1, hent _ h0, lintegral_withDensity_eq_lintegral_mul _ hm hconst]
    set e := (MeasurableEquiv.funUnique (Fin 1) ℂ).symm with he
    have hmp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℂ).symm _
    have hap : ∀ z : ℂ, e z = fun _ => z := fun z => rfl
    have hpre : e ⁻¹' (univ.pi fun _ => sector θ) = sector θ := by
      ext z
      simp only [mem_preimage, mem_univ_pi, hap]
      exact ⟨fun h => h 0, fun h _ => h⟩
    rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding, hpre]
    refine lintegral_congr fun z => ?_
    simp only [hap, Pi.mul_apply, fddDens, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | succ m ih =>
    intro t h0 ht Ψ hΨ
    set t' : Fin (m + 1) → ℝ≥0 := fun i => t i.castSucc with ht'
    have h0' : 0 < t' 0 := h0
    have htm : StrictMono t' := ht.comp Fin.strictMono_castSucc
    set Δ : ℝ := (t (Fin.last (m + 1)) : ℝ) - t (Fin.last m).castSucc with hΔ
    have hΔ0 : 0 < Δ := sub_pos.2 (NNReal.coe_lt_coe.2 (ht (Fin.castSucc_lt_last _)))
    have hsnoc : Measurable fun a : (Fin (m + 1) → ℂ) × ℂ => Fin.snoc (α := fun _ => ℂ) a.1 a.2 :=
      measurable_snoc measurable_fst measurable_snd
    set Ψ' : (Fin (m + 1) → ℂ) → ℝ≥0∞ := fun v => ∫⁻ z in sector θ,
      ENNReal.ofReal (coneKernel θ Δ (v (Fin.last m)) z) * Ψ (Fin.snoc (α := fun _ => ℂ) v z) with hΨ'
    have hinner : Measurable fun a : (Fin (m + 1) → ℂ) × ℂ =>
        ENNReal.ofReal (coneKernel θ Δ (a.1 (Fin.last m)) a.2) * Ψ (Fin.snoc (α := fun _ => ℂ) a.1 a.2) := by
      refine Measurable.mul (Measurable.ennreal_ofReal ?_) (hΨ.comp hsnoc)
      have m1 : Measurable fun a : (Fin (m + 1) → ℂ) × ℂ => (a.1 (Fin.last m), a.2) :=
        (measurable_pi_iff.1 measurable_fst (Fin.last m)).prodMk measurable_snd
      exact (measurable_coneKernel₂ hθ).comp m1
    have hΨ'm : Measurable Ψ' := hinner.lintegral_prod_right' (ν := volume.restrict (sector θ))
    have hstep := lintegral_step hθ hpath hmk t h0 ht hΨ
    have hih := ih t' h0' htm Ψ' hΨ'm
    have hmf : Measurable fun y => ENNReal.ofReal (H * fddDens θ t y) * Ψ y :=
      ((measurable_fddDens hθ t).const_mul H).ennreal_ofReal.mul hΨ
    rw [hstep, setLIntegral_pi_snoc _ hGm hmf]
    refine hih.trans (setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => hGm) fun v hv => ?_)
    have hv' : ∀ i, v i ∈ sector θ := fun i => hv i (mem_univ _)
    simp only [hΨ']
    rw [← lintegral_const_mul _ (by exact hinner.comp measurable_prodMk_left)]
    refine setLIntegral_congr_fun hGm fun z _ => ?_
    have hn : 0 ≤ H * fddDens θ t' v := mul_nonneg hH0 (fddDens_nonneg hθ htm hv')
    rw [fddDens_snoc, ← mul_assoc H, ENNReal.ofReal_mul hn, mul_assoc]

/-- **Finite dimensional densities with the exit point.** -/
theorem fdd_of {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}
    (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ) (hmk : GapMarkov θ n)
    {H : ℝ} (hH0 : 0 ≤ H)
    (hent : ∀ t : ℝ≥0, 0 < t → ageMeas n t = (volume.restrict (sector θ)).withDensity fun y =>
      ENNReal.ofReal (H * entrance (π / θ) t y))
    {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (h0 : 0 < t 0) (ht : StrictMono t) (Φ : (Fin (m + 1) → ℂ) × ℂ → ℝ≥0∞)
    (hΦ : Measurable Φ) :
    ∫⁻ q in {q | t (Fin.last m) < q.2}, Φ (fun i => q.1 (t i), q.1 q.2) ∂n
      = ∫⁻ y in univ.pi fun _ => sector θ, ENNReal.ofReal (H * fddDens θ t y)
          * ∫⁻ ξ, Φ (y, ξ) ∂onSides θ (fun ξ => exitDens (π / θ) ξ (y (Fin.last m))) := by
  rw [lintegral_exit_eq hθ hpath hmk t h0 ht hΦ]
  exact lintegral_positions hθ hpath hmk hH0 hent m t h0 ht
    (fun v => ∫⁻ ξ, Φ (v, ξ) ∂onSides θ (fun ξ => exitDens (π / θ) ξ (v (Fin.last m))))
    (measurable_lintegral_exit hΦ (measurable_pi_apply _))

end MoT.Pf.S02_C8b2
