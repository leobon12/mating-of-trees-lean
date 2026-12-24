import MoT.S27F4

/-!
# Piece 27.F9, part C: almost every stable path is good, without an open statement

The files of that prefix still name the open ones. Here the lemmas of `S27F4H` and `S27F4` which
depend on them are repeated, word for word, with the proved ones. When `S27F4` is changed to the proved names, this file can go.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec27 MoT.S27F4
open scoped NNReal ENNReal

namespace MoT.S27F9

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The depth at an independent exponential time. -/
lemma mean_depth (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, ∫⁻ ω, g (-infOn (path X ω) 0 s.toNNReal) ∂P ∂expMeasure 1 = ∫⁻ u, g u ∂expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h := Pf.S27_F3.f3_depth_at_exp hp hX 1 one_pos
  rw [Real.one_rpow] at h
  rw [← lintegral_prod_symm (fun z : Ω × ℝ => g (-infOn (path X z.1) 0 z.2.toNNReal)) (hg.comp_aemeasurable h.aemeasurable)]
  conv_rhs => rw [← h.map_eq]
  exact (lintegral_map' hg.aemeasurable h.aemeasurable).symm

/-- `E ∫ e^{-t} M_t dt ≤ 1`. -/
lemma mean_sup (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω))
    (h0 : ∀ ω, X 0 ω = 0) :
    ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (runSup (path X ω) t) ∂leb ∂P ≤ 1 := by
  have hjs := measurable_joint_sup hm hc
  have hj : Measurable fun q : Ω × ℝ≥0 => ENNReal.ofReal (Real.exp (-q.2)) * ENNReal.ofReal (runSup (path X q.1) q.2) :=
    Measurable.mul (by fun_prop) hjs.ennreal_ofReal
  rw [lintegral_lintegral_swap hj.aemeasurable]
  have h1 : ∀ t : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (runSup (path X ω) t) ∂P =
      ENNReal.ofReal (Real.exp (-t)) * ∫⁻ ω, ENNReal.ofReal (runSup (path X ω) t) ∂P := fun t =>
    lintegral_const_mul _ (hjs.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  simp_rw [h1]
  rw [lintegral_exp (f := fun t => ∫⁻ ω, ENNReal.ofReal (runSup (path X ω) t) ∂P)
    (Measurable.lintegral_prod_left' (f := fun q : Ω × ℝ≥0 => ENNReal.ofReal (runSup (path X q.1) q.2)) hjs.ennreal_ofReal),
    ← exp_mean, ← mean_depth hp hX ENNReal.measurable_ofReal]
  refine lintegral_mono fun s => ?_
  dsimp only
  set t := s.toNNReal
  have hMm : Measurable fun ω => runSup (path X ω) t := hjs.comp (measurable_id.prodMk measurable_const)
  have hstep : ∫⁻ ω, ENNReal.ofReal (runSup (path X ω) t - X t ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (-infOn (path X ω) 0 t) ∂P := by
    rw [← mean_rev hp hX hc h0 t ENNReal.measurable_ofReal]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_jump_zero hp hX t] with ω hω
    exact ENNReal.ofReal_le_ofReal (runSup_sub_le (hc ω) (h0 ω) hω)
  refine le_trans ?_ hstep
  -- the mean of `X_t` is at most zero
  have hnn : ∀ ω, 0 ≤ runSup (path X ω) t - X t ω := fun ω => sub_nonneg.2 (le_runSup (hc ω) le_rfl)
  have hMnn : ∀ ω, 0 ≤ runSup (path X ω) t := fun ω => (h0 ω).symm.le.trans (le_runSup (x := path X ω) (hc ω) zero_le)
  by_cases htop : ∫⁻ ω, ENNReal.ofReal (runSup (path X ω) t - X t ω) ∂P = ⊤
  · rw [htop]; exact le_top
  obtain ⟨hXi, hX0⟩ := mean_le hp hX t
  have hi : Integrable (fun ω => runSup (path X ω) t - X t ω) P := (lintegral_ofReal_ne_top_iff_integrable (hMm.sub (hm t)).aestronglyMeasurable (ae_of_all _ hnn)).1 htop
  have hMi : Integrable (fun ω => runSup (path X ω) t) P := (hi.add hXi).congr (ae_of_all _ fun ω => by simp)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn), ← ofReal_integral_eq_lintegral_ofReal hMi (ae_of_all _ hMnn)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := integral_sub hMi hXi
  rw [h2]
  linarith

/-- The time integral of the compensator is at least one. -/
lemma one_le_comp (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω))
    (h0 : ∀ ω, X 0 ω = 0) :
    1 ≤ ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * ovr p (bb (stopBefore (path X ω) t)) ∂leb ∂P := by
  have hov : Measurable fun q : Ω × ℝ≥0 => ovr p (bb (stopBefore (path X q.1) q.2)) :=
    (ovr_anti p).measurable.comp (measurable_dist hm hc)
  have hj : Measurable fun q : Ω × ℝ≥0 => ENNReal.ofReal (Real.exp (-q.2)) * ovr p (bb (stopBefore (path X q.1) q.2)) := by
    have h4 : Measurable fun q : Ω × ℝ≥0 => ENNReal.ofReal (Real.exp (-q.2)) := by fun_prop
    exact h4.mul hov
  have hmono : ∀ t : ℝ≥0, ∫⁻ ω, ovr p (-infOn (path X ω) 0 t) ∂P ≤ ∫⁻ ω, ovr p (bb (stopBefore (path X ω) t)) ∂P := by
    intro t
    refine (mean_rev hp hX hc h0 t (ovr_anti p).measurable).ge.trans (lintegral_mono_ae ?_)
    filter_upwards [ae_jump_zero hp hX t] with ω hω
    exact ovr_anti p ((bb_le (hc ω) hω).trans (runSup_sub_le (hc ω) (h0 ω) hω))
  calc (1 : ℝ≥0∞) = ∫⁻ s, ∫⁻ ω, ovr p (-infOn (path X ω) 0 s.toNNReal) ∂P ∂expMeasure 1 :=
        ((mean_depth hp hX (ovr_anti p).measurable).trans (exp_ovr hp)).symm
    _ ≤ ∫⁻ s, ∫⁻ ω, ovr p (bb (stopBefore (path X ω) s.toNNReal)) ∂P ∂expMeasure 1 := lintegral_mono fun s => hmono s.toNNReal
    _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * ∫⁻ ω, ovr p (bb (stopBefore (path X ω) t)) ∂P ∂leb :=
        (lintegral_exp (Measurable.lintegral_prod_left' hov)).symm
    _ = ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (Real.exp (-t)) * ovr p (bb (stopBefore (path X ω) t)) ∂P ∂leb :=
        lintegral_congr fun t => (lintegral_const_mul _ (hov.comp (measurable_id.prodMk measurable_const))).symm
    _ = _ := (lintegral_lintegral_swap hj.aemeasurable).symm

/-- `1 ≤ E ∑ e^{-r} ΔM_r`, by compensation. -/
lemma mean_jumps (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω))
    (h0 : ∀ ω, X 0 ω = 0) :
    1 ≤ ∫⁻ ω, ∑' r : jumps (path X ω), ENNReal.ofReal (Real.exp (-(r : ℝ≥0))) * ENNReal.ofReal (supJump (path X ω) r) ∂P :=
  (one_le_comp hp hX hm hc h0).trans (comp_le hp hX hm hc)

/-- **27.F4, the running supremum moves only by jumps**, for all times at once. -/
theorem sup_by_jumps (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun r : (jumps (path X ω) ∩ Iic t : Set ℝ≥0) => supJump (path X ω) r) (runSup (path X ω) t) := by
  obtain ⟨Y, hm, hc, h0, hXY⟩ := exists_regular hX
  have hY := posStable_congr hX hXY
  set U : Ω → ℝ≥0∞ := fun ω => ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (runSup (path Y ω) t) ∂leb with hU
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * upBy (path Y ω) 0 t ∂leb with hV
  have hM0 : ∀ ω, 0 ≤ runSup (path Y ω) 0 := fun ω => (h0 ω).symm.le.trans (le_runSup (x := path Y ω) (hc ω) le_rfl)
  have hVU : ∀ ω, V ω ≤ U ω := fun ω => lintegral_mono fun t => by
    gcongr
    exact (upBy_le (hc ω) zero_le).trans (ENNReal.ofReal_le_ofReal (sub_le_self _ (hM0 ω)))
  have hUm : Measurable U := Measurable.lintegral_prod_right' (f := fun q : Ω × ℝ≥0 =>
    ENNReal.ofReal (Real.exp (-q.2)) * ENNReal.ofReal (runSup (path Y q.1) q.2))
    (Measurable.mul (by fun_prop) (measurable_joint_sup hm hc).ennreal_ofReal)
  have hU1 : ∫⁻ ω, U ω ∂P ≤ 1 := mean_sup hp hY hm hc h0
  have hV1 : 1 ≤ ∫⁻ ω, V ω ∂P := (mean_jumps hp hY hm hc h0).trans (lintegral_mono fun ω => sum_le_int (hc ω))
  have hUfin : ∫⁻ ω, U ω ∂P ≠ ⊤ := (hU1.trans_lt ENNReal.one_lt_top).ne
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all P hVU) (ne_top_of_le_ne_top hUfin (lintegral_mono hVU)) hUm.aemeasurable
    (hU1.trans hV1)
  filter_upwards [hae, ae_lt_top hUm hUfin, hXY] with ω h1 h2 h3 t
  rw [h3]
  exact hasSum_of_int (hc ω) (h0 ω) h2.ne h1.ge t

/-- **(vertical)** for all times. -/
theorem ae_vertical (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ t, HasSum (fun r : jumps (path X ω) => height (path X ω) r t) (path X ω t - infOn (path X ω) 0 t) := by
  obtain ⟨Y, hm, hc, h0, hXY⟩ := exists_regular hX
  have hY := posStable_congr hX hXY
  obtain ⟨_, _, _, hj⟩ := Pf.S27_F1.stable_jumps hY hp one_pos
  have h1 : ∀ᵐ ω ∂P, ∀ i : ℕ × ℕ, HasSum (fun r : jumps (path Y ω) => height (path Y ω) r ((i.1 : ℝ≥0) / 2 ^ i.2))
      (path Y ω ((i.1 : ℝ≥0) / 2 ^ i.2) - infOn (path Y ω) 0 ((i.1 : ℝ≥0) / 2 ^ i.2)) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [sup_by_jumps hp (isPosStable_rev hp hY h0 ((i.1 : ℝ≥0) / 2 ^ i.2)), hj] with ω h2 h3
    exact vertical_of_rev (hc ω) (h0 ω) (h3.2.1 _) (h2 _).tsum_eq.ge
  filter_upwards [h1, hXY] with ω h2 h3
  rw [h3]
  refine vertical_of_dense (hc ω) fun t u htu => ?_
  obtain ⟨q, ⟨i, rfl⟩, hq⟩ := Pf.S27_F1.exists_dyadic htu
  exact ⟨_, hq, h2 i⟩

theorem ae_good_one (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, IsGoodPath (path X ω) := by
  obtain ⟨_, _, _, hj⟩ := Pf.S27_F1.stable_jumps hX hp one_pos
  filter_upwards [hj, hX.zero, Pf.S27_F3.f3_unbounded hp hX, Pf.S27_F3.f3_fall hp hX, MoT.S27F2.f2_strict hp hX, ae_vertical hp hX] with ω h1 h2 h3 h4 h5 h6
  exact ⟨h1.1, h2, h1.2.1, h3.2, h4, h5, h6⟩

open scoped Real Classical in
/-- **27.F4.** Almost every path of the spectrally positive stable process is good. -/
theorem ae_isGoodPath : ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p c : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c)
    (hX : IsPosStable p c X P), ∀ᵐ ω ∂P, IsGoodPath (path X ω) := by
  intro Ω mΩ P _ p c X hp hc hX
  set a : ℝ := c ^ (-(1 / p)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc _
  have hp0 : p ≠ 0 := by linarith [hp.1]
  have hap : c * a ^ p = 1 := by
    rw [ha, ← Real.rpow_mul hc.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one, mul_inv_cancel₀ hc.ne']
  have hY : IsPosStable p 1 (fun t ω => a * X t ω) P := by
    refine ⟨⟨fun t => (hX.meas t).const_mul a, ?_, ?_, ?_, ?_⟩, ?_⟩
    · filter_upwards [hX.zero] with ω h
      rw [h, mul_zero]
    · intro n t ht
      refine ((hX.indep n t ht).comp (fun _ y => a * y) fun _ => by fun_prop).congr fun i => ae_of_all _ fun ω => ?_
      simp only [Function.comp, mul_sub]
    · intro s t hst
      have := (hX.stat s t hst).comp (u := fun y : ℝ => a * y) (by fun_prop)
      simpa only [Function.comp_def, mul_sub] using this
    · filter_upwards [hX.cadlag] with ω h
      exact h.continuous_comp (continuous_const.mul continuous_id)
    · intro t l hl
      have h1 := hX.laplace t (l * a) (by positivity)
      rw [Real.mul_rpow hl ha0.le] at h1
      rw [show 1 * (t : ℝ) * l ^ p = c * t * (l ^ p * a ^ p) by rw [show c * t * (l ^ p * a ^ p) = (c * a ^ p) * t * l ^ p by ring, hap],
        ← h1]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      congr 1; ring
  filter_upwards [ae_good_one hp hY] with ω h
  have h2 := good_scale h (inv_pos.2 ha0)
  have h3 : (fun t => a⁻¹ * path (fun t ω => a * X t ω) ω t) = path X ω := by
    funext t; simp [path, ha0.ne']
  rwa [h3] at h2

end MoT.S27F9
