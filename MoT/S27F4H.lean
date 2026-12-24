import MoT.S27F4G
import MoT.S27F2
import MoT.Pf.S27_F3j
import MoT.S27F4D
import MoT.S27F4E

/-!
# 27.F4, part H: the expectations; the running supremum moves only by jumps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec27
open scoped NNReal ENNReal

namespace MoT.S27F4

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- A function of the depth has the same mean for the reversed path. -/
lemma mean_rev (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hc : ∀ ω, IsCadlag (path X ω)) (h0 : ∀ ω, X 0 ω = 0) (t : ℝ≥0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (-infOn (rev (path X ω) t) 0 t) ∂P = ∫⁻ ω, g (-infOn (path X ω) 0 t) ∂P := by
  have h1 := Pf.S27_F1.identDistrib_of_isPosStable (isPosStable_rev hp hX h0 t) hX
  have hm : Measurable fun x : ℝ≥0 → ℝ => g (supG (fun s => -x s) t) :=
    hg.comp ((measurable_supG t).comp (Measurable.of_eval fun s => (measurable_pi_apply s).neg))
  have h2 := (h1.comp hm).lintegral_eq
  have e : ∀ x : ℝ≥0 → ℝ, IsCadlag x → supG (fun s => -x s) t = -infOn x 0 t := fun x hx => by
    have hx' : IsCadlag fun s => -x s := hx.continuous_comp continuous_neg
    rw [supG_eq hx', neg_infOn]
  have e1 : ∀ ω, g (-infOn (rev (path X ω) t) 0 t) = g (supG (fun s => -rev (path X ω) t s) t) := fun ω => by
    rw [e _ (isCadlag_rev (hc ω) (h0 ω) t)]
  have e2 : ∀ ω, g (-infOn (path X ω) 0 t) = g (supG (fun s => -path X ω s) t) := fun ω => by rw [e _ (hc ω)]
  rw [lintegral_congr e1, lintegral_congr e2]
  exact h2

/-- The depth at an independent exponential time. -/
lemma mean_depth (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, ∫⁻ ω, g (-infOn (path X ω) 0 s.toNNReal) ∂P ∂expMeasure 1 = ∫⁻ u, g u ∂expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h := MoT.Pf.S27_F3.f3_depth_at_exp hp hX 1 one_pos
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

/-- Trivial marks. -/
def triv : Kernel ℝ Unit := Kernel.const ℝ (Measure.dirac ())

instance : IsMarkovKernel triv := by unfold triv; infer_instance

omit [IsProbabilityMeasure P] in
lemma hasMarks_triv (X : ℝ≥0 → Ω → ℝ) : HasMarks triv X (fun _ _ => ()) P := by
  refine ⟨measurable_const, fun n V _ _ _ G _ A _ => ?_⟩
  by_cases hA : ∀ i, () ∈ A i
  · have h1 : ∀ i, (Measure.dirac ()) (A i) = 1 := fun i => by
      rw [show A i = univ from eq_univ_of_forall fun _ => hA i]; simp
    simp [triv, hA, h1]
  · obtain ⟨i, hi⟩ := not_forall.1 hA
    have h1 : (Measure.dirac ()) (A i) = 0 := by
      rw [show A i = ∅ from eq_empty_of_forall_notMem fun _ => hi]; simp
    have h2 : ∏ i, (Measure.dirac ()) (A i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h1
    simp only [triv, Kernel.const_apply, h2, hA, ofPred_false, inter_empty, measure_empty, lintegral_zero]

/-- The test function: discounted size of the jump above the predictable distance. -/
def tst (q : ℝ≥0 × (ℝ≥0 → ℝ) × ℝ × Unit) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-q.1)) * ENNReal.ofReal (q.2.2.1 - bb q.2.1)

lemma measurable_tst : Measurable tst := by
  have h1 : Measurable fun q : ℝ≥0 × (ℝ≥0 → ℝ) × ℝ × Unit => q.2.2.1 - bb q.2.1 :=
    (measurable_snd.snd.fst).sub (measurable_bb.comp measurable_snd.fst)
  have h2 : Measurable fun q : ℝ≥0 × (ℝ≥0 → ℝ) × ℝ × Unit => ENNReal.ofReal (Real.exp (-q.1)) := by fun_prop
  exact h2.mul h1.ennreal_ofReal

/-- The inner integral of the compensation formula. -/
lemma inner_eq (p : ℝ) {x : ℝ≥0 → ℝ} (h1 : Measurable fun t : ℝ≥0 => bb (stopBefore x t)) :
    ∫⁻ q : ℝ≥0 × ℝ × Unit, tst (q.1, stopBefore x q.1, q.2) ∂(leb.prod (levyUp p ⊗ₘ triv)) =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * ovr p (bb (stopBefore x t)) ∂leb := by
  have h2 : Measurable fun q : ℝ≥0 × ℝ × Unit => ENNReal.ofReal (Real.exp (-q.1)) * ENNReal.ofReal (q.2.1 - bb (stopBefore x q.1)) := by
    have h3 : Measurable fun q : ℝ≥0 × ℝ × Unit => q.2.1 - bb (stopBefore x q.1) :=
      (measurable_snd.fst).sub (h1.comp measurable_fst)
    have h4 : Measurable fun q : ℝ≥0 × ℝ × Unit => ENNReal.ofReal (Real.exp (-q.1)) := by fun_prop
    exact h4.mul h3.ennreal_ofReal
  simp only [tst]
  rw [lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun t => ?_
  dsimp only
  generalize bb (stopBefore x t) = b
  have h5 : Measurable fun y : ℝ × Unit => ENNReal.ofReal (y.1 - b) := by fun_prop
  rw [lintegral_const_mul _ h5, Measure.lintegral_compProd h5]
  simp only [triv, Kernel.const_apply, lintegral_dirac]
  rw [ovr]

lemma measurable_dist (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω)) :
    Measurable fun q : Ω × ℝ≥0 => bb (stopBefore (path X q.1) q.2) := by
  have hst0 : Measurable fun q : Ω × ℝ≥0 => stopBefore (path X q.1) q.2 := measurable_pi_iff.2 fun s =>
    Measurable.ite (measurableSet_lt measurable_const measurable_snd) ((hm s).comp measurable_fst) (measurable_joint_left hm hc)
  exact measurable_bb.comp hst0

/-- The compensation formula for the test function. -/
lemma comp_le (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω)) :
    ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * ovr p (bb (stopBefore (path X ω) t)) ∂leb ∂P ≤
      ∫⁻ ω, ∑' r : jumps (path X ω), ENNReal.ofReal (Real.exp (-(r : ℝ≥0))) * ENNReal.ofReal (supJump (path X ω) r) ∂P := by
  have hst := measurable_dist hm hc
  have h1 : ∀ ω, Measurable fun t : ℝ≥0 => bb (stopBefore (path X ω) t) := fun ω =>
    hst.comp (measurable_const.prodMk measurable_id)
  refine le_trans (lintegral_mono fun ω => (inner_eq p (h1 ω)).ge) ?_
  refine le_trans (MoT.S27F2.f2_compensation_path hp hX (hasMarks_triv X) tst measurable_tst).ge ?_
  refine lintegral_mono fun ω => ENNReal.tsum_le_tsum fun r => ?_
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (jump_sub_bb (hc ω) r.2)) _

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

end MoT.S27F4
