import MoT.Pf.S18_N5R
import MoT.Pf.S18_N5RC
import IGBlueprint.Lib.N27_4_CutCongr
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N37_3Gm

/-!
# 18.N18.5: the charts of a line as functions of its curve

The driving function is a Borel function of the curve, so the unzip map at a capacity time is one too, also with its values
on the real line. The length on the edge of a fixed chart, pushed to the slit, is then a measurable family of measures
indexed by the curve of the line and the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib.N5_2 MoT.Sfc MoT.Anc
open QuantumZipper (fwdMapInv revMap)
open scoped NNReal ENNReal

namespace MoT.Pf.S18_N5

/-- The driver read from the curve, started at zero. -/
def drv (g : Curve → ℝ≥0 → ℝ) (l : Curve) (s : ℝ) : ℝ := g l s.toNNReal - g l 0

/-- The unzip map at time `q` of the driver of `l`. -/
def uz (g : Curve → ℝ≥0 → ℝ) (q : ℝ≥0) (l : Curve) : ℂ → ℂ := fwdMapInv (drv g l) q

/-- The point `w`, raised to height `1 / (n + 1)` if it is lower. -/
def lift (n : ℕ) (w : ℂ) : ℂ := (w.re : ℂ) + ((max w.im (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I

/-- The unzip map, with its limits from above on the real line. -/
def chartOf (g : Curve → ℝ≥0 → ℝ) (q : ℝ≥0) (l : Curve) (w : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => uz g q l (lift n w)

theorem lift_im (n : ℕ) (w : ℂ) : (lift n w).im = max w.im (1 / ((n : ℝ) + 1)) := by
  simp [lift]

theorem lift_mem (n : ℕ) (w : ℂ) : lift n w ∈ IGBlueprint.H := by
  show 0 < (lift n w).im
  rw [lift_im]
  exact lt_max_of_lt_right (by positivity)

theorem continuous_lift (n : ℕ) : Continuous (lift n) := by
  unfold lift
  fun_prop

theorem tendsto_lift {w : ℂ} (hw : 0 ≤ w.im) : Tendsto (fun n => lift n w) atTop (𝓝 w) := by
  have h1 : Tendsto (fun n : ℕ => max w.im (1 / ((n : ℝ) + 1))) atTop (𝓝 (max w.im 0)) :=
    tendsto_const_nhds.max tendsto_one_div_add_atTop_nhds_zero_nat
  rw [max_eq_left hw] at h1
  have h2 := (tendsto_const_nhds (x := (w.re : ℂ))).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp h1).mul_const Complex.I)
  rw [Complex.re_add_im] at h2
  exact h2

theorem lift_eventually {w : ℂ} (hw : 0 < w.im) : ∀ᶠ n in atTop, lift n w = w := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hw] with n hn
  unfold lift
  rw [max_eq_left hn, Complex.re_add_im]

theorem measurable_lim {α : Type} [MeasurableSpace α] (F : ℕ → α → ℂ → ℂ) (hc : ∀ n a, Continuous (F n a))
    (hm : ∀ n w, Measurable fun a => F n a w) :
    Measurable fun p : α × ℂ => limUnder atTop fun n => F n p.1 p.2 := by
  refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  exact (measurable_uncurry_of_continuous_of_measurable (u := fun (w : ℂ) (a : α) => F n a w)
    (hc n) (hm n)).comp measurable_swap

section

variable {g : Curve → ℝ≥0 → ℝ} (hgm : ∀ t, Measurable fun l => g l t) (hgc : ∀ l, Continuous (g l))

theorem drv_zero (g : Curve → ℝ≥0 → ℝ) (l : Curve) : drv g l 0 = 0 := by simp [drv]

include hgc

theorem drv_cont (l : Curve) : Continuous (drv g l) :=
  ((hgc l).comp continuous_real_toNNReal).sub continuous_const

theorem uz_diff (q : ℝ≥0) (l : Curve) : DifferentiableOn ℂ (uz g q l) IGBlueprint.H :=
  QuantumZipper.RS.differentiableOn_fwdMapInv (drv_cont hgc l) (drv_zero g l) q.coe_nonneg

theorem uz_inj (q : ℝ≥0) (l : Curve) : InjOn (uz g q l) IGBlueprint.H :=
  QuantumZipper.RS.injOn_fwdMapInv_H (drv_cont hgc l) (drv_zero g l) q.coe_nonneg

theorem uz_maps (q : ℝ≥0) (l : Curve) : MapsTo (uz g q l) IGBlueprint.H IGBlueprint.H := fun _ hz =>
  QuantumZipper.RS.fwdMapInv_mem_H (drv_cont hgc l) (drv_zero g l) q.coe_nonneg hz

omit hgc in
theorem chartOf_eq (q : ℝ≥0) (l : Curve) {w : ℂ} (hw : 0 < w.im) : chartOf g q l w = uz g q l w := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [lift_eventually hw] with n hn
  rw [hn]

include hgm

theorem measurable_uz (q : ℝ≥0) {w : ℂ} (hw : 0 < w.im) : Measurable fun l => uz g q l w := by
  have ht : (0 : ℝ) ≤ q := q.2
  let Φ : C(Icc (0 : ℝ) q, ℝ) → ℂ := fun f => revMap (fun r => f (projIcc (0 : ℝ) (q : ℝ) ht r)) q w
  let p : Curve → C(Icc (0 : ℝ) q, ℝ) := fun l =>
    ⟨fun x => drv g l (q - x.1) - drv g l q,
      ((drv_cont hgc l).comp (continuous_const.sub continuous_subtype_val)).sub continuous_const⟩
  have hd : ∀ s : ℝ, Measurable fun l => drv g l s := fun s => (hgm _).sub (hgm _)
  have hp : Measurable p := ContinuousMap.measurable_iff_eval.2 fun x => (hd _).sub (hd _)
  have hcontf : ∀ f : C(Icc (0 : ℝ) q, ℝ), Continuous fun r => f (projIcc (0 : ℝ) (q : ℝ) ht r) := fun f =>
    f.continuous.comp continuous_projIcc
  have hΦ : Continuous Φ := by
    have hL : LipschitzWith ⟨Real.exp (2 * q / w.im ^ 2), by positivity⟩ Φ := by
      refine LipschitzWith.of_dist_le_mul fun f f' => ?_
      rw [dist_eq_norm]
      have := QuantumZipper.ReverseFlow.norm_revMap_sub_revMap_le _ _ (hcontf f) (hcontf f') w hw ht
        (ε := dist f f') (fun r _ => by
          rw [← Real.dist_eq]
          exact ContinuousMap.dist_apply_le_dist _)
      show ‖Φ f - Φ f'‖ ≤ Real.exp (2 * q / w.im ^ 2) * dist f f'
      linarith
    exact hL.continuous
  have heq : (fun l => uz g q l w) = Φ ∘ p := by
    funext l
    rw [uz, QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev _ (drv_cont hgc l) (drv_zero g l) ht hw]
    apply QuantumZipper.ReverseFlow.revMap_congr_drive
    intro r hr
    show drv g l (q - r) - drv g l q = drv g l (q - (projIcc (0 : ℝ) (q : ℝ) ht r : ℝ)) - drv g l q
    rw [projIcc_of_mem ht hr]
  rw [heq]
  exact hΦ.measurable.comp hp

theorem measurable_chartOf (q : ℝ≥0) : Measurable fun p : Curve × ℂ => chartOf g q p.1 p.2 := by
  have hc : ∀ (n : ℕ) (l : Curve), Continuous fun w => uz g q l (lift n w) := fun n l =>
    (uz_diff hgc q l).continuousOn.comp_continuous (continuous_lift n) fun w => lift_mem n w
  have hm : ∀ (n : ℕ) (w : ℂ), Measurable fun l => uz g q l (lift n w) := fun n w =>
    measurable_uz hgm hgc q (lift_mem n w)
  exact measurable_lim (fun n l w => uz g q l (lift n w)) hc hm

end

/-- The unzip map of a stage is the chart of its path. -/
theorem chart_agree {g : Curve → ℝ≥0 → ℝ} (hgc : ∀ l, Continuous (g l)) {X : Stage} (hW : Continuous X.W)
    (hW0 : X.W 0 = 0) {q : ℝ≥0} (hg : ∀ t ≤ q, g X.path t = X.W t) {F : ℂ → ℂ} (hF : EqOn F (X.unzip q) IGBlueprint.H)
    (hFc : ContinuousOn F {z | 0 ≤ z.im}) : EqOn (chartOf g q X.path) F {z | 0 ≤ z.im} := by
  have hu : uz g q X.path = X.unzip q := by
    refine IGBlueprint.Lib.N27_4.fwdMapInv_congr_Icc (drv_cont hgc _) (hW.comp continuous_real_toNNReal)
      q.coe_nonneg fun s hs => ?_
    have h1 : s.toNNReal ≤ q := Real.toNNReal_le_iff_le_coe.2 hs.2
    show g X.path s.toNNReal - g X.path 0 = X.W s.toNNReal
    rw [hg _ h1, hg 0 zero_le, hW0, sub_zero]
  intro w hw
  refine Tendsto.limUnder_eq ?_
  have h1 : Tendsto (fun n => F (lift n w)) atTop (𝓝 (F w)) := by
    refine (hFc w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_lift hw, Eventually.of_forall fun n => ?_⟩)
    exact le_of_lt (α := ℝ) (lift_mem n w)
  refine h1.congr fun n => ?_
  rw [hF (lift_mem n w), hu]

/-- The driver of a stage is continuous and starts at zero. -/
theorem stage_cont {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) (w : Word) (hw : w.ready) :
    ∀ᵐ X ∂stageLaw k w, Continuous X.W ∧ X.W 0 = 0 := by
  classical
  have hμ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, hRun, -, hmap⟩ := hμ
  have hXm : Measurable X := hRun.1
  have hrun : ∀ᵐ ω ∂e.law, X ω ∈ IGBlueprint.Lib.N2_8Transfer.G8 := by
    have hinj := IGBlueprint.Lib.N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hRun
    obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hRun
    filter_upwards [hae, hinj, hE.2.2.2.2] with ω hω hi hp
    exact IGBlueprint.Lib.N2_8Transfer.mem_G8 hω.1 hω.2 hp.1 hi
  have hae : ∀ᵐ a ∂stageLaw k w, a ∈ IGBlueprint.Lib.N2_8Transfer.G8 := by
    rw [← hmap]
    exact (ae_map_iff hXm.aemeasurable IGBlueprint.Lib.N2_8Transfer.measurableSet_G8).2 hrun
  filter_upwards [hae] with a ha
  exact ⟨(of_decide_eq_true ha.1).1, ha.2.1⟩

end MoT.Pf.S18_N5
