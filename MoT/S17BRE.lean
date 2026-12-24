import MoT.S17BRB
import MoT.Pf.S17_N17W

/-!
# S17BR, sixth part: the law of field and curve after a small negative bump

`push f u p`: the field of `p` with `u f` added. For a test function `f ≤ 0` off the origin and the unit circle, and `0 < u < 1`, the law stays
absolutely continuous and changes little in total variation (`Pf.S17_N17W.ac_shift`, `Pf.S17_N17W.tv_shift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.S17BR

/-- The plane without the origin and the unit circle. -/
def offCircle : Set ℂ := {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1}

/-- A negative bump off the origin and the unit circle. -/
structure Dip (f : PlaneTest) : Prop where
  nonpos : ∀ z, f z ≤ 0
  supp : tsupport f ⊆ offCircle

theorem Dip.smul {f : PlaneTest} (hf : Dip f) {u : ℝ} (hu : 0 ≤ u) : Dip (u • f) where
  nonpos z := mul_nonpos_of_nonneg_of_nonpos hu (hf.nonpos z)
  supp := (closure_mono fun z (hz : u * f z ≠ 0) => right_ne_zero_of_mul hz).trans hf.supp

/-- The field with `u f` added; the curve is kept. -/
def push (f : PlaneTest) (u : ℝ) (p : PlaneField × Contour) : PlaneField × Contour := (p.1 + regular ⊤ (fun z => u * f z), p.2)

theorem test_loc (f : PlaneTest) (u : ℝ) : LocallyIntegrableOn (fun z => u * f z) (points (⊤ : Window)) :=
  ((continuous_const.mul f.contDiff.continuous).locallyIntegrable).locallyIntegrableOn _

theorem meas_push (f : PlaneTest) : Measurable fun w : ℝ × (PlaneField × Contour) => push f w.1 w.2 := by
  refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun w : ℝ × (PlaneField × Contour) => (w.2.1 + regular ⊤ (fun z => w.1 * f z)) φ) =
      fun w => w.2.1 φ + w.1 * ∫ z, f z * φ z := by
    funext w
    have h1 := IGBlueprint.Lib.N25_2.regular_apply (test_loc f w.1) φ
    show w.2.1 φ + regular ⊤ (fun z => w.1 * f z) φ = _
    rw [h1, ← integral_const_mul]
    simp only [mul_assoc]
  rw [e]
  exact ((IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id φ).comp (measurable_fst.comp measurable_snd)).add
    (measurable_fst.mul_const _)

theorem meas_add (g : PlaneField) : Measurable fun h : PlaneField => h + g := MoT.Pf.S17_N17_3b.meas_add_const g

theorem push_law {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (f : PlaneTest) (u : ℝ) : (pairLaw γ).map (push f u) =
    ((coneField γ (4 - γ ^ 2)).map fun h => h + regular ⊤ (fun z => u * f z)).prod (curveLaw γ) := by
  have := cone_prob hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have h := Measure.map_prod_map (coneField γ (4 - γ ^ 2)) (curveLaw γ) (meas_add (regular ⊤ (fun z => u * f z))) measurable_id
  rw [Measure.map_id] at h
  exact h.symm

theorem weight_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]

theorem push_ac {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {f : PlaneTest} (hf : Dip f) {u : ℝ} (hu : 0 ≤ u) :
    (pairLaw γ).map (push f u) ≪ pairLaw γ := by
  have := cone_prob hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  rw [push_law hγ]
  refine Measure.AbsolutelyContinuous.prod ?_ Measure.AbsolutelyContinuous.rfl
  have hd := hf.smul hu
  refine MoT.Pf.S17_N17W.ac_shift γ (4 - γ ^ 2) hγ (weight_pos hγ) (u • f) hd.supp fun r _ => ?_
  have h := intervalIntegral.integral_nonneg (μ := volume) (f := fun θ => -(u • f) (circleMap 0 r θ)) Real.two_pi_pos.le
    fun θ _ => neg_nonneg.2 (hd.nonpos _)
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem le_tv {Y : Type} [MeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set Y}
    (hA : MeasurableSet A) : ν A ≤ μ A + ENNReal.ofReal (IGBlueprint.tv μ ν) := by
  have hb : ∀ (ρ : Measure Y) [IsProbabilityMeasure ρ] (B : Set Y), (ρ B).toReal ≤ 1 := fun ρ _ B =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h1 : |(μ A).toReal - (ν A).toReal| ≤ IGBlueprint.tv μ ν := by
    refine le_csSup ⟨1, ?_⟩ ⟨A, hA, rfl⟩
    rintro _ ⟨B, -, rfl⟩
    rw [abs_le]
    constructor <;> linarith [hb μ B, hb ν B, ENNReal.toReal_nonneg (a := μ B), ENNReal.toReal_nonneg (a := ν B)]
  have h2 : (ν A).toReal ≤ (μ A).toReal + IGBlueprint.tv μ ν := by linarith [(abs_le.1 h1).1]
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν A), ← ENNReal.ofReal_toReal (measure_ne_top μ A),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ((abs_nonneg _).trans h1)]
  exact ENNReal.ofReal_le_ofReal h2

/-- The distance of the moved law of the cone. -/
def gap (γ : ℝ) (f : PlaneTest) (u : ℝ) : ℝ :=
  IGBlueprint.tv ((coneField γ (4 - γ ^ 2)).map fun h => h + regular ⊤ (fun z => u * f z)) (coneField γ (4 - γ ^ 2))

theorem gap_tendsto {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {f : PlaneTest} (hf : Dip f) : Tendsto (gap γ f) (𝓝 0) (𝓝 0) := by
  have h := MoT.Pf.S17_N17W.tv_shift γ (4 - γ ^ 2) hγ (weight_pos hγ) 1 (fun _ => f) fun _ => hf.supp
  have h1 : Tendsto (fun (u : ℝ) (_ : Fin 1) => u) (𝓝 0) (𝓝 0) :=
    tendsto_pi_nhds.2 fun _ => tendsto_id
  refine (h.comp h1).congr fun u => ?_
  simp only [Function.comp_apply, Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem pair_le {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (f : PlaneTest) (u : ℝ) {S : Set (PlaneField × Contour)} (hS : MeasurableSet S) :
    pairLaw γ S ≤ (pairLaw γ).map (push f u) S + ENNReal.ofReal (gap γ f u) := by
  have := cone_prob hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  set μ := (coneField γ (4 - γ ^ 2)).map fun h => h + regular ⊤ (fun z => u * f z) with hμ
  have : IsProbabilityMeasure μ := inferInstance
  rw [push_law hγ, pairLaw, Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
  calc ∫⁻ c, coneField γ (4 - γ ^ 2) ((fun h => (h, c)) ⁻¹' S) ∂curveLaw γ
      ≤ ∫⁻ c, (μ ((fun h => (h, c)) ⁻¹' S) + ENNReal.ofReal (gap γ f u)) ∂curveLaw γ :=
        lintegral_mono fun c => le_tv μ _ (measurable_prodMk_right hS)
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- A dip at a given disk. -/
theorem exists_dip {q : ℂ} {r : ℝ} (hr : 0 < r) (hs : Metric.closedBall q (2 * r) ⊆ offCircle) :
    ∃ f : PlaneTest, Dip f ∧ ∀ z ∈ Metric.ball q r, f z < 0 := by
  let β : ContDiffBump q := ⟨r, 2 * r, hr, by linarith⟩
  have hts : tsupport (fun z => -β z) = Metric.closedBall q (2 * r) := by
    rw [← β.tsupport_eq]
    exact congrArg closure (Function.support_neg (f := fun z => β z))
  refine ⟨⟨fun z => -β z, β.contDiff.neg, ?_, fun _ _ => trivial⟩, ⟨fun z => neg_nonpos.2 β.nonneg, ?_⟩, fun z hz => ?_⟩
  · show IsCompact (tsupport _)
    rw [hts]; exact isCompact_closedBall _ _
  · show tsupport (fun z => -β z) ⊆ _
    rw [hts]; exact hs
  · show -β z < 0
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
    norm_num

end MoT.S17BR
