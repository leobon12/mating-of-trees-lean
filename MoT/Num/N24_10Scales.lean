import MoT.Num.N24_10Joint
import MoT.S24N12A

/-!
# 24.10: no thin intervals in the tagged beads, for all scales at once

`Setup`: the two facts by which the laws `E R` of the experiment at the scales `R` are compared with the law of the tagged bead and an independent filling: for bounded `R`
they are dominated by one law, and for large `R` they are near to the law of a long tagged bead. `thin_ev`: there is one radius so that for every `R`
the curve of the tagged bead in the chart of 24.6 has no thin interval, up to a small event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal NNReal

namespace MoT.Num.N24_10

open MoT.Sfc MoT.Sk24 MoT.Sk24t
open MoT.S24N12 (dilTag measurable_dilTag)

/-- The comparison of the laws `E R`, `R` the scale, with the tagged bead. Under the one law `Q` the variable `X` (field, place of the tag, filling) is a tagged bead with an independent filling. For
bounded `R` the laws `E R` are dominated by a multiple of `Q` (`low`); for large `R` the law of `X` under `E R` is near to that of a tagged bead of boundary length above `R` with an independent filling (`high`). -/
structure Setup {Y : Type} [MeasurableSpace Y] (γ : ℝ) (Q : Measure Y) (X : Y → (HField × ℝ) × (Fin 1 → Curve)) (E : ℝ → Measure Y) : Prop where
  prob : IsProbabilityMeasure Q
  meas : AEMeasurable X Q
  law : Q.map X = (tagBead γ).prod (fillLaw γ)
  low : ∀ R₁ : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R ≤ R₁, ∀ S, E R S ≤ C * Q S
  high : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R₀ > 0, ∀ R ≥ R₀, ∀ W, MeasurableSet W →
    E R {q | X q ∈ W} ≤ ((cond (tagBead γ) (longBead γ R)).prod (fillLaw γ)) W + ε

variable {Y : Type} [MeasurableSpace Y] {γ : ℝ} {Q : Measure Y} {X : Y → (HField × ℝ) × (Fin 1 → Curve)} {E : ℝ → Measure Y} {H : HField → ℝ}

/-- The point of the half-plane which goes to the centre of the disk. -/
def Upt (γ : ℝ) (H : HField → ℝ) (x : HField × ℝ) : ℂ := ((x.2 : ℝ) : ℂ) * (1 + Complex.I * ((Real.exp (-(H (dilTag γ 1 x) + 1)) : ℝ) : ℂ))

theorem measurable_Upt (γ : ℝ) (hH : Measurable H) : Measurable (Upt γ H) :=
  (Complex.measurable_ofReal.comp measurable_snd).mul (measurable_const.add (measurable_const.mul
    (Complex.measurable_ofReal.comp ((hH.comp (measurable_dilTag γ 1)).add_const 1).neg.exp)))

theorem Upt_mem {x : HField × ℝ} (hx : 0 < x.2) : Upt γ H x ∈ IGBlueprint.H := by
  show 0 < (Upt γ H x).im
  have : (Upt γ H x).im = x.2 * Real.exp (-(H (dilTag γ 1 x) + 1)) := by
    unfold Upt
    rw [Complex.im_ofReal_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [this]; exact mul_pos hx (Real.exp_pos _)

/-- The data for which the filling has a thin interval in the round chart with the centre `Upt`. -/
def Wt (γ : ℝ) (H : HField → ℝ) (δ r : ℝ) : Set ((HField × ℝ) × (Fin 1 → Curve)) := {x | 0 < x.1.2 ∧ (Upt γ H x.1, (x.2 0).rep) ∉ Gj δ r}

theorem measurable_Wt (hH : Measurable H) (δ r : ℝ) : MeasurableSet (Wt γ H δ r) := by
  refine (measurableSet_lt measurable_const measurable_fst.snd).inter (MeasurableSet.compl ?_)
  exact ((measurable_Upt γ hH).comp measurable_fst).prodMk (CurveRepMeasurable.measurable_rep.comp ((measurable_pi_apply 0).comp measurable_snd))
    (measurable_Gj δ r)

theorem Gj_anti {δ r r' : ℝ} (h : r' ≤ r) : Gj δ r ⊆ Gj δ r' := fun p ⟨h0, h1, h2⟩ => ⟨h0, h1, fun s t u hu w hw hd => by
  obtain ⟨z, hz, h3⟩ := h2 s t u hu w hw hd
  exact ⟨z, hz, fun y hy => h3 y (closedBall_subset_closedBall h hy)⟩⟩

/-- The thin event has small probability for each law `ν` of the field and the tag, if the filling is independent of them. -/
theorem prod_small (hK : dual (γ ^ 2) ∈ Ioo (4 : ℝ) 8) (hH : Measurable H) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r ≤ r₀, ∀ ν : Measure (HField × ℝ), ν univ ≤ 1 → (ν.prod (fillLaw γ)) (Wt γ H δ r) ≤ ε := by
  obtain ⟨r₀, h0, h⟩ := gj_small hK hδ hε
  refine ⟨r₀, h0, fun r hr ν hν => ?_⟩
  have hW := measurable_Wt (γ := γ) hH δ r
  rw [Measure.prod_apply hW]
  have hsec : ∀ a : HField × ℝ, fillLaw γ (Prod.mk a ⁻¹' Wt γ H δ r) ≤ ε := fun a => by
    by_cases ha : 0 < a.2
    · have hS : MeasurableSet (Prod.mk a ⁻¹' Wt γ H δ r) := measurable_prodMk_left hW
      have m1 : Measurable fun (b : Curve) (_ : Fin 1) => b := Measurable.of_eval fun _ => measurable_id
      unfold fillLaw
      rw [Measure.map_apply m1 hS]
      unfold chordFill
      rw [Measure.map_apply (measurable_plain hK) (m1 hS)]
      refine (measure_mono fun g hg => ?_).trans (h (Upt γ H a) (Upt_mem ha))
      exact fun hG => hg.2 (Gj_anti hr hG)
    · have : Prod.mk a ⁻¹' Wt γ H δ r = ∅ := eq_empty_of_forall_notMem fun b hb => ha hb.1
      rw [this, measure_empty]; exact zero_le
  calc _ ≤ ∫⁻ _, ε ∂ν := lintegral_mono hsec
    _ = ε * ν univ := lintegral_const _
    _ ≤ ε * 1 := mul_le_mul' le_rfl hν
    _ = ε := mul_one _

theorem cond_le_one {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (A : Set Z) : cond μ A univ ≤ 1 := by
  rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

theorem small_div {C ε : ℝ≥0∞} (hC : C ≠ ⊤) (hε : 0 < ε) : 0 < ε / (C + 1) ∧ C * (ε / (C + 1)) ≤ ε := by
  have h1 : C + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩
  refine ⟨ENNReal.div_pos hε.ne' h1, ?_⟩
  calc C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul' le_self_add le_rfl
    _ ≤ ε := ENNReal.mul_div_le

theorem Setup.bead (S : Setup γ Q X E) : IsProbabilityMeasure (tagBead γ) := by
  have := S.prob
  have h1 : IsProbabilityMeasure ((tagBead γ).prod (fillLaw γ)) := by rw [← S.law]; exact (Measure.isProbabilityMeasure_map_iff S.meas).2 inferInstance
  have h2 := h1.measure_univ
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := fillLaw γ), mul_one] at h2
  exact ⟨h2⟩

/-- **One radius for all scales.** -/
theorem thin_ev (S : Setup γ Q X E) (hK : dual (γ ^ 2) ∈ Ioo (4 : ℝ) 8) (hH : Measurable H) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r > 0, ∀ R, E R {q | X q ∈ Wt γ H δ r} ≤ ε := by
  have hb := S.bead
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨R₁, -, hhigh⟩ := S.high (ε / 2) hε2
  obtain ⟨C, hC, hlow⟩ := S.low R₁
  obtain ⟨c0, c1⟩ := small_div hC hε
  obtain ⟨ra, ha0, ha⟩ := prod_small hK hH hδ hε2
  obtain ⟨rb, hb0, hb'⟩ := prod_small hK hH hδ c0
  have hW := measurable_Wt (γ := γ) hH δ (min ra rb)
  refine ⟨min ra rb, lt_min ha0 hb0, fun R => ?_⟩
  rcases le_total R R₁ with h | h
  · refine (hlow R h _).trans ((mul_le_mul' le_rfl ?_).trans c1)
    rw [show {q | X q ∈ Wt γ H δ (min ra rb)} = X ⁻¹' Wt γ H δ (min ra rb) from rfl, ← Measure.map_apply_of_aemeasurable S.meas hW, S.law]
    exact hb' _ (min_le_right _ _) _ prob_le_one
  · refine (hhigh R h _ hW).trans ((add_le_add (ha _ (min_le_left _ _) _ (cond_le_one _ _)) le_rfl).trans ?_)
    rw [ENNReal.add_halves]

end MoT.Num.N24_10
