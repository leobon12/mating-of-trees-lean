import MoT.S17BRB

/-!
# S17BR, fifth part: the curve at a point drawn by the area

`atRoot γ p s`: the curve re-rooted at the quantum time `s`, in area time. By 17.N17.2 it has the law of the curve when the new root is a fixed
point; the field is independent of the curve, so the same holds for almost every point of the area, that is for almost every quantum time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc
open IGBlueprint.Lib.N32_2Fin (meas_eval Hit meas_hit)
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd cur meas_cur through_lt)

namespace MoT.S17BR

/-- The curve re-rooted at the quantum time `s`, in area time. -/
def atRoot (γ : ℝ) (p : PlaneField × Contour) (s : ℝ) : Contour := clocked volume (reroot (quantumCurve γ p.1 p.2) s)

/-- The first visit of `z`, as a function of point and curve. -/
def visit (w : ℂ × Contour) : ℝ := if w.2 ∈ Gd then w.2.through w.1 else 0

theorem meas_visit : Measurable visit := by
  refine measurable_of_Iio fun r => ?_
  have hG : MeasurableSet {w : ℂ × Contour | w.2 ∈ Gd} := meas_gd.preimage measurable_snd
  have e : visit ⁻¹' Iio r = ({w | w.2 ∈ Gd} ∩ ⋃ (a : ℚ) (b : ℚ) (_ : a < b ∧ (b : ℝ) < r), {w | Hit w.2.η a b w.1}) ∪
      ({w | w.2 ∈ Gd}ᶜ ∩ {_w | (0 : ℝ) < r}) := by
    ext w
    by_cases hc : w.2 ∈ Gd
    · simp [visit, hc, through_lt hc, and_assoc]
    · simp [visit, hc]
  rw [e]
  refine (hG.inter ?_).union (hG.compl.inter (MeasurableSet.const _))
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_setOfPred.2 ((meas_hit a b).comp (measurable_snd.prodMk measurable_fst))

/-- The curve re-rooted at the first visit of `z`. -/
def moved (w : ℂ × Contour) : Contour := ⟨fun s => cur (visit w + s) w.2 - cur (visit w) w.2⟩

theorem meas_moved : Measurable moved := by
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun s => ?_) ?_
  · exact (meas_cur.comp ((meas_visit.add_const s).prodMk measurable_snd)).sub
      (meas_cur.comp (meas_visit.prodMk measurable_snd))
  · have : (fun w : ℂ × Contour => decide (Continuous (moved w).η)) = fun _ => true := by
      funext w
      refine decide_eq_true (Continuous.sub ?_ continuous_const)
      have h1 : Continuous fun t => cur t w.2 := by
        by_cases hc : w.2 ∈ Gd
        · simpa only [cur, ite_eq_left hc] using hc.1.1
        · simpa only [cur, ite_eq_right hc] using continuous_const
      exact h1.comp (continuous_const.add continuous_id)
    rw [this]; exact measurable_const

theorem moved_eq {c : Contour} (hc : c ∈ Gd) (z : ℂ) : moved (z, c) = reroot c (c.through z) := by
  have h1 : visit (z, c) = c.through z := ite_eq_left hc
  have h2 : ∀ t, cur t c = c.η t := fun t => ite_eq_left hc
  refine congrArg Contour.mk (funext fun s => ?_)
  rw [h1, h2, h2]

theorem ae_moved {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {N : Set Contour} (hN : ∀ᵐ c ∂curveLaw γ, c ∈ N) (z : ℂ) :
    ∀ᵐ c ∂curveLaw γ, moved (z, c) ∈ N := by
  have hl := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
  have h1 := ae_of_ae_map (p := fun c => c ∈ N) hl.1 (by rw [hl.2]; exact hN)
  filter_upwards [h1, curveLaw_good hγ] with c h2 h3
  rw [moved_eq ⟨h3.1.1, h3.1.2.1⟩]; exact h2

/-- For almost every field and curve, the curve at almost every point of the area. -/
theorem ae_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {N : Set Contour} (hNm : MeasurableSet N) (hN : ∀ᵐ c ∂curveLaw γ, c ∈ N) :
    ∀ᵐ p ∂pairLaw γ, ∀ᵐ z ∂planeArea γ p.1, moved (z, p.2) ∈ N := by
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have := cone_prob hγ
  obtain ⟨κ, hκ, he⟩ := MoT.Pf.S17_N17_3b.sfinite (MoT.Pf.S17_N17_3c.inputs hγ).meas
  have hA : ∀ h, planeArea γ h = κ h := fun h => (he h).symm
  set κ' : Kernel (PlaneField × Contour) ℂ := κ.comap Prod.fst measurable_fst with hκ'
  have hD : MeasurableSet {w : (PlaneField × Contour) × ℂ | moved (w.2, w.1.2) ∉ N} :=
    (hNm.preimage (meas_moved.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).compl
  have hQ : MeasurableSet {p : PlaneField × Contour | κ' p {z | moved (z, p.2) ∉ N} ≠ 0} :=
    (measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hD) measurable_const).compl
  have h1 : ∀ h : PlaneField, ∀ᵐ c ∂curveLaw γ, ∀ᵐ z ∂κ h, moved (z, c) ∈ N := fun h => by
    have : SFinite (κ h) := inferInstance
    refine (Measure.ae_ae_comm (μ := curveLaw γ) (ν := κ h) (p := fun c z => moved (z, c) ∈ N)
      (hNm.preimage (meas_moved.comp measurable_swap))).2 (Eventually.of_forall fun z => ae_moved hγ hN z)
  have h2 : (pairLaw γ) {p : PlaneField × Contour | κ' p {z | moved (z, p.2) ∉ N} ≠ 0} = 0 := by
    refine (Measure.measure_prod_null hQ).2 (Eventually.of_forall fun h => ?_)
    refine measure_mono_null ?_ (ae_iff.1 (h1 h))
    intro c hc hc'
    exact hc (ae_iff.1 hc')
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with p hp
  rw [hA]
  exact ae_iff.2 (not_not.1 hp)

/-- **The curve at almost every quantum time.** -/
theorem ae_times {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {N : Set Contour} (hNm : MeasurableSet N) (hN : ∀ᵐ c ∂curveLaw γ, c ∈ N) :
    ∀ᵐ p ∂pairLaw γ, ∀ᵐ s : ℝ, atRoot γ p s ∈ N := by
  filter_upwards [ae_area hγ hNm hN, MoT.Pf.S17_N17_3.n17_3_area γ hγ _ _ _ (coupled_pair hγ),
    MoT.Pf.S17_N17_3.quantum_clock γ hγ _ _ _ (coupled_pair hγ), coupled_timed hγ (coupled_pair hγ)] with p h1 h2 h3 h4
  obtain ⟨hmap, -, hmul, -⟩ := h2
  obtain ⟨hc, σ, h0, hσ⟩ := h4
  have hcont : Continuous (quantumCurve γ p.1 p.2).η := h3.2.1.1
  have hz : ∀ᵐ z ∂planeArea γ p.1, moved (z, p.2) ∈ N ∧ ¬((quantumCurve γ p.1 p.2).η ⁻¹' {z}).Nontrivial :=
    h1.and (measure_eq_zero_iff_ae_notMem.1 hmul)
  rw [hmap] at hz
  filter_upwards [ae_of_ae_map hcont.measurable.aemeasurable hz] with s hs
  obtain ⟨h5, h6⟩ := hs
  have hval : (quantumCurve γ p.1 p.2).η s = p.2.η (σ s) := by rw [hσ]; rfl
  have hfib : p.2.η ⁻¹' {(quantumCurve γ p.1 p.2).η s} = {σ s} := by
    refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · have hx' : p.2.η x = (quantumCurve γ p.1 p.2).η s := hx
      have h7 : σ.symm x ∈ (quantumCurve γ p.1 p.2).η ⁻¹' {(quantumCurve γ p.1 p.2).η s} := by
        show (quantumCurve γ p.1 p.2).η (σ.symm x) = _
        rw [← hx', hσ]
        exact congrArg p.2.η (σ.apply_symm_apply x)
      have h8 : σ.symm x = s := not_nontrivial_iff.1 h6 h7 rfl
      show x = σ s
      rw [← h8, σ.apply_symm_apply]
    · rw [mem_singleton_iff.1 hx]; exact hval.symm
  have hthr : p.2.through ((quantumCurve γ p.1 p.2).η s) = σ s := by
    show sInf _ = _
    rw [hfib, csInf_singleton]
  rw [moved_eq ⟨hc.1, hc.2.1⟩, hthr] at h5
  show clocked volume (reroot (quantumCurve γ p.1 p.2) s) ∈ N
  rw [hσ, (clocked_reroot hc σ s).2]
  exact h5

end MoT.S17BR
