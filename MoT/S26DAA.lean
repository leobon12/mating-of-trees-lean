import MoT.S25FL3A
import MoT.Pf.S24_N10b

/-!
# 26.D, part A: the Borel event "the area is an area of the median chart"

`Fine γ`: if the area of the half-plane field is finite, it does not charge vertical and horizontal lines and charges open sets. "No line has mass" is
said without an uncountable quantifier: almost every point `z` lies on a vertical (horizontal) line without mass. So the event is Borel
(`meas_fine`); it gives `IsHalfArea` (`fine_area`), and almost every field which is locally a GFF has it (`ae_fine`, from `qArea_isHalfArea`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Pf.S24_N10 (IsHalfArea)

variable {γ : ℝ}

/-- Almost every point lies on a level line of `f` without mass. -/
def NoLine (f : ℂ → ℝ) (m : Measure ℂ) : Prop := m {z | m {w | f w = f z} ≠ 0} = 0

theorem noLine_iff {f : ℂ → ℝ} {m : Measure ℂ} : NoLine f m ↔ ∀ c, m {w | f w = c} = 0 := by
  constructor
  · intro h c
    by_contra hc
    refine hc (measure_mono_null (fun z (hz : f z = c) => ?_) h)
    show m {w | f w = f z} ≠ 0
    rw [hz]; exact hc
  · intro h
    have e : {z | m {w | f w = f z} ≠ 0} = ∅ := eq_empty_of_forall_notMem fun z hz => hz (h _)
    unfold NoLine
    rw [e, measure_empty]

/-- The event. -/
def Fine (γ : ℝ) : Set HField :=
  {h | qArea γ h univ < ⊤ → NoLine Complex.re (qArea γ h) ∧ NoLine Complex.im (qArea γ h) ∧
    ∀ q, (points (S25FL3.cell q)).Nonempty → qArea γ h (points (S25FL3.cell q)) ≠ 0}

theorem meas_noLine (γ : ℝ) {f : ℂ → ℝ} (hf : Measurable f) : MeasurableSet {h : HField | NoLine f (qArea γ h)} := by
  have h1 : MeasurableSet {q : ℂ × HField | qArea γ q.2 {w | f w = f q.1} = 0} :=
    S08K.measurableSet_null γ hWin (A := fun z => {w | f w = f z})
      (measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst))
  have h2 : MeasurableSet {q : HField × ℂ | q.2 ∈ {z | qArea γ q.1 {w | f w = f z} ≠ 0}} := by
    have h3 : MeasurableSet {q : ℂ × HField | qArea γ q.2 {w | f w = f q.1} = 0}ᶜ := h1.compl
    exact measurable_swap h3
  have h4 := S08K.measurableSet_null γ hWin (A := fun h : HField => {z | qArea γ h {w | f w = f z} ≠ 0}) h2
  exact (measurable_id.prodMk measurable_id : Measurable fun h : HField => (h, h)) h4

theorem meas_fine (γ : ℝ) : MeasurableSet (Fine γ) := by
  have hQ : ∀ B, MeasurableSet B → Measurable fun h : HField => qArea γ h B := fun B hB =>
    (Measure.measurable_coe hB).comp (S08K.area_meas γ hWin)
  have e : Fine γ = {h | qArea γ h univ < ⊤}ᶜ ∪ ({h | NoLine Complex.re (qArea γ h)} ∩ ({h | NoLine Complex.im (qArea γ h)} ∩
      ⋂ q, {h | (points (S25FL3.cell q)).Nonempty → qArea γ h (points (S25FL3.cell q)) ≠ 0})) := by
    ext h
    simp only [Fine, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_iInter]
    exact imp_iff_not_or
  rw [e]
  refine (measurableSet_lt (hQ _ .univ) measurable_const).compl.union ((meas_noLine γ Complex.measurable_re).inter
    ((meas_noLine γ Complex.measurable_im).inter (MeasurableSet.iInter fun q => ?_)))
  by_cases hq : (points (S25FL3.cell q)).Nonempty
  · simp only [hq, true_imp_iff]
    exact (hQ _ (S25FL3.cell q).isOpen.measurableSet (measurableSet_singleton 0)).compl
  · simp only [hq, false_imp_iff]
    exact MeasurableSet.univ

theorem fine_area {h : HField} (H : h ∈ Fine γ) (hfin : qArea γ h univ < ⊤) : IsHalfArea (qArea γ h) := by
  obtain ⟨h1, h2, h3⟩ := H hfin
  refine ⟨⟨hfin⟩, (Pf.S24_N11.qArea_props γ h).1, fun B hB hBo ⟨z, hz⟩ => ?_, noLine_iff.1 h1, noLine_iff.1 h2⟩
  obtain ⟨q, hq, hsub⟩ := S25FL3.exists_cell hBo hz (hB hz)
  exact (pos_iff_ne_zero.2 (h3 q ⟨z, hq⟩)).trans_le (measure_mono hsub)

theorem ae_fine (hγ : γ ∈ Ioo 0 2) {μ : Measure HField} (hμ : Anc.LocGFF hWin μ) : ∀ᵐ h ∂μ, h ∈ Fine γ := by
  filter_upwards [Pf.S24_N10.qArea_isHalfArea hγ μ hμ] with h H hfin
  obtain ⟨-, -, h1, h2, h3⟩ := H ⟨hfin⟩
  exact ⟨noLine_iff.2 h2, noLine_iff.2 h3, fun q hq => (h1 _ (S25FL3.cell_le q) (S25FL3.cell q).isOpen hq).ne'⟩

/-- The same in a fixed chart. -/
theorem ae_fine_chart (hγ : γ ∈ Ioo 0 2) {μ : Measure HField} (hμ : Anc.LocGFF hWin μ) {ψ : ℂ → ℂ} (hψ : Conf ψ hWin hWin) :
    ∀ᵐ h ∂μ, chg γ hWin ψ h ∈ Fine γ :=
  ae_of_ae_map (measurable_chg γ hψ).aemeasurable (ae_fine hγ ((MoT.Sk03.text_closed γ).2.1 ψ hψ hμ))

end MoT.S26DA
