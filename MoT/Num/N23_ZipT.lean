import MoT.Num.N23_ZipE
import MoT.Num.N23_ZipW
import IGBlueprint.Lib.N36_3NullAnalytic
import MoT.Anc_5_text

/-!
# `n23_zip`: the lengths after the cut

The rule of length and the comparison of the two lengths pass from the pair to the pair after the cut,
since both are the same functions of two variables with one law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open QuantumZipper (FieldSample)
open QuantumZipper.LocLen (arcLen)
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

variable {γ s : ℝ} {Y : HField → FieldSample} {b : HField → ℝ} {V : Curve → ℝ≥0 → ℝ} {Φ : (ℝ≥0 → ℝ) → Curve}

/-- A property which holds almost surely of `f` holds of every function with the same law as `f`; the
property need not be measurable. -/
theorem ae_of_map_eq {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f g : α → β} (hf : Measurable f)
    (hg : AEMeasurable g μ) (h : μ.map g = μ.map f) {P : β → Prop} (hP : ∀ᵐ x ∂μ, P (f x)) :
    ∀ᵐ x ∂μ, P (g x) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  letI := upgradeStandardBorel β
  have han : AnalyticSet (f '' Nᶜ) := hNm.compl.analyticSet_image hf
  have hnull : NullMeasurableSet (f '' Nᶜ) (μ.map f) :=
    IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ han
  have h0 : μ.map f (f '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable hnull.compl]
    refine measure_mono_null (fun x hx => ?_) hN0
    by_contra hxN
    exact hx ⟨x, hxN, rfl⟩
  have h1 : ∀ᵐ y ∂μ.map g, y ∈ f '' Nᶜ := by
    rw [h]
    exact ae_iff.2 h0
  filter_upwards [ae_of_ae_map hg h1] with x ⟨x', hx', e⟩
  rw [← e]
  by_contra hcon
  exact hx' (hN hcon)

theorem zip_bdry (hγ : γ ∈ Ioo 0 2) (hs : 0 < s) (hD : Dictionary γ Y b) (hC : CurveSide γ V Φ) :
    ∀ᵐ x ∂cutLaw γ 2 2, EdgeRule γ hWin {0}ᶜ (zH γ s Y b V x) ∧
      ∀ a c : ℝ, c ≤ 0 ∨ 0 ≤ a →
        qLen γ (zH γ s Y b V x) (Ioo a c) = ENNReal.ofReal (MoT.S10.cL γ) * arcLen γ (zW' γ s Y b V x) a c := by
  have := prob_cut hγ hD
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := (anc_5_text_spaces).2
  obtain ⟨F, G, hF, hG, hlaw, hFx, hGx⟩ := zip_transfer hγ hs hD hC
  let P : HField × (ℕ → ℝ) → Prop := fun p => EdgeRule γ hWin {0}ᶜ p.1 ∧
    ∀ z : FieldSample, QuantumZipper.CoordsFull.coordsFull z = p.2 → ∀ a c : ℝ, c ≤ 0 ∨ 0 ≤ a →
      qLen γ p.1 (Ioo a c) = ENNReal.ofReal (MoT.S10.cL γ) * arcLen γ z a c
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (cutLaw γ 2 2) (thickField γ 4) := by
    have := hD.prob
    have := prob_chord hγ
    rw [cutLaw_eq]
    exact Measure.quasiMeasurePreserving_fst
  have hPF : ∀ᵐ x ∂cutLaw γ 2 2, P (F x) := by
    filter_upwards [hfst.ae (wedge_len hγ hD), hFx] with x hx e
    rw [e]
    refine ⟨hx.1, fun z hz a c hac => ?_⟩
    rw [hx.2 a c hac, QuantumZipper.LocLen.arcLen_congr (QuantumZipper.T13Hard3.avgReg_eq_of_coordsFull hz.symm) a c]
  filter_upwards [ae_of_map_eq hF hG hlaw hPF, hGx] with x hx e
  rw [e] at hx
  exact ⟨hx.1, hx.2 _ rfl⟩

end MoT.N23.Zip
