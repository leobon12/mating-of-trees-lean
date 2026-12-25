import MoT.Num.N23_RootDef
import MoT.Num.N23_5Def
import MoT.Pf.S18_N4wb
import MoT.S03A2F
import MoT.Anc3Test
import IGBlueprint.Lib.N10_3FinVal
import IGBlueprint.Lib.N6_3FinishMiss

/-! # The length of the two shores under a continuous addition to the field

For a fixed field and a fixed curve the statement is deterministic: in a chart of a shore the length is the vague limit
of mollified densities on the real line, and the mollified averages of a continuous function converge locally uniformly
up to the edge. So the limit of the densities for `k + u` exists exactly when the limit for `k` exists, and it is
`e^{γu/2}` times it. The only fact used about the chord is that it is almost surely simple and runs from `0` to `∞`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.Anc MoT.Sfc

/-- A vague limit of the densities stays one after a continuous addition. -/
private theorem weylVague {γ : ℝ} {J : Set ℝ} (hJ : IsOpen J) (k : HField) {r : ℂ → ℝ}
    (hr : ContinuousOn r (points hWin ∪ onLine J)) {μ : Measure ℝ}
    (H : QuantumZipper.IsVagueLimitOnR J (lenSeq γ k) μ) :
    QuantumZipper.IsVagueLimitOnR J (lenSeq γ (k + regular hWin r))
      (μ.withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * r x))) := by
  have H' : MoT.S03A2.Vg J (edgeSeq γ k) μ := by
    rw [edgeSeq_half]
    exact H
  have h1 := MoT.S03A2.Rep.weyl (MoT.S03A2.edgeS_fits γ (flatEdge_half hJ)) hr (MoT.S03A2.edge_rep γ k J)
    (MoT.S03A2.edge_rep γ _ J) H'
  rw [edgeSeq_half] at h1
  exact h1

/-- The length on an open arc of the real line follows the rule, whether or not the limit exists. -/
private theorem weylLen {γ : ℝ} {J : Set ℝ} (hJ : IsOpen J) (k : HField) {r : ℂ → ℝ}
    (hr : ContinuousOn r (points hWin ∪ onLine J)) :
    qLenOn γ J (k + regular hWin r)
      = (qLenOn γ J k).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * r x)) := by
  by_cases hex : ∃ μ, QuantumZipper.IsVagueLimitOnR J (lenSeq γ k) μ
  · have hν : QuantumZipper.IsVagueLimitOnR J (lenSeq γ k) (qLenOn γ J k) := by
      rw [qLenOn, dite_eq_left hex]
      exact hex.choose_spec
    have h1 := weylVague hJ k hr hν
    have hex' : ∃ μ, QuantumZipper.IsVagueLimitOnR J (lenSeq γ (k + regular hWin r)) μ := ⟨_, h1⟩
    have h2 : QuantumZipper.IsVagueLimitOnR J (lenSeq γ (k + regular hWin r))
        (qLenOn γ J (k + regular hWin r)) := by
      rw [qLenOn, dite_eq_left hex']
      exact hex'.choose_spec
    exact MoT.S03A2.Vg.unique (m := lenSeq γ (k + regular hWin r)) hJ h2 h1
  · have hno : ¬∃ μ, QuantumZipper.IsVagueLimitOnR J (lenSeq γ (k + regular hWin r)) μ := by
      rintro ⟨ν, hν⟩
      have hr' : ContinuousOn (fun z => -r z) (points hWin ∪ onLine J) := hr.neg
      have hback : k + regular hWin r + regular hWin (fun z => -r z) = k := by
        have hli : LocallyIntegrableOn r (points hWin) :=
          (hr.mono subset_union_left).locallyIntegrableOn hWin.isOpen.measurableSet
        have hli' : LocallyIntegrableOn (fun z => -r z) (points hWin) :=
          (hr'.mono subset_union_left).locallyIntegrableOn hWin.isOpen.measurableSet
        refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
        show k φ + regular hWin r φ + regular hWin (fun z => -r z) φ = k φ
        rw [IGBlueprint.Lib.N25_2.regular_apply hli, IGBlueprint.Lib.N25_2.regular_apply hli']
        simp only [neg_mul, integral_neg]
        ring
      have h1 := weylVague hJ _ hr' hν
      rw [hback] at h1
      exact hex ⟨_, h1⟩
    rw [qLenOn, dite_eq_right hno, qLenOn, dite_eq_right hex, withDensity_zero_left]

/-- Pushing forward a measure with a density which is a function of the image point. -/
private theorem weylMap {μ : Measure ℝ} {u : ℝ → ℝ} (hu : AEMeasurable u μ) {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ)
    {w : ℝ → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, Φ (u x) = w x) : (μ.map u).withDensity Φ = (μ.withDensity w).map u := by
  refine Measure.ext fun s hs => ?_
  have hu' : AEMeasurable u (μ.withDensity w) := hu.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [withDensity_apply _ hs, Measure.map_apply_of_aemeasurable hu' hs, Measure.restrict_map_of_aemeasurable hu hs,
    lintegral_map' hΦ.aemeasurable hu.restrict, withDensity_apply₀ _ (hu.nullMeasurableSet_preimage hs)]
  exact lintegral_congr_ae (ae_restrict_of_ae hw)

/-- The statement for one field and one curve from `0` to `∞` which reaches `∞` only at its end. -/
private theorem weylCurve (γ : ℝ) (h : PlaneField) (A : Curve) (hfin : A.finish = pole) (htp : A.times pole = {1})
    (ν : Measure ℝ) (hν : IsCommonLength γ h A ν) (φ : ℂ → ℝ) (hφ : Continuous φ) :
    IsCommonLength γ (h + regular ⊤ φ) A
      (ν.withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point A t)))) := by
  intro i
  refine ⟨withDensity_absolutelyContinuous _ _ (hν i).1, fun F J u hc => ?_⟩
  set Φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point A t))) with hΦ
  have hrun : Continuous A.run := IGBlueprint.Lib.N17_2Window.continuous_run A
  have hval : Measurable fun t => point A t := by
    set S := A.run ⁻¹' {pole} with hS
    have hSc : IsClosed S := isClosed_singleton.preimage hrun
    have : (fun t => point A t) = S.piecewise (fun _ => 0) (fun t => value (A.run t)) := by
      funext t
      by_cases ht : t ∈ S
      · rw [Set.piecewise_eq_of_mem _ _ _ ht, point, show A.run t = pole from ht]
        rfl
      · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
        rfl
    rw [this]
    refine continuousOn_const.measurable_piecewise (fun t ht => ?_) hSc.measurableSet
    exact ((MoT.Pf.S18_N4wa.continuousAt_value ht).comp hrun.continuousAt).continuousWithinAt
  have hΦm : Measurable Φ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hφ.measurable.comp hval).const_mul _))
  have hconf := (MoT.Pf.S18_N4.conf_chart hfin hc).1
  have hcont : ContinuousOn (fun z => φ (localCoord F z)) (points hWin ∪ onLine J) :=
    hφ.comp_continuousOn (MoT.Pf.S18_N4wa.chart_cont hfin htp hc)
  have hfield : chg γ hWin (localCoord F) (h + regular ⊤ φ)
      = chg γ hWin (localCoord F) h + regular hWin (fun z => φ (localCoord F z)) :=
    MoT.Pf.S18_N4wb.chg_add hconf h hφ.locallyIntegrable (hcont.mono subset_union_left)
  have hJm : MeasurableSet J := hc.isOpen.measurableSet
  have hum : AEMeasurable u ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J) := hc.cont.aemeasurable hJm
  have hR : MeasurableSet (u '' J) := hc.isOpen_image.measurableSet
  rw [restrict_withDensity hR, (hν i).2 F J u hc, hfield, weylLen hc.isOpen _ hcont, restrict_withDensity hJm]
  refine weylMap hum hΦm ?_
  filter_upwards [ae_restrict_mem hJm] with x hx
  show ENNReal.ofReal (Real.exp (γ / 2 * φ (value (A.run (u x))))) = _
  rw [← hc.value x hx]
  rfl

/-- **The common length of the two shores follows the Weyl rule**, for all continuous additions at once. -/
theorem n23_5_length_weyl (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve)
    (_hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (_hi : IndepFun g A P) :
    ∀ᵐ x ∂P, ∀ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν → ∀ φ : ℂ → ℝ, Continuous φ →
      Sfc.IsCommonLength γ (g x + regular ⊤ φ) (A x)
        (ν.withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point (A x) t)))) := by
  have hk : ordinary (γ ^ 2) := ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩
  have hlegal : (Word.adjacent 0 0).legal := IGBlueprint.Lib.N6_3FinishMiss.legal_adjacent (by norm_num) (by norm_num)
  have hchord : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, halfChord c ∧ c.Simple := IGBlueprint.Lib.N10_3Fin.ae_chord hk hlegal
  rw [← hA.2] at hchord
  filter_upwards [ae_of_ae_map hA.1 hchord] with x hx ν hν φ hφ
  have hfin : (A x).finish = pole := hx.1.2.1
  have htp : (A x).times pole = {1} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨zero_le_one, le_rfl⟩, ?_⟩, fun t ht => ?_⟩
    · rw [← hfin]
      rfl
    · refine hx.2 ht.1 ⟨zero_le_one, le_rfl⟩ (ht.2.trans ?_)
      rw [← hfin]
      rfl
  exact weylCurve γ (g x) (A x) hfin htp ν hν φ hφ

end MoT.N23.Piece
