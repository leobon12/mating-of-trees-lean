import MoT.Pf.S18_N4w

/-!
# 18.N18.4: each walk from a mark or a typical time has one length common to both banks

The proof uses, stated and **not proved** (all that `#print axioms` traces to): the anchor statements `anc_16_1`,
`anc_16_text_quotient`, `anc_3_1`, `anc_3_text_campbell`, `anc_3_text_fields`, `anc_3_text_radial`, `anc_3_text_shift`,
`anc_3_text_symm`, `anc_4_text_decay`, `anc_4_text_level`, and `quantum_clock`, `lemma_4_1_zero`, `exists_latC`,
`ae_cone_area`.

`n18_4` is the statement for the marks, the fixed times and almost every time. `n18_4_prod` is the product form: almost
every (sample, time) for the product of the law and Lebesgue measure. `n18_4_edge` is the edge rule of the field in every
shore chart of every such walk. The walks from the first visits of deterministic points are `S18_N4w.walks_at_marks`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N32_2Fin MoT.Sfc MoT.Anc
  MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b MoT.Pf.S23_P1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### 18.N18.4 -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- **18.N18.4, product form**: for almost every (sample, time), both walks of this time have one common length with the
properties of the lemma, and the edge rule holds in every shore chart. -/
theorem n18_4_prod (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ p ∂P.prod (volume : Measure ℝ), ∀ i, WalkLength γ (h p.1) (η p.1) p.2 i ∧ WalkEdge γ (h p.1) (η p.1) p.2 i := by
  intro η
  haveI := hC.prob
  exact (Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae
    (atTime_all γ hγ P h ξ hC).2

theorem atTime_marks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, (∀ t ∈ markTimes (η x) z ∪ range T, AtTime γ (h x) (η x) t) ∧ ∀ᵐ t : ℝ, AtTime γ (h x) (η x) t := by
  intro η
  have h1 := MoT.Pf.S18_N4w.walks_at_marks γ hγ P h ξ hC z
  have h2 : ∀ᵐ x ∂P, ∀ n, AtTime γ (h x) (η x) (T n) :=
    ae_all_iff.2 fun n => (atTime_all γ hγ P h ξ hC).1 (T n)
  have h3 : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, AtTime γ (h x) (η x) t := Measure.ae_ae_of_ae_prod (n18_4_prod γ hγ P h ξ hC)
  filter_upwards [h1, h2, h3] with x c1 c2 c3
  refine ⟨fun t ht => ?_, c3⟩
  rcases ht with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact c1 n
  · exact c2 n

/-- **18.N18.4**: each walk from a mark, a fixed time or a typical time has one length common to both banks, without atoms,
of full support and of infinite total; the walks end at `∞` only, and their multiple points carry no length. -/
theorem n18_4 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, (∀ t ∈ markTimes (η x) z ∪ range T, ∀ i, WalkLength γ (h x) (η x) t i) ∧
      ∀ᵐ t : ℝ, ∀ i, WalkLength γ (h x) (η x) t i := by
  intro η
  filter_upwards [atTime_marks γ hγ P h ξ hC z T] with x c
  exact ⟨fun t ht i => (c.1 t ht i).1, c.2.mono fun t ht i => (ht i).1⟩

/-- **18.N18.4, edge rule**: in every shore chart of every such walk the field satisfies the edge rule. -/
theorem n18_4_edge (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, (∀ t ∈ markTimes (η x) z ∪ range T, ∀ i, WalkEdge γ (h x) (η x) t i) ∧
      ∀ᵐ t : ℝ, ∀ i, WalkEdge γ (h x) (η x) t i := by
  intro η
  filter_upwards [atTime_marks γ hγ P h ξ hC z T] with x c
  exact ⟨fun t ht i => (c.1 t ht i).2, c.2.mono fun t ht i => (ht i).2⟩

end MoT.Pf.S18_N4
