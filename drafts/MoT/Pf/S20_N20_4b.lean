import MoT.Pf.S20_N20_4
import MoT.Pf.S18_N6b

/-!
# Node 20.N20.4: the minimum formula, with the order of the mergers proved

`MoT.Pf.S18_N6.merger_order_marks` gives the order of the mergers at marked points for the curve in area time; the walks do
not depend on the clock, so it holds for the curve in quantum time. The premises left are the landing time (20.N20.2) and
no jump there (20.N20.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S20_N20_4

open MoT MoT.Sfc IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The order of the mergers at the marks of the curve in quantum time.** -/
theorem mergeOrder_marks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) :
    ∀ᵐ x ∂P, MergeOrder γ (quantumCurve γ (h x) (ξ x)) (markTimes (quantumCurve γ (h x) (ξ x)) z) := by
  have hξ : ∀ {p : Contour → Prop}, (∀ᵐ c ∂curveLaw γ, p c) → ∀ᵐ x ∂P, p (ξ x) := fun H =>
    ae_of_ae_map hC.curve.1 (by rwa [hC.curve.2])
  have hat : ∀ᵐ x ∂P, ∀ n, (quantumCurve γ (h x) (ξ x)).atMark (z n) :=
    ae_all_iff.2 fun n => MoT.Pf.S17_N17_3.n17_3_once γ hγ P h ξ hC (z n)
  filter_upwards [hξ (MoT.Pf.S18_N6.merger_order_marks γ hγ z), hξ (curveLaw_good hγ), hat,
    MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hord hgood hatx hclk
  obtain ⟨-, -, -, -, -, θ, -, -, hθr⟩ := hclk
  set η : Contour := quantumCurve γ (h x) (ξ x) with hη
  have hthrough : ∀ k, (ξ x).through (z k) = θ.symm (η.through (z k)) := fun k => by
    have e : (ξ x).η ⁻¹' {z k} = {θ.symm (η.through (z k))} := by
      ext r
      have h1 : (ξ x).η r = η.η (θ r) := by rw [hθr]; rfl
      have h2 : θ r ∈ η.η ⁻¹' {z k} ↔ θ r = η.through (z k) := by rw [hatx k]; rfl
      rw [mem_preimage, mem_singleton_iff, h1]
      exact h2.trans ⟨fun hh => (by rw [← hh, θ.symm_apply_apply] : r = θ.symm (η.through (z k))),
        fun hh => by rw [show r = θ.symm (η.through (z k)) from hh, θ.apply_symm_apply]⟩
    change sInf ((ξ x).η ⁻¹' {z k}) = _
    rw [e, csInf_singleton]
  have hwalk : ∀ t i, walk (γ ^ 2) η t i = walk (γ ^ 2) (ξ x) (θ.symm t) i := fun t i => by
    have e : retime (ξ x) θ.symm = η := by
      rw [hθr]
      cases η
      simp [retime, Function.comp_def]
    rw [← e, walk_retime (γ ^ 2) hgood.1.2.2 θ.symm]
  rintro s ⟨n, rfl⟩ u ⟨l, rfl⟩ t ⟨m, rfl⟩ hsu hut i
  have h1 : (ξ x).through (z n) < (ξ x).through (z l) := by
    rw [hthrough, hthrough]; exact θ.symm.strictMono hsu
  have h2 : (ξ x).through (z l) < (ξ x).through (z m) := by
    rw [hthrough, hthrough]; exact θ.symm.strictMono hut
  have := hord n l m h1 h2 i
  rw [hthrough, hthrough, hthrough] at this
  simpa only [hwalk] using this

/-- **20.N20.4**, from the landing time (20.N20.2) and no jump there (20.N20.3). -/
theorem n20_4_of_two (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z) (h2 : HasLanding γ z) (h3 : NoJump γ P h ξ z) :
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ (n m : ℕ) (i : Side),
        let s := η.through (z n)
        let t := η.through (z m)
        let A := walk (γ ^ 2) η s i
        let B := walk (γ ^ 2) η t i
        s < t →
          IsLeast ((fun u => coord i (Z u)) '' Icc s t)
              (coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal) ∧
            coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal =
              coord i (Z t) - (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal :=
  n20_4_of γ hγ P h ξ hC z hz h2 h3 (mergeOrder_marks γ hγ P h ξ hC z)

end MoT.Pf.S20_N20_4
