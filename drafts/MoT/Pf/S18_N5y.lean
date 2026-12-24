import MoT.Pf.S18_N5Rd
import MoT.Pf.S18_N5i
import MoT.Pf.S18_N4
import MoT.Anc_3_1
import MoT.Anc_3_text
import MoT.Pf.S18_N5b

/-!
# 18.N18.5: the inputs of the node, and its three clauses from the contacts seen from one side

* `gateNullChart`: contacts of the two lines of a gate pair carry no length, in any side chart.
* `walk_lengths`: at the marks and at almost every tuple of times the walks have their common length, without atoms, and
  their multiple points carry no length (18.N18.4).

Both rest on the anchors of 3.A4 and on the statements that 18.N18.4 is reduced to.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Anc

namespace MoT.Pf.S18_N5

/-- The length on the edge `(-1, 1)` is measurable in the field (3.A4). -/
theorem qLenOn_meas {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    Measurable (qLenOn γ (Ioo (-1) 1) : HField → Measure ℝ) := by
  have h := (anc_3_1 hγ).2.2.2.1 hWin (Ioo (-1) 1) (flatEdge_hWin isOpen_Ioo)
  have e : (edgeLen γ (Ioo (-1) 1) : Fld hWin → Measure ℝ) = qLenOn γ (Ioo (-1) 1) := funext fun x => edgeLen_half γ _ x
  rwa [e] at h

/-- Contacts of the two lines of a gate pair carry no length, in any side chart. -/
theorem gateNullChart {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : GateNullChart γ :=
  gateNullChart_of_lineLengthNull hγ (fun W hW => ((anc_3_text_fields hγ).2.2.2.2.2.2.2 W hW).1)
    (fun _ _ _ ψ => (anc_3_text_closed γ).2.1 ψ) (fun U J => (anc_3_1 hγ).2.2.2.1 U J)
    (lineLengthNull ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩ (qLenOn_meas hγ))

/-- The walks at the marks and at almost every tuple of times have their common length (18.N18.4). -/
theorem walk_lengths {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      ∀ t ∈ markTimes c z ∪ range s, ∀ i, let A := walk (γ ^ 2) c t i
        IsCommonLength γ (h x) A (wallLen γ (h x) A) ∧ (∀ a, wallLen γ (h x) A {a} = 0) ∧
          wallLen γ (h x) A {a ∈ unitInterval | A.run a ∈ A.multiple} = 0 := by
  filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC z fun _ => 0] with x hx
  refine ae_times (fun t ht i => ?_) (hx.2.mono fun t ht i => ?_)
  · have H := hx.1 t (Or.inl ht) i
    exact ⟨H.2.1.1, H.2.1.2.1, H.2.2⟩
  · have H := ht i
    exact ⟨H.2.1.1, H.2.1.2.1, H.2.2⟩

/-- **18.N18.5** from its last two clauses: the first clause is 18.N18.4. -/
theorem n18_5_of_contacts {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (n : ℕ)
    (H : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range s
      (∀ u ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i.opp
        wallLen γ (h x) A {a ∈ Ioo 0 1 | A.run a ∈ B.trace} = 0) ∧
      (∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        wallLen γ (h x) A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0)) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range s
      (∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c t i
        wallLen γ (h x) A {a ∈ unitInterval | A.run a ∈ A.multiple} = 0) ∧
      (∀ u ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i.opp
        wallLen γ (h x) A {a ∈ Ioo 0 1 | A.run a ∈ B.trace} = 0) ∧
      (∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        wallLen γ (h x) A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0) := by
  filter_upwards [walk_lengths γ hγ P h ξ hC z n, H] with x h1 h2
  filter_upwards [h1, h2] with s a b
  exact ⟨fun t ht i => (a t ht i).2.2, b.1, b.2⟩

end MoT.Pf.S18_N5
