/-
18.N18.7m: the walk together with its quantum length is a measurable function of the sample, and of the sample and the time.

The common length of the two sides of the walk is a named premise (`WalkCommonLength`): at each fixed time almost surely,
and for almost every sample and time for the product with Lebesgue measure.
-/
import MoT.SfcCone
import MoT.Pf.S18_N7mb
import MoT.Pf.S18_N7md

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N7m

/-- The walk at time `t` on the side `i` reaches `∞` and has a common quantum length. -/
def HasWalkLength (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) (i : Side) : Prop :=
  (walk (γ ^ 2) c t i).finish = pole ∧ ∃ ν, IsCommonLength γ h (walk (γ ^ 2) c t i) ν

/-- **The premise.** -/
def WalkCommonLength {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) :
    Prop :=
  (∀ t i, ∀ᵐ x ∂P, HasWalkLength γ (h x) (quantumCurve γ (h x) (ξ x)) t i) ∧
    ∀ i, ∀ᵐ p ∂P.prod (volume : Measure ℝ), HasWalkLength γ (h p.1) (quantumCurve γ (h p.1) (ξ p.1)) p.2 i

theorem n18_7m_of {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (hL : WalkCommonLength γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ t i, AEMeasurable (fun x => (walk (γ ^ 2) (η x) t i, wallLen γ (h x) (walk (γ ^ 2) (η x) t i))) P) ∧
      ∀ i, AEMeasurable (fun p : Ω × ℝ =>
        (walk (γ ^ 2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i))) (P.prod volume) := by
  intro η
  have := hC.prob
  have hh : AEMeasurable h P := hC.field.1
  set h₁ := hh.mk h with hh₁
  have hh₁m : Measurable h₁ := hh.measurable_mk
  have hhe : ∀ᵐ x ∂P, h x = h₁ x := hh.ae_eq_mk
  refine ⟨fun t i => ?_, fun i => ?_⟩
  · obtain ⟨W, hW, hWe⟩ := exists_walkMap γ hγ P h ξ hC i
    have hWt : Measurable fun x => W (x, t) := hW.comp measurable_prodMk_right
    have key : AEMeasurable (fun x => wallLen γ (h₁ x) (W (x, t))) P := by
      refine aemeasurable_wallLen P hγ hh₁m hWt ?_
      filter_upwards [hL.1 t i, hWe, hhe] with x hx e1 e2
      unfold HasWalkLength at hx
      rw [e1 t, e2] at hx
      rw [e2] at e1
      exact hx
    refine (hWt.aemeasurable.prodMk key).congr ?_
    filter_upwards [hWe, hhe] with x e1 e2
    rw [show walk (γ ^ 2) (η x) t i = W (x, t) from e1 t, e2]
  · obtain ⟨W, hW, hWe⟩ := exists_walkMap γ hγ P h ξ hC i
    have hWe' : ∀ᵐ p ∂P.prod (volume : Measure ℝ), walk (γ ^ 2) (η p.1) p.2 i = W p := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure ℝ))).ae hWe] with p hp
      exact hp p.2
    have hhe' : ∀ᵐ p ∂P.prod (volume : Measure ℝ), h p.1 = h₁ p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure ℝ))).ae hhe
    have key : AEMeasurable (fun p => wallLen γ (h₁ p.1) (W p)) (P.prod volume) := by
      refine aemeasurable_wallLen _ hγ (hh₁m.comp measurable_fst) hW ?_
      filter_upwards [hL.2 i, hWe', hhe'] with p hp e1 e2
      unfold HasWalkLength at hp
      change (walk (γ ^ 2) (η p.1) p.2 i).finish = pole ∧
        ∃ ν, IsCommonLength γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i) ν at hp
      rw [e1, e2] at hp
      exact hp
    refine (hW.aemeasurable.prodMk key).congr ?_
    filter_upwards [hWe', hhe'] with p e1 e2
    rw [e1, e2]

end MoT.Pf.S18_N7m
