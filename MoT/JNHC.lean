import MoT.Pf.S20_N5
import MoT.Pf.S20_N6
import MoT.Pf.S20_N20_4c

/-!
# Joins of Section 20: the coded tree and Theorem 20.1

`JNH.n20_5` from the quantum clock, Lemma 18.1, Theorem 19.3, 20.N20.1 and 20.N20.4; `thm20_1` from `JNH.n20_5`, Lemma 18.1 and the quantum clock.
-/

set_option autoImplicit false

namespace MoT.JNH

open MoT.Sfc

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real in
/-- **20.N20.5.** -/
theorem n20_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField)
    (ξ : Ω → IGBlueprint.Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z),
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let S := markTimes η z
      ∀ i : IGBlueprint.Side,
        let Z := fun t => coord i (lengthPair γ (h x) η t)
        Continuous Z ∧
        (Filter.Tendsto (fun t => InfSet.sInf (Z '' Set.Icc 0 t)) Filter.atTop Filter.atBot ∧
          Filter.Tendsto (fun t => InfSet.sInf (Z '' Set.Icc t 0)) Filter.atBot Filter.atBot) ∧
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → let A := walk (γ ^ 2) η s i; let B := walk (γ ^ 2) η t i
          treeDist Z s t = (wallLen γ (h x) A (Set.Icc 0 (A.merger B).1)).toReal +
            (wallLen γ (h x) B (Set.Icc 0 (A.merger B).2)).toReal) ∧
        (∀ s ∈ S, ∀ t ∈ S, increment γ (h x) η i s t = Z t - Z s) ∧
        (∀ s t, (s, t) ∈ treeRel Z → η.η s = η.η t) ∧
        (∀ a b, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, treeDist Z s t < δ → ‖η.η s - η.η t‖ < ε) ∧
        ∀ t ∈ S, ∀ a ∈ Set.Ico (0 : ℝ) 1, let A := walk (γ ^ 2) η t i
          A.run a = IGBlueprint.pt (lengthWalk η.η Z t (wallLen γ (h x) A (Set.Icc 0 a)).toReal) := by
  intro Ω _ γ hγ P h ξ hC z hz
  obtain ⟨σ, r, hσ, -, H⟩ := MoT.SkB.thm19_3 γ hγ
  exact Pf.S20_N5.n20_5_of γ P h ξ z hz (Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC) (MoT.SkB.lemma18_1 γ hγ P h ξ hC z (fun _ => 0) 0).1
    ⟨σ, r, hσ, (H P h ξ hC).1⟩ (H P h ξ hC).2.1 (Pf.S20_N1.n20_1 γ hγ P h ξ hC z (fun _ => 0) 0) (MoT.Pf.S20_N20_4c.n20_4 γ hγ P h ξ hC z hz)

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **Theorem 20.1.** -/
theorem thm20_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := fun i t => coord i (lengthPair γ (h x) η t)
      (∀ i, TreeOf γ (h x) η i (Z i) (markTimes η z)) ∧
        ∀ t, MoT.Sfc.cut η t = ⋃ i, lengthWalk η.η (Z i) t '' Set.Ici 0 :=
  Pf.S20_N6.thm20_1_of (fun γ hγ P h ξ hC z hz => MoT.JNH.n20_5 γ hγ P h ξ hC z hz) @MoT.SkB.lemma18_1 @Pf.S17_N17_3.quantum_clock

end MoT.JNH
