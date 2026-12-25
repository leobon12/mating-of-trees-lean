import MoT.ItemsA

/-! Proof of the statement of `Challenge.lean` from the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open MoT

theorem MoTAudit.item_1_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ} (hT : 0 < T) (hX : Top.IsBrownianExcursion T X P) (hY : Top.IsBrownianExcursion T Y P) (hXY : Top.IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      Top.IsTopSphere (Top.Mating T (X · ω) (Y · ω) C) ∧
      ∃ φ : Icc 0 T → Top.Mating T (X · ω) (Y · ω) C, Continuous φ ∧ Function.Surjective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, X t ω) ∈ Top.Rect T C) (h₂ : (t.1, C - Y t ω) ∈ Top.Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ :=
  MoT.Items.item_1_7 hT hX hY hXY
