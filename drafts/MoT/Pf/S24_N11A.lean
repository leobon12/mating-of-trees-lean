import MoT.Anc_3_1
import MoT.Anc_3_3
import MoT.Pf.S24_N11

/-! # 24.N11 with the area rule (3.1) and the recovery of the field (3.3) put in -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint MoT.Anc

namespace MoT.Pf.S24_N11A

open MoT.Pf.S24_N11 (MixGFF)

theorem field_of_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} (hU : U = hWin ∨ U = dWin ∨ U = stripWin) :
    ∃ Rec : Measure ℂ → Fld U, Measurable Rec ∧ ∀ ν : Measure (Fld U), LocGFF U ν ∨ (SFinite ν ∧ MixGFF U ν) →
      ∀ᵐ h ∂ν, ∀ g : ℂ → ℂ, ConfOnto g U U →
        qArea γ (chg γ U g h) (points U)ᶜ = 0 ∧
        (∀ B ⊆ points U, MeasurableSet B → qArea γ (chg γ U g h) B = qArea γ h (g '' B)) ∧
        Rec (qArea γ (chg γ U g h)) = chg γ U g h :=
  MoT.Pf.S24_N11.field_of_area (MoT.Anc.anc_3_1 hγ).1 (MoT.Anc.anc_3_1 hγ).2.2.1 hU ((MoT.Anc.anc_3_3 hγ).1 U hU)

theorem field_of_area_pair {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} (hU : U = hWin ∨ U = dWin ∨ U = stripWin)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {h₁ h₂ : Ω → Fld U} (m₁ : AEMeasurable h₁ P)
    (m₂ : AEMeasurable h₂ P) (c₁ : LocGFF U (P.map h₁) ∨ MixGFF U (P.map h₁))
    (c₂ : LocGFF U (P.map h₂) ∨ MixGFF U (P.map h₂)) :
    ∀ᵐ ω ∂P, ∀ g : ℂ → ℂ, ConfOnto g U U → (∀ B ⊆ points U, MeasurableSet B → qArea γ (h₂ ω) B = qArea γ (h₁ ω) (g '' B)) →
      h₂ ω = chg γ U g (h₁ ω) := by
  obtain ⟨Rec, -, h⟩ := field_of_area hγ hU
  exact MoT.Pf.S24_N11.pair_of_area m₁ m₂ (h _ (c₁.imp_right fun c => ⟨inferInstance, c⟩))
    (h _ (c₂.imp_right fun c => ⟨inferInstance, c⟩))

end MoT.Pf.S24_N11A
