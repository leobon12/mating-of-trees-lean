import MoT.ItemsA

/-! Proof of the statement of `Challenge.lean` from the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open MoT

theorem MoTAudit.item_1_2 (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve),
      HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)) →
      HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))) →
      HasLawOn P (fun ω => (sector γ 0 (attach (X ω, c ω)), sector γ 1 (attach (X ω, c ω)))) ((wedge γ W₁).prod (wedge γ W₂)) ∧
      ∀ᵐ ω ∂P, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) (attach (X ω, c ω))) →
        ∀ i l h e, attach (X ω, c ω) i = some (l, h, e) → ∀ U, IsComp (half \ (e 0).trace) U →
          ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U) ∧
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∃ d : Side → CutData, ∀ s, (d s).Of γ half (walls (sideOf s)) r :=
  MoT.Items.item_1_2 γ W₁ W₂ hγ h₁ h₂
