import MoT.ItemsA

/-! Proof of the statements of `Challenge.lean` from the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open MoT

theorem MoTAudit.item_1_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin n → Curve),
      HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (∑ i, w i)) →
      HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)) →
      HasLawOn P (fun ω i => sector γ i (attach (X ω, c ω))) (Measure.pi fun i => wedge γ (w i))) ∧
    ∀ᵐ r ∂rawDecorated γ (∑ i, w i) (fanLaw γ w), (∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
        ∀ i l h c, r i = some (l, h, c) → ∀ U, IsComp (half \ ⋃ j, (c j).trace) U →
          ∃! q : Fin (n + 1) × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U :=
  MoT.Items.item_1_3 γ hγ n w hw

theorem MoTAudit.item_1_3_exponent (γ W₀ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W₀) (n : ℕ) :
    ∑ i, walkWeights W₀ n i = n * W₀ + 2 * (n + 1) ∧
    (n * W₀ + 2 * (n + 1) - 2) / γ ^ 2 = n * ((W₀ + 2) / γ ^ 2) ∧
    HasLawOn (rawDecorated γ (n * W₀ + 2 * (n + 1)) (fanLaw γ (walkWeights W₀ n))) (fun r i => sector γ i r)
      (Measure.pi fun i => wedge γ (walkWeights W₀ n i)) ∧
    kpz (8 / 3) n = n * (2 * n + 1) / 3 :=
  MoT.Items.item_1_3_exponent γ W₀ hγ hW n
