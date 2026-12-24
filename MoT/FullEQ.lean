import MoT.FullEP

/-!
# Every embedding, part Q: item 1.16 for every embedding of the wedge with independent curves

`beads_law`: independent curves, whose law does not see dilations, on any representation of the wedge give the chain of the decorated wedge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For MoT.Sk28 MoT.S28C4

variable {γ : ℝ} {n : ℕ}

/-- **The chain of a wedge with independent curves does not depend on the embedding.** -/
theorem beads_law {W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ] (hμ : S13R1.Inv μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → RawChain HField} {c : Ω → ℕ → Fin n → Curve}
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ W))
    (hc : HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => μ))) :
    HasLawOn P (fun ω => beads γ (attach (X ω, c ω))) ((rawDecorated γ W μ).map (beads γ)) := by
  have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hc.1
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have hr : ∀ᵐ r ∂rawWedge γ W, S13R1.IsGood γ r :=
    (S13V.rep_reg hγ hW (Sk15.represents_wedge hγ hW)).mono fun _ => S13R1.good_of_reg
  have e : (P.map X).map (plainBeads γ) = (rawWedge γ W).map (plainBeads γ) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_plainBeads γ).aemeasurable hXm]; exact hX.2
  have key : ∀ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ → (∀ᵐ r ∂ρ, S13R1.IsGood γ r) →
      (Anc.decorate ρ μ).map (beads γ) = ((Anc.decorate ρ μ).map (S13R1.NFd γ)).map (beads γ) := fun ρ _ hg => by
    rw [Measure.map_map (measurable_beads γ n) (S13R1.measurable_nfd γ)]
    exact Measure.map_congr ((S13R1.ae_forget (μ := μ) hg).mono fun r h => (S13R1.nfd_same h).symm)
  have hat : P.map (fun ω => attach (X ω, c ω)) = Anc.decorate (P.map X) μ := by
    have := AEMeasurable.map_map_of_aemeasurable (S15O1.measurable_attach (U := hWin) (n := n)).aemeasurable hc.1
    rw [hc.2] at this
    unfold Anc.decorate; rw [asProb_eq]; exact this.symm
  have hatm : AEMeasurable (fun ω => attach (X ω, c ω)) P := S15O1.measurable_attach.comp_aemeasurable hc.1
  refine ⟨(measurable_beads γ n).comp_aemeasurable hatm, ?_⟩
  have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_beads γ n).aemeasurable hatm
  refine h1.symm.trans ?_
  rw [hat, key _ inferInstance (S13R1.ae_good e hr), S13R1.deco_eq e hμ, ← key _ inferInstance hr]
  rfl

/-- **Item 1.16 for every embedding** of the wedge with independent curves, on any probability space, with one Borel map chosen before the space. -/
theorem item1_16_any (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    CounterWedgeAny γ ρ₁ ρ₂ := by
  have := prob_line hγ h₁ h₂
  have := prob_one (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)
  obtain ⟨B, hB, H⟩ := item1_16_chain γ ρ₁ ρ₂ hγ h₁ h₂
  have hk : 0 < dual (γ ^ 2) := by have := S28C1.four_lt hγ; linarith
  exact ⟨B, hB, fun P _ X c hX hc => H P _ (beads_law hγ (midW_sum hγ h₁ h₂) (S13R1.inv_chord hk) hX hc)⟩

end MoT.Full
