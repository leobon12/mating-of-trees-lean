import MoT.S27CA
import MoT.S27CB
import MoT.S27GA
import MoT.S27GB
import MoT.S27GC

/-!
# Piece 27.G4b, part B: one sample of the half, with its two forests

The steps of the join of 27.3 which come before 27.G4b, repeated here since the join files are not to be imported (`Sk27JoinA`, `Sk27Join`):
a sample on a standard Borel space, a list of its half, and `sample_welded`: the two forests of the half are welded into the chain with chords, and no
other pair is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27GD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27 MoT.Sk28
open MoT.Sec27G1 (Linked recPath IsCut)
open MoT.Pf.S27_G1 (invL_mem invR_mem clock_of_mem_Ioo)

variable {γ : ℝ}

/-! ## The two forests of the half -/

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **The half is cut along its chord** (`HalfCut`), almost surely, for every list of the half; from C1, C2, C4, 26.Tr5, 27.F4, 27.F6. -/
theorem half_cut (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ)
    (hl : HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) (twoForests γ)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let F := halfForest γ (h x) η (slow κ (path ℓ x))
      (∀ s, (F s).Good) ∧ ∀ r, IsHalf γ (h x) η 0 .right r →
        ∃ b α idx emb, HalfCut γ (halfChain r) F (futPath γ (h x) η) (slow κ (path ℓ x)) b α idx emb := by
  have hC := hS.coupled
  have := hC.prob
  obtain ⟨σ', hσ', hρ, H⟩ := exists_bm hγ
  obtain ⟨hc, hb⟩ := H P h ξ hC
  filter_upwards [MoT.S27CA.n27_C1 hγ P h ξ hC, MoT.S27CB.n27_C2 hγ P h ξ hC, hc, S26TR5.n26_Tr5 hσ' hρ hb, hS.clock,
    Zip.HasLawOn.ae hl (ae_both fun s => (ae_good (s := s) hγ).and (S27F6.ae_reg hγ))] with x h1 h2 h3 h4 h5 h6
  intro η F
  have hz : Continuous (futPath γ (h x) η) := h3.comp NNReal.continuous_coe
  have hcl := slow_isClock hκ h5
  have hG : ∀ s, (F s).Good ∧ S27F6.Reg (F s) := fun s => by
    cases s
    · exact h6.1
    · exact h6.2
  refine ⟨fun s => (hG s).1, fun r hr => ?_⟩
  obtain ⟨⟨b, hb⟩, hT⟩ := h1 r hr
  obtain ⟨α, idx, emb, hD⟩ := h2 r hr b hb _ hcl
  obtain ⟨k1, k2⟩ := scalar_cut hz h4 hcl fun j => (hG j).1.1
  exact ⟨b, α, idx, emb, k1, k2, fun _ => rfl, fun s => (hG s).2, hT b hb _ hcl, hD⟩

/-- **27.3, clause 1, for a sample**: the two forests of the half are welded into its chain with chords, and no other pair is. -/
theorem sample_welded (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ)
    (hl : HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) (twoForests γ)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let F := halfForest γ (h x) η (slow κ (path ℓ x))
      ∀ r, IsHalf γ (h x) η 0 .right r → IsWelded γ (halfChain r) F ∧ ∀ F', IsWelded γ (halfChain r) F' → F' = F := by
  filter_upwards [half_cut hγ hS hκ hl, Zip.HasLawOn.ae hl (MoT.S27GC.n27_G4 hγ)] with x h1 h2
  intro η F r hr
  obtain ⟨hg, h3⟩ := h1
  obtain ⟨b, α, idx, emb, H⟩ := h3 r hr
  obtain ⟨φ, hφ, hW⟩ := MoT.S27GA.n27_G2 H
  have W := hW (MoT.S27GB.n27_G3 H hφ)
  refine ⟨⟨hg, φ, W⟩, fun F' hF' => ?_⟩
  have h4 := h2 (halfChain r) φ
  rw [pairOf_half] at h4
  exact h4 W F' hF'

end Sample

end MoT.S27GD
