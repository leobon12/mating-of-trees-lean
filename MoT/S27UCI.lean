import MoT.S27UCH
import MoT.S27UDB

/-!
# 27.U3a, part I: the matching of the gaps with the components of the beads, for almost every sample
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sk26 MoT.Sk27 MoT.S26DA
open MoT.Sec25Comp hiding IsBlock

variable {γ : ℝ}

theorem ae_match (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ}
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ r, IsHalf γ (h x) η 0 .right r → ∃ lb, Match γ (h x) η (slow κ (path ℓ x)) r lb := by
  have hC := hS.coupled
  have := hC.prob
  obtain ⟨σ', ρ, hσ', hρ, hB⟩ := S26TR7.exists_bm hγ
  filter_upwards [gap_of_cell hγ hS, S27CB.ae_list hγ P h ξ hC, S27CA.n27_C1 hγ P h ξ hC, S26DA.n26_D γ hγ P h ξ hC, hS.clock, (hB P h ξ hC).1]
    with x hG hL hT hD hcl hc
  intro η r hr
  obtain ⟨⟨b, hb⟩, -⟩ := hT r hr
  obtain ⟨D, F, o, e, β, L⟩ := hL r hr b hb
  set z := futPath γ (h x) η with hz
  have hzc : Continuous z := hc.comp NNReal.continuous_coe
  have hm : IsClock (ancFree z) (slow κ (path ℓ x)) := slow_isClock hκ hcl
  set m := slow κ (path ℓ x)
  have h0 : (0 : ℝ≥0) ∈ ancFree z := Pf.S02_C4.zero_mem_ancFree
  have key : ∀ i V, ∃ a c : ℝ≥0, ∀ l p, r i = some (l, p) → V ∈ (inChord p).faces →
      IsGap (ancFree z) a c ∧ (a : ℝ) = fillStart (β i) V ∧ (c : ℝ) = fillEnd (β i) V := by
    intro i V
    by_cases h1 : ∃ l p, r i = some (l, p) ∧ V ∈ (inChord p).faces
    · obtain ⟨l, p, h1, h2⟩ := h1
      obtain ⟨a, c, h3, h4, h5⟩ := L.gap i l p h1 V h2
      exact ⟨a, c, fun _ _ _ _ => ⟨h3, h4, h5⟩⟩
    · exact ⟨0, 0, fun l p h2 h3 => absurd ⟨l, p, h2, h3⟩ h1⟩
  choose a c H using key
  have hgap : ∀ i l p V, r i = some (l, p) → V ∈ (inChord p).faces → m (c i V) ∈ gapLabels m ∧ a i V = invL m (m (c i V)) ∧ c i V = invR m (m (c i V)) :=
    fun i l p V h1 h2 => (Pf.S02_Gap.isGap_iff hm h0 _ _).1 (H i V l p h1 h2).1
  refine ⟨fun i V => m (c i V), fun i l p V h1 h2 => (hgap i l p V h1 h2).1, fun v hv => ?_, fun i l p V i' l' p' V' h1 h2 h1' h2' he => ?_,
    fun i l p V h1 h2 s φ u hw hX hgo => ?_⟩
  · have e1 := Pf.S27_G1.clock_invR hm v
    obtain ⟨i, l, p, h1, V, h2, h3, h4⟩ := L.comp (invL m v) (invR m v) ((Pf.S02_Gap.isGap_iff hm h0 _ _).2 ⟨by rw [e1]; exact hv, by rw [e1], by rw [e1]⟩)
    refine ⟨i, l, p, V, h1, h2, ?_⟩
    have h5 : c i V = invR m v := NNReal.coe_injective ((H i V l p h1 h2).2.2.trans h4.symm)
    show m (c i V) = v
    rw [h5, e1]
  · obtain ⟨-, g1, g2⟩ := hgap i l p V h1 h2
    obtain ⟨-, g1', g2'⟩ := hgap i' l' p' V' h1' h2'
    have he' : m (c i V) = m (c i' V') := he
    refine L.uniq i l p V i' l' p' V' h1 h2 h1' h2' ?_ ?_
    · rw [← (H i V l p h1 h2).2.1, ← (H i' V' l' p' h1' h2').2.1, g1, g1', he']
    · rw [← (H i V l p h1 h2).2.2, ← (H i' V' l' p' h1' h2').2.2, g2, g2', he']
  · obtain ⟨g0, g1, g2⟩ := hgap i l p V h1 h2
    obtain ⟨k0, k1, k2⟩ := H i V l p h1 h2
    obtain ⟨q, hq, -, -⟩ := hD _ _ k0
    have e : gapDisk γ (h x) η m (m (c i V)) = q := by
      have h3 : IsTimedDisk γ (h x) η (invL m (m (c i V))) (invR m (m (c i V))) q := by rw [← g1, ← g2]; exact hq
      exact S26DU.n26_D2 _ _ _ _ _ _ _ (Classical.epsilon_spec (p := IsTimedDisk γ (h x) η (invL m (m (c i V))) (invR m (m (c i V)))) ⟨q, h3⟩) h3
    obtain ⟨j1, j2, j3, j4⟩ := hG _ p _ _ _ _ (L.bead i l p h1).1 V h2 _ _ k0 k1 k2 s φ u hw hX hgo q hq
    show IsFilled γ _ _ (gapDisk γ (h x) η m (m (c i V))) ∧ (gapDisk γ (h x) η m (m (c i V))).disk γ = _ ∧ _
    rw [e]
    refine ⟨j1, j2, fun j => ?_⟩
    show 0 < Lev.jump (Sec27G1.recPath (sidePath z) m j) (m (c i V)) ↔ j = s
    rw [S27CB.jump_eq hzc hm, ← g1, ← g2, sub_pos]
    constructor
    · intro hlt
      rcases S27UD.opp_or j s with h3 | h3
      · exact h3
      · rw [h3, j4] at hlt; exact absurd hlt (lt_irrefl _)
    · rintro rfl
      exact j3.2

end MoT.S27UC
