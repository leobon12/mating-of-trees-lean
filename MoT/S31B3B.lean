import MoT.S03A10BC

/-!
# Piece 31.B3, part B: a field is determined by its restrictions to the sets of an open cover
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

open MoT.Anc MoT.S03F1 MoT.S03S2 MoT.S03A10B LQGMetric

/-- **A field is determined locally.** -/
theorem field_local {U : Window} {h h' : Fld U}
    (H : ∀ z ∈ points U, ∃ W : Window, W ≤ U ∧ z ∈ points W ∧ restrictField W h = restrictField W h') : h = h' := by
  refine fext fun φ => ?_
  choose! W hWU hzW hW using H
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (c := fun z : points U => points (W z)) hK (fun z => (W z).isOpen)
    fun z hz => mem_iUnion.2 ⟨⟨z, φ.tsupport_subset hz⟩, hzW z (φ.tsupport_subset hz)⟩
  have hφa : (asTest ⊤ φ : ℂ → ℝ) = φ := funext (asTest_apply le_top φ)
  obtain ⟨I, τ, hI, hφ⟩ := split_test (asTest ⊤ φ) hδ
  have key : ∀ p ∈ I, ballW p δ ≤ U ∧ restrictField (ballW p δ) h = restrictField (ballW p δ) h' := fun p hp => by
    obtain ⟨z, hz⟩ := hL p (by have := hI p hp; rwa [hφa] at this)
    have h1 : ballW p δ ≤ W z := hz
    exact ⟨h1.trans (hWU z z.2), by rw [← rest_rest h1 (hWU z z.2), hW z z.2, rest_rest h1 (hWU z z.2)]⟩
  have hs : φ = ∑ p ∈ I, asTest U (τ p) := by
    ext z
    have h1 := hφ z
    rw [asTest_apply le_top] at h1
    have h2 : ∀ J : Finset ℂ, (∑ p ∈ J, asTest U (τ p)) z = ∑ p ∈ J, asTest U (τ p) z := fun J => by
      induction J using Finset.induction_on with
      | empty => rfl
      | insert p J hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, ← ih]; rfl
    rw [h1, h2]
    exact Finset.sum_congr rfl fun p hp => (asTest_apply (key p hp).1 _ z).symm
  rw [hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← restrict_eval (key p hp).1, ← restrict_eval (key p hp).1, (key p hp).2]

end MoT.S31B3
