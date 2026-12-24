import MoT.S33J1K

/-!
# Piece 35.J3, part E: almost every sample is `Fine`

Walls from 28.C1; one side for every component from 29.N3a and 29.N3b; roots, perimeters and times from 33.J1. The last clause, that the boundary
length of the disks can be read in every chart, is the input `hn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S35J3

open Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem curve_law (hγ : Range γ) (H : Setting γ P h c) : HasLawOn P c (adjLaw (ctr γ) 0 0) := by
  have h1 := H.law
  have : IsProbabilityMeasure (thickField γ (topW γ)) := inferInstance
  have : IsProbabilityMeasure (adjLaw (ctr γ) 0 0) :=
    Lib.StageLaw.isProbabilityMeasure_chordal (by linarith [(ctr_range hγ).1]) (Lib.N37_3.adjacent_ready (by norm_num) (by norm_num)).1
  refine ⟨measurable_snd.comp_aemeasurable h1.1, ?_⟩
  have h2 := AEMeasurable.map_map_of_aemeasurable (measurable_snd.aemeasurable (μ := P.map _)) h1.1
  rw [h1.2, Measure.map_snd_prod, measure_univ, one_smul] at h2
  exact h2.symm

theorem ae_walled (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, (∃ a, Drives a (c ω)) ∧ Walled (c ω) := by
  have hK := ctr_range hγ
  have hg : γ ∈ Ioo (0 : ℝ) 2 := ⟨(sq_range hγ).1, hγ.2⟩
  have hc : crit (dual (γ ^ 2)) ≤ 0 := by have := hK.2; unfold ctr at this; unfold crit; linarith
  filter_upwards [HasLawOn.ae (curve_law hγ H) (ae_drives hK.1), HasLawOn.ae (curve_law hγ H) (S28C1.ae_wall_proved hg hc hc)] with ω h1 h2
  refine ⟨h1, ?_, ?_, fun e => (h2 e).exists⟩
  · obtain ⟨a, ha⟩ := h1; exact start_eq ha
  · obtain ⟨a, ha⟩ := h1
    rw [← ha.path]; exact Lib.StrongMarkov.path_finish' ha.gen ha.life

theorem ae_fine (hγ : Range γ) (H : Setting γ P h c)
    (hn : ∀ᵐ ω ∂P, ∀ e U b, IsBubble (capOf (c ω)) e U b → S34J1.Nice γ (bubbleField γ (h ω) b)) : ∀ᵐ ω ∂P, Fine γ (h ω, c ω) := by
  filter_upwards [ae_walled hγ H, MoT.S33J1.chord_match hγ H, MoT.S29N3A.ae_sweeps hγ H, MoT.S29N3B.exterior_beads hγ H, hn] with ω h1 h2 h3 h4 h5
  refine ⟨h1.1, h1.2, fun e U b b' hb hb' => ?_, fun e => (h2 e).2.1, fun U hU => ?_, h5⟩
  · obtain ⟨k1, k2, -⟩ := (h2 e).1 U b b' hb hb'
    exact ⟨k1, k2⟩
  · by_cases ho : ∃ s, For.Outer (c ω) s (pt '' U)
    · obtain ⟨s, hs⟩ := ho
      obtain ⟨b, hb, -⟩ := h4.2 U hU s hs
      exact ⟨s, b, hb⟩
    · obtain ⟨e, b, hb, -⟩ := h3.2 U hU (not_exists.1 ho)
      exact ⟨e, b, hb⟩

end MoT.S35J3
