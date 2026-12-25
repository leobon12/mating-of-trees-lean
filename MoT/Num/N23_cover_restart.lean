import MoT.Num.N23_cover_drivers
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N34_4RoomLines

/-! # 23.6 (the rays), the covering: restarting the ray at the rational times

What holds for almost every radial path from a gap which is not degenerate holds for the ray of the plane continued from each
rational time at which its gap is not degenerate. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

theorem cover_restart (k : ℝ) (hk : flowing k) (G : Set Radial) (hGm : MeasurableSet G)
    (hG : ∀ w v : ℝ, w - v ∈ Ioo 0 (2 * Real.pi) → ∀ᵐ r ∂radial k 0 (CircleWord.reciprocal w v (2 - k)), r ∈ G) :
    ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, ∀ q : ℚ, e.X q ∈ Ioo 0 (2 * Real.pi) → e.inward q ∈ G := by
  obtain ⟨hflow, -, -⟩ := IGBlueprint.Lib.N34_4.band_parameters k hk.1 hk.2
  have hgood : (Seed.flow k 0 0).good := IGBlueprint.Lib.PlaneTurn.flow_good hflow
  have hlaw := IGBlueprint.Lib.N24_5.planeLaw_rayLaw hgood
  have hρ : (Seed.flow k 0 0).ρ = 2 - k := by simp [Seed.flow]
  have hμ : -(Seed.flow k 0 0).μ = 0 := by simp [Seed.μ, Seed.flow]
  rw [ae_all_iff]
  intro q
  obtain ⟨hF, hI, -, -, hrect⟩ := (hlaw.2.2 (q : ℝ)).2.2
  have h := hrect {y | (y.2.1 (q : ℝ)).2.1 ∈ Ioo 0 (2 * Real.pi)} Gᶜ
    ((measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply (q : ℝ)).comp
      (measurable_fst.comp measurable_snd)))) measurableSet_Ioo) hGm.compl
  have hA : MeasurableSet {y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord | (y.2.1 (q : ℝ)).2.1 ∈ Ioo 0 (2 * Real.pi)} :=
    (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply (q : ℝ)).comp
      (measurable_fst.comp measurable_snd)))) measurableSet_Ioo
  have h0 := h.trans (lintegral_eq_zero_of_ae_eq_zero (by
    filter_upwards [ae_restrict_mem₀ (hF.nullMeasurable hA)] with a ha
    have hX : a.X q ∈ Ioo 0 (2 * Real.pi) := by simpa [PlaneRay.record, PlaneRay.past] using ha
    have h1 := hG (a.w q) (a.v q) (by simpa [PlaneRay.v] using hX)
    show radial k (-(Seed.flow k 0 0).μ)
      (CircleWord.reciprocal (a.w q) (a.v q) (Seed.flow k 0 0).ρ) Gᶜ = 0
    rw [hμ, hρ]
    exact h1))
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) h0
  obtain ⟨hX, hn⟩ := Classical.not_imp.1 ha
  refine ⟨?_, hn⟩
  simpa [PlaneRay.record, PlaneRay.past] using hX

end MoT.N23.Piece
