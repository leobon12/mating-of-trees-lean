import IGBlueprint.Lib.N9_4Redraw
import MoT.S26TR13F

/-! # Definitions and lemmas for `S26TR13G` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR13

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

theorem exists_minClock (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) : ∃ m, MinClock γ P (futZ γ h ξ) m ∧ TimeMem P m (futZ γ h ξ) := by
  have hγ0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hP := hS.coupled.prob
  have hρ := S26TRH.corr_mem hγ
  have hp : expo (-Real.cos (π * γ ^ 2 / 4)) = 4 / γ ^ 2 :=
    expo_eq ⟨by linarith [Real.lt_sq_of_sqrt_lt hγ.1], by nlinarith [hγ.2]⟩
  have hZ0 := hS.bm
  generalize -Real.cos (π * γ ^ 2 / 4) = ρ at hZ0 hp hρ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z1, 𝓕, hZ1, h𝓕1, hae1⟩ := Pf.S02_C0.exists_isIncrFilt hS.pos hρ' hZ0
  obtain ⟨Z, hZ, h𝓕, hZc, hae2⟩ := Pf.S02_C5.exists_good_version hZ1 h𝓕1
  obtain ⟨⟨b0, b1⟩, m, hm⟩ := Pf.S24_N1.simMin_localTime hS.pos hρ hZ h𝓕
  have hpath : ∀ᵐ x ∂P, path Z x = path (futZ γ h ξ) x := by
    filter_upwards [hae1, hae2] with x h1 h2
    exact h2.symm.trans (funext h1)
  refine ⟨m, ⟨fun t => ((hm.adapted t).mono (𝓕.le t) le_rfl).aemeasurable, ?_, ?_⟩, fun R => ?_⟩
  · filter_upwards [hpath, hm.clock] with x h1 h2
    rw [← h1]; exact h2
  · filter_upwards [hpath, hm.gaps (by linarith)] with x h1 h2
    rw [← h1, show 1 - 2 / γ ^ 2 = 1 - expo ρ / 2 by rw [hp]; ring]
    exact h2
  · filter_upwards [(S26TR9.expLaw_ac R).ae_le (S26TR9.time_mem hm), S26TR9.expLaw_ae hm hpath R] with q h1 h2
    rw [← h2]; exact h1

theorem ae_fst {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] {Q : Measure (A × B)} [IsFiniteMeasure Q]
    {p : A → Prop} (H : ∀ᵐ w ∂Q, p w.1) : ∀ᵐ a ∂Q.map Prod.fst, p a := by
  have h1 : ∀ᵐ w ∂Q.fst ⊗ₘ Q.condKernel, p w.1 := by rwa [Q.disintegrate Q.condKernel]
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with a ha
  exact ha.exists.choose_spec

end MoT.S26TR13
