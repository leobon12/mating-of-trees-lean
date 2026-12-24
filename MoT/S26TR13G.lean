import IGBlueprint.Lib.N11_4SriLan
import MoT.S26TR13F
import MoT.S27CBC
import MoT.S26TR9

/-!
# 26.Tr13, part G: from the coupling to the sample

`exists_minClock`: a clock of the simultaneous minima for which the record time of the experiments is a time of simultaneous minimum. `ae_fst`: an almost sure
property of the first component of a coupling, measurable or not. `ae_big`: on a standard Borel space all gaps of colour `L` and size above one fit.
-/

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

/-- **All gaps of colour `L` and size above one**, on a standard Borel space. -/
theorem ae_big [StandardBorelSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) :
    ∀ᵐ x ∂P, let z := futPath γ (h x) (quantumCurve γ (h x) (ξ x))
      ∀ a b, IsGap (ancFree z) a b → 1 < coord .left (z b) - coord .left (z a) →
        ∀ q, IsTimedDisk γ (h x) (quantumCurve γ (h x) (ξ x)) a b q → Fits γ z .left a b q := by
  have := hS.coupled.prob
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hρ := S26TRH.corr_mem hγ
  have hexpo : expo (Sk26t.corr γ) / 2 = 2 / γ ^ 2 := by
    rw [show Sk26t.corr γ = -Real.cos (π * γ ^ 2 / 4) from rfl,
      expo_eq ⟨by linarith [Real.lt_sq_of_sqrt_lt hγ.1], by nlinarith [hγ.2, (Real.sqrt_nonneg 2).trans_lt hγ.1]⟩]; ring
  obtain ⟨m, hm, hmT⟩ := exists_minClock hγ hS
  have key : ∀ M : ℕ, ∀ᵐ x ∂P, ∀ v ∈ selLabels (path ℓ x) (path (futZ γ h ξ) x) .left 1 (M + 1),
      ∀ q, IsTimedDisk γ (h x) (quantumCurve γ (h x) (ξ x)) (invL (path ℓ x) v) (invR (path ℓ x) v) q →
        Fits γ (path (futZ γ h ξ) x) .left (invL (path ℓ x) v) (invR (path ℓ x) v) q := fun M => by
    have hM : (0 : ℝ≥0) < M + 1 := by positivity
    obtain ⟨h1, -, -, ⟨N, hN⟩, -⟩ := S26TR6.n26_Tr6 hS.pos hρ hS.bm hS.meas hS.clock (by rw [hexpo]; exact hS.count) .left one_pos hM
    obtain ⟨R, un, Q, hQ⟩ := S26TR9.n26_Tr9 hγ hS hm hM hN
    have := hQ.prob
    refine S27CB.of_selected (p := fun q => ∀ d, IsTimedDisk γ (h q.1) (quantumCurve γ (h q.1) (ξ q.1)) (invL (path ℓ q.1) q.2) (invR (path ℓ q.1) q.2) d →
        Fits γ (path (futZ γ h ξ) q.1) .left (invL (path ℓ q.1) q.2) (invR (path ℓ q.1) q.2) d) hN one_pos h1 ?_
    have h2 := ae_fst (p := fun q : Ω × ℝ≥0 => ∀ d, IsTimedDisk γ (h q.1) (quantumCurve γ (h q.1) (ξ q.1)) (invL (path ℓ q.1) q.2) (invR (path ℓ q.1) q.2) d →
        Fits γ (path (futZ γ h ξ) q.1) .left (invL (path ℓ q.1) q.2) (invR (path ℓ q.1) q.2) d) (coupled_fits hγ hS hm hmT hM hN hQ (S27CB.ae_nice_gap hγ hρ hS))
    rwa [hQ.actual] at h2
  filter_upwards [ae_all_iff.2 key, hS.clock] with x h1 h3
  intro z a b hab hsz q hq
  obtain ⟨hv, ea, eb⟩ := (Pf.S02_Gap.isGap_iff h3 Pf.S02_C4.zero_mem_ancFree a b).1 hab
  set v := path ℓ x b
  obtain ⟨M, hM⟩ := exists_nat_ge v
  have h4 : v ∈ selLabels (path ℓ x) (path (futZ γ h ξ) x) .left 1 (M + 1) := by
    refine ⟨hv, hM.trans (le_add_of_nonneg_right zero_le_one), ?_⟩
    show 1 < coord .left (z (invR (path ℓ x) v) - z (invL (path ℓ x) v))
    rw [← ea, ← eb, S26TRH.coord_sub]; exact hsz
  have h5 := h1 M v h4
  rw [← ea, ← eb] at h5
  exact h5 q hq

end MoT.S26TR13
