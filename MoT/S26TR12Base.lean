import IGBlueprint.Lib.N9_4Redraw
import MoT.S27CDDef
import MoT.S26TR12Def
import MoT.S26TR15B
import MoT.S26TRH

/-! # Definitions and lemmas for `S26TR12` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR12

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For MoT.S26TR11
open MoT.S02C9 (Mk)
open MoT.Sk02x (swapMark axPt axPt_mem)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- 26.Tr6 for a sample. -/
theorem mark_law (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (j : Side) {v₀ : ℝ≥0} (hv : 0 < v₀) :
    (∃ N, IsSelected P ℓ (futZ γ h ξ) j 1 v₀ N) ∧ ∀ N, IsSelected P ℓ (futZ γ h ξ) j 1 v₀ N → AEMeasurable (szMark γ h ξ ℓ j) N ∧
      ∀ Φ : ℝ × Mk → ℝ≥0∞, Measurable Φ → ∫⁻ q, Φ (szMark γ h ξ ℓ j q) ∂N = limInt σ (Sk26t.corr γ) j 1 Φ := by
  have := hS.coupled.prob
  exact (S26TR6.n26_Tr6 hS.pos (S26TR15.corr_mem hγ) hS.bm hS.meas hS.clock (by
    rw [S26TR15.expo_corr hγ, show 4 / γ ^ 2 / 2 = 2 / γ ^ 2 by ring]; exact hS.count) j one_pos hv).2.2.2

/-- The clock of the simultaneous minima (also in `S26TR13G`, which rests on 26.Tr15a and so on this piece). -/
theorem exists_minClock (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) : ∃ m, MinClock γ P (futZ γ h ξ) m := by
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
  refine ⟨m, fun t => ((hm.adapted t).mono (𝓕.le t) le_rfl).aemeasurable, ?_, ?_⟩
  · filter_upwards [hpath, hm.clock] with x h1 h2
    rw [← h1]; exact h2
  · filter_upwards [hpath, hm.gaps (by linarith)] with x h1 h2
    rw [← h1, show 1 - 2 / γ ^ 2 = 1 - expo ρ / 2 by rw [hp]; ring]
    exact h2

/-- The mirror image of the limit law. -/
theorem limInt_swap {ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {Φ : ℝ × Mk → ℝ≥0∞} (hΦ : Measurable Φ) :
    limInt σ ρ .right 1 Φ = limInt σ ρ .left 1 fun p => Φ (p.1, swapMark p.2) := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  have hl0 : (0 : ℝ) < l := one_pos.trans hl
  have h1 := axPt_mem true hl0
  have h2 : coneExc σ ρ (jumpVec .right l) = (coneExc σ ρ (jumpVec .left l)).map swapMark :=
    S24J.coneExc_eq hσ hρ (axPt_mem false hl0) (S02CE.coneExc_swap hσ ⟨by linarith [hρ.1], hρ.2⟩ h1 (S24J.coneExc_spec hσ hρ h1))
  show _ * _ = _ * _
  have h3 : ∫⁻ q, Φ (l, q) ∂(coneExc σ ρ (jumpVec .left l)).map swapMark = ∫⁻ q, Φ (l, swapMark q) ∂coneExc σ ρ (jumpVec .left l) :=
    lintegral_map (f := fun q : Mk => Φ (l, q)) (hΦ.comp measurable_prodMk_left) S02CE.measurable_swapMark
  rw [h2, h3]

/-- The scale `σ` is a function of `γ`. -/
theorem scale_eq (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {σ' : ℝ} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {h' : Ω' → PlaneField}
    {ξ' : Ω' → Contour} {ℓ' : ℝ≥0 → Ω' → ℝ≥0} (hS' : Sample γ σ' P' h' ξ' ℓ') : σ = σ' := by
  obtain ⟨σ₀, h0, H⟩ := S27CD.exists_bm hγ
  have key : ∀ {τ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0},
      Sample γ τ P h ξ ℓ → τ = σ₀ := fun {τ _ _ P h ξ _} hS => by
    have h1 := hS.bm.cov₁₁ 1 1
    have h2 := (H P h ξ hS.coupled).cov₁₁ 1 1
    have h3 : bmCov ((1 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) = 1 := by simp [bmCov]
    rw [h1, h3, mul_one, mul_one] at h2
    exact (pow_left_inj₀ hS.pos.le h0.le two_ne_zero).1 h2
  rw [key hS, key hS']

/-- Two Borel functions of size and mark which have the same integrals. -/
theorem map_eq_of {A B V : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V] {N : Measure A} {N' : Measure B} {f : A → V} {g : B → V}
    (hf : AEMeasurable f N) (hg : AEMeasurable g N') (H : ∀ Φ : V → ℝ≥0∞, Measurable Φ → ∫⁻ x, Φ (f x) ∂N = ∫⁻ x, Φ (g x) ∂N') : N.map f = N'.map g := by
  ext A hA
  have h1 := H (A.indicator 1) (measurable_one.indicator hA)
  rw [← lintegral_map' (measurable_one.indicator hA).aemeasurable hf, ← lintegral_map' (measurable_one.indicator hA).aemeasurable hg,
    lintegral_indicator_one hA, lintegral_indicator_one hA] at h1
  exact h1

end MoT.S26TR12
