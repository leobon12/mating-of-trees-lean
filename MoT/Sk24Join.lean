import MoT.S31B1K
import MoT.S24N1D
import MoT.S24N6C
import MoT.S24N6D

/-!
# Section 24, first part, the join: Lemma 24.3

`thm24_3` is Lemma 24.3 of the text for the beads of the prefixes of the future half at the time zero of the cone with its curve. The numbered lemma had no
statement in Lean; this is it. `join24_1` and `join24_2` are in `Sk24JoinA.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Sk24

open MoT.Lev

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **22.2 for the version `Z`**: it is a planar Brownian motion with a correlation in `(0,1)`; the constants depend on `γ` only. -/
theorem future_planar (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) :
    ∃ σ ρ : ℝ, 0 < σ ∧ (0 < ρ ∧ ρ < 1) ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Sfc.Coupled γ P h ξ →
      ∀ {Z : ℝ≥0 → Ω → ℝ × ℝ}, IsFuture γ P h ξ Z → IsPlanarBM σ ρ Z P := by
  have hR : Zip.Range γ := ⟨(Real.sqrt_lt' hγ.1).2 hthin, hγ.2⟩
  obtain ⟨σ, ρ, hσ, hρ, H⟩ := S31B1.exists_pair hR
  exact ⟨σ, ρ, hσ, hρ, fun P h ξ hC Z hZ =>
    Pf.S02_C0.isPlanarBM_congr (S31B1.planar_of_pair (H P h ξ hC) (abs_le.2 ⟨by linarith [hρ.1], hρ.2.le⟩)) hZ⟩

/-- **Lemma 24.3**, `2 < k < 4`, `k = γ²`. Text 34-potential 278-340. For the cone with its curve let `Z` be the pair of the boundary lengths after the time zero, `ℓ` the local
time of its simultaneous running minima. There is a measurable list `r` of the beads of the prefixes, one for each gap of the minima, each the block of a component of the
future half (`Lists`, `Blocks`), such that the law of the tagged bead is `eq:taglaw`, with the independence, the finite mean and the law of the filling (`TagLaw`), and
with the two statements about `R → ∞` (`TagLong`). -/
theorem thm24_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Sfc.Coupled γ P h ξ) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsFuture γ P h ξ Z) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P) :
    ∃ r : Ω → RawChain (Dec hWin 1), AEMeasurable r P ∧
      (∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x) ∧ Blocks γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) (path ℓ x) (r x)) ∧
      TagLaw γ P ℓ Z r ∧ TagLong P ℓ Z := by
  have := hC.prob
  obtain ⟨σ, ρ, hσ, hρ, H⟩ := future_planar γ hγ hthin
  have hB := H P h ξ hC hZ
  obtain ⟨C, hC0, HC⟩ := MoT.S24N1D.labels_poisson γ hγ hthin
  obtain ⟨r, hr, hL, hN⟩ := HC P h ξ hC hZ h𝓕 hβ hℓ
  have hL' := hL.mono fun _ h => h.1
  have hT := MoT.S24N6C.tagged_bead γ hγ hthin hσ hρ hB h𝓕 hβ hℓ hr hL' hC0 hN
  exact ⟨r, hr, hL, hT, MoT.S24N6D.n24_N6b2_type γ hγ hσ hρ hB h𝓕 hβ hℓ hL' hT⟩

/-- The hypotheses of `thm24_3` can be satisfied: `Z`, the filtration and the local time exist for every sample. -/
theorem setting_exists (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Sfc.Coupled γ P h ξ) : ∃ (Z : ℝ≥0 → Ω → ℝ × ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (β : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0), IsFuture γ P h ξ Z ∧ IsIncrFilt 𝓕 Z P ∧
      (0 < β ∧ β ≤ 1) ∧ IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P := by
  have := hC.prob
  obtain ⟨σ, ρ, hσ, hρ, H⟩ := future_planar γ hγ hthin
  have hB := H P h ξ hC (Z := fun t x => Sfc.lengthPair γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) t) (.of_forall fun _ _ => rfl)
  obtain ⟨Z, 𝓕, hZ, h𝓕, hae⟩ := Pf.S02_C0.exists_isIncrFilt hσ ⟨by linarith [hρ.1], hρ.2⟩ hB
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S24_N1.simMin_regen hσ hρ hZ h𝓕).1
  exact ⟨Z, 𝓕, β, ℓ, hae, h𝓕, ⟨h0, h1⟩, hℓ⟩

end MoT.Sk24
