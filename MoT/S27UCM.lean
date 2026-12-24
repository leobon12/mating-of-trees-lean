import MoT.S27CD
import MoT.S27UCMDef

/-!
# 27.U3a, part M: the lists of one sample

`exists_good`: the points of the gaps of a sample are measurable, and one Borel map reads the timed disks from them (copied from the first half of
`S27CD.half_law`). `fillings_meas`: so the list of fillings is measurable. `exists_clockmap`: one Borel map puts the clock on the fillings.
`ae_distinct_half`: different jumps of the forests of the half have different disks (27.C4, and different jumps of a stable path have different sizes).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev MoT.Sfc MoT.Sk25 MoT.Sk26 MoT.Sk27
open MoT.S02C9 (Mk)
open MoT.S27CD (GoodOne)
open MoT.Zip (pIdx)

variable {γ : ℝ}

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-! ## Different disks -/

/-- **The forests of the half have different disks.** -/
theorem ae_distinct_half (hγ : γ ∈ Ioo (√2) 2) (hs : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∀ᵐ x ∂P, Distinct (halfForest γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x))) := by
  obtain ⟨κ₀, hκ₀, H⟩ := MoT.S27CD.n27_C4 hγ
  have h1 := H P h ξ σ ℓ hs
  have h2 := Zip.HasLawOn.ae h1 ((Measure.quasiMeasurePreserving_fst.ae (ae_one hγ .left)).and (Measure.quasiMeasurePreserving_snd.ae (ae_one hγ .right)))
  filter_upwards [h2] with x k s
  have k' : One (halfForest γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ₀ (path ℓ x)) s) := by
    cases s
    · exact k.1
    · exact k.2
  show One _
  rw [S27UD.halfForest_slow hκ₀ hκ]
  exact one_resc _ k'

end Sample

end MoT.S27UC
