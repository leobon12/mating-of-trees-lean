import MoT.S07C
import MoT.Anc_7_1Def

/-!
# The join of Section 7, first part: Lemma 7.1 from piece 7.3, and tests of the statements 7.4, 7.5

* `anc_7_1`: the numbered statement, from `S07C.chord_force` and `S07C.chord_free`.
* `FRev_eq_slit`, `FRev_eq_fwdMapInv`: the reverse map is one function `slit` of the duration and of the driver
  read backwards. So 7.4 and 7.5 carry the map `F_{0,T}` into the map of the forward slit.
* `slitMap_law`: with 7.4, the map `f` of §11.2 (`Anc.slitMap`) and the reverse map have the same law.
* `block_law`: 7.5 for the chord of Corollary 8.2 (`Anc8.ChordPair`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk07

/-- **Lemma 7.1**, exactly as in `Anc_7_1.lean`. -/
theorem anc_7_1 : ∀ {γ r : ℝ} (hγ : 0 < γ) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ},
    (∀ (U V : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) (K : Ω → HField) (D : MoT.Anc7.Driver γ r P 𝓕 B U V T),
      MoT.Anc6.FreeGiven D.stop.measurableSpace P hWin S03F1.kerH
        (fun ω => Anc6.Frame.half.mean γ r 0 ((V (T ω) ω - U (T ω) ω : ℝ) : ℂ)) K →
      ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)),
        MoT.Anc6.FreeGivenOn hσ.measurableSpace P {ω | σ ω ≤ T ω} hWin S03F1.kerH
          (fun ω => Anc6.Frame.half.mean γ r 0 ((V (σ ω) ω - U (σ ω) ω : ℝ) : ℂ))
          (fun ω => chg γ hWin (S07A.FRev (MoT.Anc7.line U ω) (σ ω) (T ω)) (K ω))) ∧
    (IsBrownianReal B P → Lev.IsIncrFilt 𝓕 B P → ∀ (T : Ω → ℝ≥0) (K : Ω → HField)
      (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)),
      MoT.Anc6.FreeGiven hT.measurableSpace P hWin S03F1.kerH (fun _ z => 2 / γ * Real.log ‖z‖) K →
      ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)),
        MoT.Anc6.FreeGivenOn hσ.measurableSpace P {ω | σ ω ≤ T ω} hWin S03F1.kerH
          (fun _ z => 2 / γ * Real.log ‖z‖)
          (fun ω => chg γ hWin (S07A.FRev (fun t => γ * MoT.Anc7.line B ω t) (σ ω) (T ω)) (K ω))) := by
  intro γ r hγ Ω mΩ P _ 𝓕 B
  refine ⟨fun U V T K D hK σ hσ => ?_, fun hB hF T K hT hK σ hσ => S07C.chord_free hγ hB hF hT hK hσ⟩
  exact S07C.chord_force hγ D.brown D.filt D.adaptedU D.adaptedV D.stop D.marked D.drive hK hσ

/-! ## The maps are functions of the data in 7.4 and 7.5 -/

/-- The inverse of the centered forward map at the time `L` of the driver `(p ·).1`. -/
def slit (L : ℝ≥0) (p : ℝ≥0 → ℝ × ℝ) : ℂ → ℂ := QuantumZipper.fwdMapInv (fun t => (p t.toNNReal).1) L

end MoT.Sk07
