import MoT.GEN
import MoT.S28C1

/-!
# Facts of `ForOpen.lean` which follow from finished theorems

`GEN.isProb_diskSeed` from the law of the disk (4.C3), `GEN.ae_wall` from 28.C1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.GEN

/-- The law of the rooted disk modulo its size has mass one: the biasing moment of the perimeter is positive and finite (4.C3, `W = 2`). -/
theorem isProb_diskSeed : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2), IsProbabilityMeasure (MoT.For.diskSeed γ) := by
  intro γ hγ
  have h0 := hγ.1
  have hW : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have hd := Sk04.disk_drift hγ hW
  exact S04C3.prob_norm (S04C3.meas_perimeter γ) (S04C3.perim_pos hγ hd)
    (perimeter_moment hγ hd (by positivity) (Sk04.disk_exp hγ (by nlinarith))).2

theorem ae_wall : ∀ {γ : ℝ} {ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂),
    ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ s, ∃! w, MoT.For.IsWall c s w := @S28C1.ae_wall_proved

end MoT.GEN
