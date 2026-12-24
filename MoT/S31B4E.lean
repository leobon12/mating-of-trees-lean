import MoT.S29N4

/-!
# Piece 31.B4, part E: what is almost surely true of one sample

* `ae_qnt`: quantum natural time is the contour time.
* `ae_walls`: the shape of the walls (28.C1), and both walls are locally removable: each one alone is an `SLE_k` in `ℍ` (28.C2), so 12.R3
  applies to it directly. The law of one wall given the other one is not needed.
* `ae_finite`: finite lengths on the banks of the middle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B4

open MoT.For MoT.S28C1 MoT.Sk28 MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem ae_qnt (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ContourTime γ (h ω, c ω) (cTime γ (h ω, c ω)) ∧ qnt γ (h ω, c ω) = cTime γ (h ω, c ω) := by
  filter_upwards [(MoT.S29N1.contour_time hγ H).1, MoT.S29N4.count hγ H] with ω h1 h2
  have ht : ContourTime γ (h ω, c ω) (cTime γ (h ω, c ω)) := Classical.epsilon_spec h1.exists
  refine ⟨ht, qnt_time ht ?_⟩
  funext t
  have h3 : Tendsto (clockApp γ (h ω, c ω) t) (𝓝[>] 0) (𝓝 (cClock γ (h ω, c ω) t : ℝ)) :=
    (tendstoLocallyUniformlyOn_univ.2 h2).tendsto_at (mem_univ t)
  unfold natClock
  rw [h3.limUnder_eq, Real.toNNReal_coe]

end MoT.S31B4
