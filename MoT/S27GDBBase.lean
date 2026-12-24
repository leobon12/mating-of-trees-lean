import MoT.S31B1K
import MoT.S27GDBDef

/-! # Definitions and lemmas for `S27GDB` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27GD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27 MoT.Sk28
open MoT.Sec27G1 (Linked recPath IsCut)
open MoT.Pf.S27_G1 (invL_mem invR_mem clock_of_mem_Ioo)

variable {γ : ℝ}

/-! ## Samples -/

theorem exists_std_sample (hγ : γ ∈ Ioo (√2) 2) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (σ : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0), Sample γ σ P h ξ ℓ := by
  obtain ⟨P, h, ξ, hC, -⟩ := S31B1.exists_sample hγ
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have := Lib.N79_1Fch.std_plane (S31B1.period_facts hγ)
  obtain ⟨σ, ℓ, H⟩ := exists_clock hγ hC
  exact ⟨_, _, inferInstance, P, h, ξ, σ, ℓ, H⟩

end MoT.S27GD
