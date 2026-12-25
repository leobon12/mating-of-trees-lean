import MoT.Num.N23_4Def
import MoT.Pf.S17_N17_3
import MoT.Pf.S21_main

/-! # Proposition 23.4: the change of clock, and the two relations are closed -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

/-- `τ` is an increasing homeomorphism with `η(τ(t)) = ξ(t)`, and `E_L`, `E_R` are closed. -/
theorem n23_4_clock (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Sfc.Coupled γ P h ξ) :
    ∀ᵐ x ∂P, (StrictMono (quantumTime γ (h x) (ξ x)) ∧ Continuous (quantumTime γ (h x) (ξ x)) ∧
        Function.Surjective (quantumTime γ (h x) (ξ x)) ∧
        ∀ t, (Sfc.quantumCurve γ (h x) (ξ x)).η (quantumTime γ (h x) (ξ x) t) = (ξ x).η t) ∧
      ∀ i, IsClosed (areaRel γ i (h x) (ξ x)) := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S21_main.thm21_2 γ hγ P h ξ hC (fun _ => 0)] with x hx hz
  obtain ⟨-, -, -, -, -, τ, hτ, -, hξ⟩ := hx
  obtain ⟨z, hz, -⟩ := hz
  have hq : quantumTime γ (h x) (ξ x) = τ := funext fun t => (hτ t).symm
  refine ⟨?_, fun i => ?_⟩
  · rw [hq]
    refine ⟨τ.strictMono, τ.continuous, τ.surjective, fun t => ?_⟩
    exact (congrFun (congrArg Contour.η hξ) t).symm
  · have hc : Continuous fun u => Sfc.coord i (Sfc.lengthPair γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) u) := by
      rw [← hz]
      cases i
      · exact continuous_fst.comp z.continuous
      · exact continuous_snd.comp z.continuous
    have := (Sfc.isClosed_treeRel hc).preimage
      (f := fun p : ℝ × ℝ => (τ p.1, τ p.2)) ((τ.continuous.comp continuous_fst).prodMk (τ.continuous.comp continuous_snd))
    unfold areaRel
    rw [hq]
    exact this

end MoT.N23
