import MoT.Pf.S23_T9
import MoT.Pf.S23_T11

/-!
# 23.T11: the values of the pair of lengths at the times `j/n` are enough in the limit

`t23_11`, as typed in the statement of node 23.T11. It is the proof of `MoT.Pf.S23_T11.t23_11` with the two inputs put in:
23.T9, part (i), from `MoT.Pf.S23_T9.t23_9`, and Theorem 19.3 from `MoT.Pf.S19_N7.thm19_3`. The approximation on the meshes
is `MoT.Pf.S23_T11.mesh_approx`. The proof rests on the open statements used below those two inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint MoT MoT.Sfc

namespace MoT.Pf.S23_T11m

/-- **23.T11.** -/
theorem t23_11 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (f : PlaneField × Contour → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    let u := fun x => (starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ)
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => f (similar γ (u x) (h x, η x)) - g n fun j => Z x (j / n)) 2 P)
        atTop (𝓝 0) :=
  by
  intro η Z u
  obtain ⟨Φ, hΦ, H⟩ := MoT.Pf.S23_T9.t23_9 γ hγ
  have HT : ∀ᵐ x ∂P, (η x).η 1 ≠ 0 ∧ similar γ (u x) (h x, η x) = Φ (Z x) := H P h ξ hC
  obtain ⟨σ, r, -, -, H3⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  have hB : BrownianPair σ r (fun t x => Z x t) P := (H3 P h ξ hC).1
  obtain ⟨M, hM⟩ := hb
  have := hC.prob
  obtain ⟨g, hg, ht⟩ :=
    MoT.Pf.S23_T11.mesh_approx P Z hB.meas hB.cont (fun z => f (Φ z)) (hf.comp hΦ) M fun z => hM _
  refine ⟨g, hg, ht.congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [HT] with x hx
  rw [hx.2]

end MoT.Pf.S23_T11m
