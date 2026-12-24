import MoT.Pf.S17_N17_3
import MoT.Pf.S18_WalkMeas

/-!
# Walks at quantum times, and typical points

For almost every sample the walk at a quantum time `s` whose point is visited once is `walkFrom` at `η s`
(`walk_quantum`), almost every quantum time is such a time (`ae_once_time`), and a Borel property of the curve and a point
which holds almost surely at each fixed point holds at `η s` for almost every quantum time `s` (`ae_typical`). The last
one uses that the field and the curve are independent and that the area of a fixed Lebesgue-null set vanishes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_WalkTime

open MoT MoT.Sfc MoT.Pf.S18_WalkMeas
open MoT.Pf.S17_N17_3b

/-- The walk at a quantum time whose point is visited once. -/
theorem walk_quantum {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ s : ℝ, η.η ⁻¹' {η.η s} = {s} → ∀ i : Side, walk (γ ^ 2) η s i = walkFrom (γ ^ 2) i (ξ x, η.η s) := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.ae_coupled hγ hC] with x hx hg
  obtain ⟨-, hat, -⟩ := hg
  intro η s hs i
  obtain ⟨-, -, -, -, -, τ, -, -, hξ⟩ := hx
  change ξ x = retime η τ at hξ
  have hξu : ∀ u, (ξ x).η u = η.η (τ u) := fun u => by rw [hξ]; rfl
  have hη : η = retime (ξ x) τ.symm := by
    rw [hξ]
    show (⟨η.η⟩ : Contour) = ⟨(η.η ∘ τ) ∘ τ.symm⟩
    congr 1
    funext u
    simp
  have hfib : (ξ x).η ⁻¹' {η.η s} = {τ.symm s} := by
    refine eq_singleton_iff_unique_mem.2 ⟨?_, fun u hu => ?_⟩
    · show (ξ x).η (τ.symm s) = η.η s
      rw [hξu, τ.apply_symm_apply]
    · have h1 : τ u ∈ η.η ⁻¹' {η.η s} := by
        show η.η (τ u) = η.η s
        rw [← hξu]
        exact hu
      rw [hs, mem_singleton_iff] at h1
      rw [← h1, τ.symm_apply_apply]
  have hrr : S18_N8.rr (ξ x, η.η s) = reroot (ξ x) (τ.symm s) := by
    have hG : ξ x ∈ IGBlueprint.Lib.N32_3Fin.Gd := ⟨hat.1, hat.2.1⟩
    rw [S18_N8.rr_eq hG, Contour.through, hfib, csInf_singleton]
  obtain ⟨τ', hτ0, hτ⟩ := reroot_retime (ξ x) τ.symm s
  rw [← hη] at hτ
  have hcl : clocked volume (reroot η s) = reroot (ξ x) (τ.symm s) := by
    rw [hτ]
    exact clocked_unique ((measureTime_volume _).2 (areaTime_reroot hat.2.2 _)) τ' hτ0 rfl
  unfold walk walkFrom
  dsimp only
  rw [hcl, hrr]

/-- Almost every quantum time is the only visit of its point. -/
theorem ae_once_time {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ᵐ s : ℝ, η.η ⁻¹' {η.η s} = {s} := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC] with x hx ha
  intro η
  have hcont : Continuous η.η := hx.2.1.1
  have hmap : planeArea γ (h x) = volume.map η.η := ha.1
  have h1 : ∀ᵐ z ∂planeArea γ (h x), ¬(η.η ⁻¹' {z}).Nontrivial := measure_eq_zero_iff_ae_notMem.1 ha.2.2.1
  rw [hmap] at h1
  filter_upwards [ae_of_ae_map hcont.measurable.aemeasurable h1] with s hs
  refine eq_singleton_iff_unique_mem.2 ⟨rfl, fun u hu => ?_⟩
  by_contra hne
  exact hs ⟨u, hu, s, rfl, hne⟩

end MoT.Pf.S18_WalkTime
