import MoT.Num.N23_ray_mom_area
import MoT.Num.N23_ray_mom_lim

/-! # 23.6, the local comparison, part 1: the truncated first moment of the chaos over a measure on the patch

Text (from "Use the insertion formula" to eq:minkcomp): under sampling by the chaos the cone gets the insertion
`(γ/2) K(·, z)`, the area then has the extra factor `‖· - z‖^(-γ²/2)`, which is integrable, so the event that the area near the
centre is at most `A` keeps probability at least `1/2`, uniformly in `z` on the disk. No curve occurs. The disk may lie anywhere
in the plane, so the densities are those without the condition on `ℍ`.

Parts: the vague limit under the cone (`RayMom.ae_cone`), the second moments (`RayMom.sq_cone`), the lower bound for the density on the
event of bounded area (`RayMom.low_dens`), the passage to the limit (`RayMom.mass_low`), and the translation of the patch from the disk
around `1/2` (`RayMom.vg_tr`, `RayMom.seq_tr`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

theorem ray_mom (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (w : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A K : ℝ≥0, ∀ σ : Measure ℂ, σ (Metric.ball w (1 / 10))ᶜ = 0 →
      (∃ p : ℝ, γ ^ 2 / 4 < p ∧ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂σ ∂σ < ⊤) →
      ∃ M : PlaneField → Measure ℂ,
        (∀ᵐ h ∂coneField γ (4 - γ ^ 2), QuantumZipper.IsVagueLimitOn (Metric.ball w (1 / 10))
          (chaosSeqAll γ (shiftField γ (patchCentre w) h) σ) (M h)) ∧
        σ univ ≤ K * ∫⁻ h in {h | planeArea γ h (Metric.ball 0 n) ≤ A}, M h univ ∂coneField γ (4 - γ ^ 2) := by
  obtain ⟨A, c, hc, hlow⟩ := RayMom.low_dens hγ n hn
  refine ⟨A, 2 / c, fun σ hσ ⟨p, hp, hI⟩ => ?_⟩
  have hσf : IsFiniteMeasure σ := RayMom.fin_en hσ (lt_of_le_of_lt (by positivity) hp) hI
  set z₀ : ℂ := patchCentre w with hz₀
  set ρ : Measure ℂ := σ.map fun z => z - z₀ with hρd
  set B : Set ℂ := Metric.ball (1 / 2 : ℂ) (1 / 10) with hBd
  have he : MeasurableEmbedding fun z : ℂ => z - z₀ := (Homeomorph.subRight z₀).measurableEmbedding
  have hρf : IsFiniteMeasure ρ := by rw [hρd]; infer_instance
  have hmem : ∀ z : ℂ, z + z₀ ∈ Metric.ball w (1 / 10) ↔ z ∈ B := fun z => by
    rw [hBd, mem_ball_iff_norm, mem_ball_iff_norm, hz₀, patchCentre, show z + (w - 1 / 2) - w = z - 1 / 2 by ring]
  have hB : ρ Bᶜ = 0 := by
    have hs : (fun z : ℂ => z - z₀) ⁻¹' Bᶜ ⊆ (Metric.ball w (1 / 10))ᶜ := by
      intro z hz
      rw [mem_preimage, mem_compl_iff, ← hmem, sub_add_cancel] at hz
      exact hz
    rw [hρd, he.map_apply]
    exact measure_mono_null hs hσ
  have hI' : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤ := by
    rw [hρd]; simp only [he.lintegral_map, edist_sub_right]; exact hI
  have h0 : (0 : ℂ) ∉ B := by
    rw [hBd, mem_ball_iff_norm, zero_sub, norm_neg]; norm_num
  have hρK : ρ RayMom.Kpᶜ = 0 := measure_mono_null (compl_subset_compl.2 Metric.ball_subset_closedBall) hB
  refine ⟨fun h => (RayMom.lim γ ρ B h).map fun z => z + z₀, ?_, ?_⟩
  · filter_upwards [RayMom.ae_cone hγ (4 - γ ^ 2) RayMom.kp_compact Metric.isOpen_ball h0 ρ hρK hp hI'] with h hh
    rw [show chaosSeqAll γ (shiftField γ z₀ h) σ = fun j => (chaosSeqAll γ h ρ j).map fun z => z + z₀ from
      funext fun j => RayMom.seq_tr γ z₀ h σ j]
    exact RayMom.vg_tr z₀ Metric.isOpen_ball.measurableSet hmem hh
  · have h1 : (c : ℝ≥0∞) * ρ univ ≤ 2 * ∫⁻ h in {h | planeArea γ h (Metric.ball 0 n) ≤ A}, RayMom.lim γ ρ B h univ
        ∂coneField γ (4 - γ ^ 2) := RayMom.mass_low hγ hlow ρ hB hp hI'
    have hm : Measurable fun z : ℂ => z + z₀ := measurable_id.add_const z₀
    have h2 : ∀ h, (RayMom.lim γ ρ B h).map (fun z => z + z₀) univ = RayMom.lim γ ρ B h univ := fun h => by
      rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    have h3 : ρ univ = σ univ := by rw [hρd, he.map_apply, preimage_univ]
    have hc' : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc.ne'
    simp only [h2]
    rw [h3] at h1
    rw [ENNReal.coe_div hc.ne', ENNReal.coe_ofNat, ENNReal.div_eq_inv_mul, mul_assoc]
    calc σ univ = (c : ℝ≥0∞)⁻¹ * (c * σ univ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc' ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h1

end MoT.N23.Piece
