import MoT.S27OCB

/-!
# Piece 27.O2, part F: conformal bijections of the half-plane on the closed half-plane (deterministic)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For

variable {ψ : ℂ → ℂ}

theorem conf_sphere (h : ConfOnto ψ hWin hWin) : ∃ S : Sph ≃ₜ Sph, ∀ z ∈ points hWin, S (pt z) = pt (ψ z) := by
  obtain ⟨g, hg⟩ := S03J2.half_eq h
  obtain ⟨S, hS⟩ := Lib.N25_6Land.mob_homeo (S03J2.det_pos g)
  exact ⟨S, fun z hz => by rw [hS z hz, hg hz]; rfl⟩

theorem S_Hc (h : ConfOnto ψ hWin hWin) {S : Sph ≃ₜ Sph} (hS : ∀ z ∈ points hWin, S (pt z) = pt (ψ z)) {w : Sph} (hw : w ∈ Hc) : S w ∈ Hc := by
  have h1 : S '' (pt '' {z : ℂ | 0 < z.im}) ⊆ pt '' {z : ℂ | 0 < z.im} := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨ψ z, h.2.mapsTo hz, (hS z hz).symm⟩
  exact closure_mono h1 (image_closure_subset_closure_image S.continuous (mem_image_of_mem _ hw))

/-- If both marks are kept, it is a dilation. -/
theorem conf_dil (h : ConfOnto ψ hWin hWin) {S : Sph ≃ₜ Sph} (hS : ∀ z ∈ points hWin, S (pt z) = pt (ψ z)) (h0 : S (pt 0) = pt 0) (h1 : S pole = pole) :
    ∃ a : ℝ, 0 < a ∧ (∀ z ∈ points hWin, ψ z = a * z) ∧ ∀ x : ℝ, S (realPt x) = realPt (a * x) := by
  obtain ⟨g, hg⟩ := S03J2.half_eq h
  have hd := S03J2.det_pos g
  set p := g 0 0
  set q := g 0 1
  set c := g 1 0
  set d := g 1 1
  have hf : ∀ z ∈ points hWin, ψ z = ((p : ℂ) * z + q) / (c * z + d) := fun z hz => hg hz
  have hI : ∀ y : ℝ, 0 < y → ((y : ℂ) * Complex.I) ∈ points hWin := fun y hy => by
    show 0 < ((y : ℂ) * Complex.I).im
    simpa using hy
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hc : c = 0 := by
    by_contra hc
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have k0 : Tendsto (fun y : ℝ => ((y : ℂ) * Complex.I)⁻¹) atTop (𝓝 0) := by
      have : Tendsto (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ) * Complex.I⁻¹) atTop (𝓝 (((0 : ℝ) : ℂ) * Complex.I⁻¹)) :=
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).mul_const _
      simpa [mul_inv, mul_comm] using this
    have k1 : Tendsto (fun y : ℝ => ψ (y * Complex.I)) atTop (𝓝 ((p : ℂ) / c)) := by
      have : Tendsto (fun y : ℝ => ((p : ℂ) + q * ((y : ℂ) * Complex.I)⁻¹) / (c + d * ((y : ℂ) * Complex.I)⁻¹)) atTop
          (𝓝 (((p : ℂ) + q * 0) / (c + d * 0))) := (tendsto_const_nhds.add (k0.const_mul _)).div (tendsto_const_nhds.add (k0.const_mul _)) (by simpa using hc')
      simp only [mul_zero, add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      have hz : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hy.ne') Complex.I_ne_zero
      rw [hf _ (hI y hy), ← mul_div_mul_right _ _ hz, add_mul, add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hz, mul_one, mul_one]
    have k2 : Tendsto (fun y : ℝ => pt ((y : ℂ) * Complex.I)) atTop (𝓝 pole) := by
      have h2 : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_id.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with y hy
        simp [abs_of_pos hy]
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h2
      exact OnePoint.tendsto_coe_infty.comp h2
    have k3 := (S.continuous.tendsto pole).comp k2
    rw [h1] at k3
    have k4 : Tendsto (fun y : ℝ => pt (ψ (y * Complex.I))) atTop (𝓝 pole) := k3.congr' (by
      filter_upwards [eventually_gt_atTop 0] with y hy using hS _ (hI y hy))
    exact OnePoint.coe_ne_infty _ (tendsto_nhds_unique ((hpt.tendsto _).comp k1) k4)
  have hpd : 0 < p * d := by rw [hc, mul_zero, sub_zero] at hd; exact hd
  have hd0 : d ≠ 0 := by rintro h; rw [h, mul_zero] at hpd; exact lt_irrefl _ hpd
  have hd1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
  have hf' : ∀ z ∈ points hWin, ψ z = ((p : ℂ) * z + q) / d := fun z hz => by rw [hf z hz, hc]; simp
  have hq : q = 0 := by
    have k0 : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun y : ℝ => (y : ℂ) * Complex.I := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have k1 : Tendsto (fun y : ℝ => pt (ψ (y * Complex.I))) (𝓝[>] 0) (𝓝 (pt (((p : ℂ) * 0 + q) / d))) := by
      refine (hpt.tendsto _).comp ((((k0.const_mul _).add_const _).div_const _).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy using (hf' _ (hI y hy)).symm
    have k2 : Tendsto (fun y : ℝ => pt (ψ (y * Complex.I))) (𝓝[>] 0) (𝓝 (pt 0)) := by
      have := (S.continuous.tendsto (pt 0)).comp ((hpt.tendsto 0).comp k0)
      rw [h0] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using hS _ (hI y hy)
    have k3 := OnePoint.coe_injective (tendsto_nhds_unique k1 k2)
    rw [mul_zero, zero_add, div_eq_zero_iff] at k3
    exact_mod_cast k3.resolve_right hd1
  have ha : 0 < p / d := by
    have := div_pos hpd (mul_self_pos.2 hd0)
    rwa [mul_div_mul_right _ _ hd0] at this
  have hz : ∀ z ∈ points hWin, ψ z = ((p / d : ℝ) : ℂ) * z := fun z hz => by
    rw [hf' z hz, hq]; push_cast; ring
  refine ⟨p / d, ha, hz, fun x => ?_⟩
  -- both sides are limits from inside
  have k0 : Tendsto (fun y : ℝ => (x : ℂ) + y * Complex.I) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hin : ∀ y : ℝ, 0 < y → (x : ℂ) + y * Complex.I ∈ points hWin := fun y hy => by
    show 0 < ((x : ℂ) + y * Complex.I).im
    simpa using hy
  have k1 : Tendsto (fun y : ℝ => pt (ψ (x + y * Complex.I))) (𝓝[>] 0) (𝓝 (S (pt x))) := by
    refine ((S.continuous.tendsto _).comp ((hpt.tendsto _).comp k0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using hS _ (hin y hy)
  have k2 : Tendsto (fun y : ℝ => pt (ψ (x + y * Complex.I))) (𝓝[>] 0) (𝓝 (pt (((p / d : ℝ) : ℂ) * x))) := by
    refine (hpt.tendsto _).comp ((k0.const_mul _).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (hz _ (hin y hy)).symm
  rw [show realPt (p / d * x) = pt (((p / d : ℝ) : ℂ) * x) by unfold realPt; push_cast; rfl]
  exact tendsto_nhds_unique k1 k2

end MoT.S27OC
