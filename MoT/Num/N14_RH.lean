import Mathlib

/-! # Carrying almost sure statements and measurability to an image measure (for `N14_R`) -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MoT.N14

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [MeasurableSpace Z]

/-- What holds a.e. holds a.e. on almost every fibre of `T`. -/
theorem ae_fiber (μ : Measure X) [IsFiniteMeasure μ] {T : X → Y} (hT : Measurable T) {R : X → Prop}
    (h : ∀ᵐ x ∂μ, R x) : ∃ κ : Kernel Y X, IsMarkovKernel κ ∧ ∀ᵐ y ∂μ.map T, ∀ᵐ x ∂κ y, R x ∧ T x = y := by
  let ρ := μ.map fun x => (T x, x)
  have hm : Measurable fun x => (T x, x) := hT.prodMk measurable_id
  have hfst : ρ.fst = μ.map T := Measure.fst_map_prodMk hT measurable_id
  refine ⟨ρ.condKernel, inferInstance, ?_⟩
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have heq : MeasurableSet {p : Y × X | T p.2 = p.1} := by
    letI := upgradeStandardBorel Y
    exact (isClosed_eq continuous_fst continuous_snd).measurableSet.preimage
      ((hT.comp measurable_snd).prodMk measurable_fst)
  let S : Set (Y × X) := {p | p.2 ∈ N} ∪ {p | T p.2 = p.1}ᶜ
  have hS : MeasurableSet S := (measurable_snd hN).union heq.compl
  have hS0 : ρ S = 0 := by
    have : (fun x => (T x, x)) ⁻¹' S = N := by
      ext x; simp [S]
    rw [Measure.map_apply hm hS, this, hN0]
  have h1 : ∀ᵐ y ∂ρ.fst, ρ.condKernel y (Prod.mk y ⁻¹' S) = 0 := by
    have h2 : (ρ.fst ⊗ₘ ρ.condKernel) S = 0 := by rw [ρ.disintegrate ρ.condKernel]; exact hS0
    rw [Measure.compProd_apply hS] at h2
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).1 h2
  rw [← hfst]
  filter_upwards [h1] with y hy
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hy
  by_cases hxy : T x = y
  · exact Or.inl (hsub fun hR => hx ⟨hR, hxy⟩)
  · exact Or.inr hxy

theorem ae_map_of_ae_comp (μ : Measure X) [IsFiniteMeasure μ] {T : X → Y} (hT : Measurable T) {Q : Y → Prop}
    (h : ∀ᵐ x ∂μ, Q (T x)) : ∀ᵐ y ∂μ.map T, Q y := by
  obtain ⟨κ, hκ, h1⟩ := ae_fiber μ hT h
  filter_upwards [h1] with y hy
  obtain ⟨x, hx, rfl⟩ := hy.exists
  exact hx

theorem aemeasurable_map_of_comp (μ : Measure X) [IsFiniteMeasure μ] {T : X → Y} (hT : Measurable T)
    {F : Y → Measure Z} (h : AEMeasurable (fun x => F (T x)) μ) : AEMeasurable F (μ.map T) := by
  obtain ⟨κ, hκ, h1⟩ := ae_fiber μ hT h.ae_eq_mk
  refine ⟨fun y => (κ y).bind (h.mk _), (Measure.measurable_bind' h.measurable_mk).comp κ.measurable, ?_⟩
  filter_upwards [h1] with y hy
  have h2 : h.mk (fun x => F (T x)) =ᵐ[κ y] fun _ => F y := by
    filter_upwards [hy] with x hx
    rw [← hx.1, hx.2]
  have h3 : (κ y).bind (h.mk (fun x => F (T x))) = (κ y).bind fun _ => F y := by
    unfold Measure.bind
    rw [Measure.map_congr h2]
  rw [h3, Measure.bind_const, measure_univ, one_smul]

end MoT.N14
