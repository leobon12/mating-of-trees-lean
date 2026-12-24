import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.Pf.S27_F1b

/-!
# 33.M1, part B: null sets of times, and the process after a fixed time

* `leb_null`, `leb_countable`, `ae_after`: null sets of the measure `leb` on `[0,∞)`.
* `shift_stable`: the increments after a fixed time are again a stable process.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.S33M1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

instance : SFinite leb := by unfold leb; infer_instance

theorem leb_null {N : Set ℝ} (h : volume N = 0) : leb ((fun t : ℝ≥0 => (t : ℝ)) ⁻¹' N) = 0 := by
  have hm := measurableSet_toMeasurable volume N
  have h1 : leb ((fun t : ℝ≥0 => (t : ℝ)) ⁻¹' toMeasurable volume N) = 0 := by
    rw [MoT.Pf.S27_F1.leb_apply (show MeasurableSet ((fun t : ℝ≥0 => (t : ℝ)) ⁻¹' toMeasurable volume N) from measurable_subtype_coe hm)]
    refine measure_mono_null ?_ ((measure_toMeasurable N).trans h)
    rintro y ⟨h1, h2⟩
    have h3 : ((Real.toNNReal y : ℝ≥0) : ℝ) ∈ toMeasurable volume N := h1
    rwa [Real.coe_toNNReal _ h2] at h3
  exact measure_mono_null (preimage_mono (subset_toMeasurable _ _)) h1

theorem leb_countable {S : Set ℝ≥0} (h : S.Countable) : leb S = 0 := by
  refine measure_mono_null (fun t ht => ?_) (leb_null ((h.image fun t : ℝ≥0 => (t : ℝ)).measure_zero volume))
  exact mem_image_of_mem _ ht

/-- A property of almost every positive real, read after the time `q`. -/
theorem ae_after {R : ℝ → Prop} (h : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), R u) (q : ℝ≥0) :
    ∀ᵐ t ∂leb, q < t → R ((t : ℝ) - q) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at h
  have h2 : ∀ᵐ y : ℝ, y - q ∈ Ioi (0 : ℝ) → R (y - q) :=
    (measurePreserving_sub_right volume (q : ℝ)).quasiMeasurePreserving.ae h
  have h3 := leb_null (ae_iff.1 h2)
  refine ae_iff.2 (measure_mono_null (fun t ht => ?_) h3)
  simp only [mem_ofPred_eq, mem_preimage, Classical.not_imp] at ht ⊢
  exact ⟨sub_pos.2 (NNReal.coe_lt_coe.2 ht.1), ht.2⟩

theorem cadlag_shift {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (q : ℝ≥0) (c : ℝ) : IsCadlag fun u => x (q + u) - c := by
  have hcont : Continuous fun u : ℝ≥0 => q + u := by fun_prop
  refine ⟨fun u => ?_, fun u => ?_⟩
  · refine (ContinuousWithinAt.comp (t := Ioi (q + u)) (hx.isRightContinuous (q + u)) hcont.continuousWithinAt ?_).sub continuousWithinAt_const
    exact fun v hv => add_lt_add_right (show u < v from hv) q
  · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (q + u)
    refine ⟨l - c, (hl.comp ?_).sub_const c⟩
    refine tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact add_lt_add_right (show v < u from hv) q

omit [IsProbabilityMeasure P] in
/-- The increments after the fixed time `q`. -/
theorem shift_stable (hX : IsPosStable p 1 X P) (q : ℝ≥0) : IsPosStable p 1 (fun u ω => X (q + u) ω - X q ω) P := by
  have hst : ∀ u, IdentDistrib (fun ω => X (q + u) ω - X q ω) (X u) P P := fun u => by
    have := hX.stat q (q + u) le_self_add
    rwa [add_tsub_cancel_left] at this
  refine ⟨⟨fun t => (hX.meas _).sub (hX.meas _), ?_, ?_, ?_, ?_⟩, fun t l hl => ?_⟩
  · exact ae_of_all _ fun ω => by simp
  · intro n t ht
    have := hX.indep n (fun i => q + t i) fun i j hij => add_le_add_right (ht hij) q
    convert this using 3
    ring
  · intro s t hst'
    have h1 := hX.stat (q + s) (q + t) (add_le_add_right hst' q)
    rw [add_tsub_add_eq_tsub_left] at h1
    have h2 := h1.trans (hst (t - s)).symm
    convert h2 using 2
    ring
  · filter_upwards [hX.cadlag] with ω hω
    exact cadlag_shift hω q (X q ω)
  · rw [← hX.laplace t l hl]
    exact ((hst t).comp (u := fun y : ℝ => Real.exp (-l * y)) (by fun_prop)).integral_eq

end MoT.S33M1
