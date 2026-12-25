import MoT.Num.N30_CutCounts
import MoT.S04L3G
import MoT.S04B1I
import IGBlueprint.Lib.N72_2FinLegJun
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.N36_2FinTarEnd

/-!
# The driver of the ordinary chord

`chord_law`: the ordinary chord is the chord `crv` of the driver `√K w`, `w` a Brownian motion. `crv_cut`: the continuation at the time `t` is the chord of the
increments of the driver after `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

/-- The driver `√K w`. -/
def scl (K : ℝ) (w : HalfPath) : HalfPath := Real.sqrt K • w

theorem scl_apply (K : ℝ) (w : HalfPath) (t : ℝ≥0) : scl K w t = Real.sqrt K * w t := rfl

theorem measurable_scl (K : ℝ) : Measurable (scl K) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).const_mul _

/-- **The law of the chord by its driver.** -/
theorem chord_law {K : ℝ} (hK : 4 < K) :
    (∀ᵐ w ∂Lev.wiener, scl K w ∈ Dr) ∧ adjLaw K 0 0 = Lev.wiener.map fun w => crv (scl K w) := by
  have hk : 0 < K := by linarith
  have hw := Lib.N36_2Fin.bare_legal
  have h1 := Lib.N72_2Fin.Leg.stage_right hK hw
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hE⟩, -⟩, hXa, hmap⟩ := Lib.N2_6.isStageLaw_stageLaw hk hw.1
  have h2 : ∀ᵐ ω ∂e.law, Zip.Drives (X ω) (X ω).path := by
    rw [← hmap] at h1
    filter_upwards [ae_of_ae_map hXa h1] with ω h
    exact ⟨h.1, h.2.2.2.1, h.2.1, h.2.2.1, rfl⟩
  -- the driver of `X`
  have hc : ∀ ω, ∃ G : HalfPath, ∀ (h : Continuous (X ω).W) (t : ℝ≥0), G t = (Real.sqrt K)⁻¹ * (X ω).W t := fun ω => by
    by_cases h : Continuous (X ω).W
    · exact ⟨⟨fun t => (Real.sqrt K)⁻¹ * (X ω).W t, by fun_prop⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using hc
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hk
  have h3 : ∀ᵐ ω ∂e.law, ∀ t, G ω t = B t ω := by
    filter_upwards [h2, hE.2.2.2.2] with ω h4 h5 t
    have h6 := h5.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by show (t : ℝ≥0∞) < (X ω).life; rw [h4.life]; exact ENNReal.coe_lt_top)
    rw [hG ω h4.cont]
    have h7 : (X ω).W t = Real.sqrt K * B t ω := by
      refine h6.trans ?_
      change Real.sqrt K * B t ω + (∑ i : Fin 0, _) + (∑ i : Fin 0, _) = _
      rw [Fin.sum_univ_zero, Fin.sum_univ_zero, add_zero, add_zero]
    rw [h7, inv_mul_cancel_left₀ hs.ne']
  have hBm : IsPreBrownianReal B e.law := hE.1.1.toIsPreBrownianReal
  have h4 : AEMeasurable G e.law := S04B1.aemeasurable_path _ fun t =>
    (hBm.aemeasurable t).congr (h3.mono fun ω h => (h t).symm)
  have h5 : e.law.map G = Lev.wiener := by
    refine S04L1.ext_of_preBrownian ?_ S04L1.isPreBrownianReal_wiener
    have h6 := hBm.congr fun t => h3.mono fun ω h => (h t).symm
    refine ⟨fun I => ⟨(measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _).aemeasurable, ?_⟩⟩
    have hr : Measurable fun b : HalfPath => I.restrict fun t => b t := measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _
    rw [← (h6.hasLaw I).map_eq, AEMeasurable.map_map_of_aemeasurable hr.aemeasurable h4]
    rfl
  have h6 : ∀ᵐ ω ∂e.law, scl K (G ω) ∈ Dr ∧ crv (scl K (G ω)) = (X ω).path := by
    filter_upwards [h2] with ω h
    have : scl K (G ω) = drW h := by
      ext t; rw [scl_apply, hG ω h.cont, mul_inv_cancel_left₀ hs.ne']; rfl
    rw [this]; exact drW_mem h
  have hD : MeasurableSet {w : HalfPath | scl K w ∈ Dr} := measurable_scl K measurableSet_Dr
  have hm : Measurable fun w : HalfPath => crv (scl K w) := measurable_crv.comp (measurable_scl K)
  refine ⟨?_, ?_⟩
  · rw [← h5]; exact (ae_map_iff h4 hD).2 (h6.mono fun _ h => h.1)
  · rw [Lib.N14_2.zero_pair hk, ← h5, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h4]
    unfold chordal
    have h7 := Lib.PathMeasurable.aemeasurable_path hk hw.1
    rw [← hmap] at h7 ⊢
    rw [AEMeasurable.map_map_of_aemeasurable h7 hXa]
    exact Measure.map_congr (h6.mono fun ω h => h.2.symm)

/-- The cut of the chord of a driver: the chord of the increments. -/
theorem crv_cut {w : HalfPath} (hw : w ∈ Dr) (t : ℝ≥0) : S04L1.incr t w ∈ Dr ∧ (Zip.capOf (crv w)).liftedFuture t = crv (S04L1.incr t w) := by
  have h := drives_crv hw
  have h1 := drives_tail h t
  have h2 := drW_mem h1
  have h3 : drW h1 = S04L1.incr t w := by ext u; rfl
  rw [h3] at h2
  refine ⟨h2.1, ?_⟩
  rw [((Zip.capOf_spec ⟨_, h⟩).unique h t).2.2]
  exact h2.2.symm

end MoT.N30
