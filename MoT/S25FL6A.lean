import IGBlueprint.S48Reverse

/-!
# 25.Fl6 in the half-plane: prescribed points are visited once

Text `38-flats` 131-153. A prescribed point lies in a dense list, and `denseVisits` of this list contains its single visit (`n48_5` for the
paired filling, `n49_2` for the rooted one). The pairs (curve, point visited once) form a Borel set, so Tonelli gives almost every point of a
measure fixed before the filling. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL6

section Borel

open IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_5CompactObservation
attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

/-- The pairs (curve, point) with a visit of the point in a fixed compact set of times are a Borel set. -/
theorem meas_hits {K : Set ℝ} (hK : IsCompact K) : MeasurableSet {x : Curve × ℂ | ∃ t ∈ K, x.1.run t = pt x.2} := by
  have hp : Measurable fun x : Curve × ℂ => pt x.2 := OnePoint.continuous_coe.measurable.comp measurable_snd
  have h := measurableSet_exists_le_compact hK (f := fun (x : Curve × ℂ) (t : ℝ) => dist (x.1.run t) (pt x.2))
    (fun x => ((N17_2Window.continuous_run x.1).dist continuous_const).continuousOn)
    (fun t _ => ((N1_1.measurable_run t).comp measurable_fst).dist hp) (r := fun _ => 0) measurable_const
  simpa only [dist_le_zero] using h

end Borel

theorem once_iff (c : Curve) (p : Sph) : (∃! t, t ∈ c.times p) ↔ c.visits p = 1 := by
  rw [Curve.visits, encard_eq_one]
  constructor
  · rintro ⟨t, h1, h2⟩
    exact ⟨t, Subset.antisymm (fun s hs => h2 s hs) (singleton_subset_iff.2 h1)⟩
  · rintro ⟨t, h⟩
    exact ⟨t, h ▸ mem_singleton t, fun s hs => by rwa [h] at hs⟩

/-- The pairs (curve, point visited once) are a Borel set. -/
theorem meas_once : MeasurableSet {x : Curve × ℂ | ∃! t, t ∈ x.1.times (pt x.2)} := by
  have e : {x : Curve × ℂ | ∃! t, t ∈ x.1.times (pt x.2)} = {x | ∃ t ∈ Icc (0 : ℝ) 1, x.1.run t = pt x.2} ∩
      ⋂ p : ℚ, ⋂ q : ℚ, ⋂ _ : 0 ≤ (p : ℝ) ∧ (p : ℝ) < q ∧ (q : ℝ) ≤ 1,
        ({x : Curve × ℂ | ∃ s ∈ Icc 0 (p : ℝ), x.1.run s = pt x.2} ∩ {x | ∃ t ∈ Icc (q : ℝ) 1, x.1.run t = pt x.2})ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    rw [once_iff, Lib.N15_3R.visits_eq_one_iff]
    exact and_congr Iff.rfl ⟨fun h p q hp => h p q hp.1 hp.2.1 hp.2.2, fun h p q h1 h2 h3 => h p q ⟨h1, h2, h3⟩⟩
  rw [e]
  exact (meas_hits isCompact_Icc).inter (MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    ((meas_hits isCompact_Icc).inter (meas_hits isCompact_Icc)).compl)

/-- A graph which visits each dense list once visits each prescribed point once. -/
theorem once_point {J : Measure HField} {G : HGraph} (h : ∀ z, inHalf z → ∀ᵐ g ∂J, (G g).denseVisits z) {w : ℂ} (hw : w ∈ H) :
    ∀ᵐ g ∂J, ∃! t, t ∈ (G g).times (pt w) := by
  obtain ⟨z, hz, i, rfl⟩ := Lib.N49_2Fin.exists_inHalf_mem hw
  filter_upwards [h z hz] with g hg using hg.1 i

/-- Tonelli: so it is for almost every point of a finite measure on the open half-plane. -/
theorem once_measure {J : Measure HField} [SFinite J] {G : HGraph} (hG : Measurable G)
    (h : ∀ w ∈ H, ∀ᵐ g ∂J, ∃! t, t ∈ (G g).times (pt w)) (m : Measure ℂ) [IsFiniteMeasure m] (hm : m Hᶜ = 0) :
    ∀ᵐ g ∂J, ∀ᵐ w ∂m, ∃! t, t ∈ (G g).times (pt w) := by
  have hS : MeasurableSet {x : HField × ℂ | ∃! t, t ∈ (G x.1).times (pt x.2)} :=
    meas_once.preimage ((hG.comp measurable_fst).prodMk measurable_snd)
  refine (Measure.ae_ae_comm (p := fun g w => ∃! t, t ∈ (G g).times (pt w)) hS).2 ?_
  have : ∀ᵐ w ∂m, w ∈ H := hm
  filter_upwards [this] with w hw using h w hw

theorem sfinite_root {K : ℝ} (s : Side) (hK : narrow K) : SFinite (s.rootLaw K) := by
  have h := ((n49_2 K s hK).2.1.2.2.2.2.2.2.1 0).1
  have : IsProbabilityMeasure ((s.rootWord K).field K) := Lib.N15_8Fin.isProb_field _ _
  have h1 : IsProbabilityMeasure ((s.rootLaw K).map (rootSigned K 0)) := by rw [h.2]; infer_instance
  have h2 : s.rootLaw K univ = 1 := by
    rw [← h1.measure_univ, Measure.map_apply_of_aemeasurable h.1 MeasurableSet.univ, preimage_univ]
  have : IsProbabilityMeasure (s.rootLaw K) := ⟨h2⟩
  infer_instance

theorem n25_Fl6 (K : ℝ) (hK : narrow K) :
    (∀ w ∈ H, ∀ᵐ g ∂(criticalPair K).field K, ∃! t, t ∈ (pairedFill K g).times (pt w)) ∧
    (∀ s : Side, ∀ w ∈ H, ∀ᵐ g ∂s.rootLaw K, ∃! t, t ∈ (rootFill K s g).times (pt w)) ∧
    ∀ m : Measure ℂ, IsFiniteMeasure m → m Hᶜ = 0 →
      (∀ᵐ g ∂(criticalPair K).field K, ∀ᵐ w ∂m, ∃! t, t ∈ (pairedFill K g).times (pt w)) ∧
      ∀ s : Side, ∀ᵐ g ∂s.rootLaw K, ∀ᵐ w ∂m, ∃! t, t ∈ (rootFill K s g).times (pt w) := by
  have hF : FillingGraph K (criticalPair K) (pairedFill K) := (n48_5 K hK).2.1.1.1
  have hR := fun s => (n49_2 K s hK).2.1
  have h1 : ∀ w ∈ H, ∀ᵐ g ∂(criticalPair K).field K, ∃! t, t ∈ (pairedFill K g).times (pt w) := fun w => once_point hF.2.2.2.2
  have h2 : ∀ s : Side, ∀ w ∈ H, ∀ᵐ g ∂s.rootLaw K, ∃! t, t ∈ (rootFill K s g).times (pt w) :=
    fun s w => once_point (hR s).2.2.2.2.2.1
  refine ⟨h1, h2, fun m hm h0 => ⟨?_, fun s => ?_⟩⟩
  · have : IsProbabilityMeasure ((criticalPair K).field K) := Lib.N15_8Fin.isProb_field _ _
    exact once_measure hF.1 h1 m h0
  · have := sfinite_root s hK
    exact once_measure (hR s).1 (h2 s) m h0

end MoT.S25FL6
