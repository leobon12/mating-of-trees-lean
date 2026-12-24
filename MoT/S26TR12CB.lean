import IGBlueprint.Lib.N14_1FinTrcTrfRst
import IGBlueprint.Lib.N14_2Slit
import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N80_4FinChn
import IGBlueprint.Lib.N9_3_OneLaunch
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1

/-!
# 26.Tr12, part CB: weak convergence through a function which is continuous on a set of full measure

`weak_on`: the set `G` need not be measurable, `g` is continuous on `G` only for sequences in `G`; all variables are almost surely in `G`.
`cond_tv`: two conditional laws which are close in total variation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MoT.S26TR12

/-- **Continuous mapping on a set of full measure.** -/
theorem weak_on {E F : Type} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    {G : Set E} {g : E → F} (hg : ContinuousOn g G) {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : ℕ → Measure A} {ν : Measure B}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] {X : ℕ → A → E} {Y : B → E} (hX : ∀ n, AEMeasurable (X n) (μ n)) (hY : AEMeasurable Y ν)
    (hXG : ∀ n, ∀ᵐ a ∂μ n, X n a ∈ G) (hYG : ∀ᵐ b ∂ν, Y b ∈ G)
    (h : ∀ Φ : E →ᵇ ℝ, Tendsto (fun n => ∫ a, Φ (X n a) ∂μ n) atTop (𝓝 (∫ b, Φ (Y b) ∂ν))) (Ψ : F →ᵇ ℝ) :
    Tendsto (fun n => ∫ a, Ψ (g (X n a)) ∂μ n) atTop (𝓝 (∫ b, Ψ (g (Y b)) ∂ν)) := by
  have hne : G.Nonempty := by obtain ⟨b, hb⟩ := hYG.exists; exact ⟨_, hb⟩
  choose X' hX' hXr hXe using fun n => (hX n).exists_ae_eq_range_subset (hXG n) hne
  obtain ⟨Y', hY', hYr, hYe⟩ := hY.exists_ae_eq_range_subset hYG hne
  have hXm : ∀ n a, X' n a ∈ G := fun n a => hXr n ⟨a, rfl⟩
  have hYm : ∀ b, Y' b ∈ G := fun b => hYr ⟨b, rfl⟩
  have mX : ∀ n, Measurable fun a => (⟨X' n a, hXm n a⟩ : G) := fun n => (hX' n).subtype_mk
  have mY : Measurable fun b => (⟨Y' b, hYm b⟩ : G) := hY'.subtype_mk
  let ρn : ℕ → ProbabilityMeasure G := fun n => ⟨(μ n).map fun a => ⟨X' n a, hXm n a⟩, inferInstance⟩
  let ρ : ProbabilityMeasure G := ⟨ν.map fun b => ⟨Y' b, hYm b⟩, inferInstance⟩
  let κn : ℕ → ProbabilityMeasure E := fun n => ⟨(μ n).map (X' n), inferInstance⟩
  let κ : ProbabilityMeasure E := ⟨ν.map Y', inferInstance⟩
  have h1 : Tendsto κn atTop (𝓝 κ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun Φ => ?_
    have e1 : ∀ n, ∫ x, Φ x ∂(κn n : Measure E) = ∫ a, Φ (X n a) ∂μ n := fun n => by
      show ∫ x, Φ x ∂(μ n).map (X' n) = _
      rw [integral_map (hX' n).aemeasurable Φ.continuous.measurable.aestronglyMeasurable]
      exact integral_congr_ae ((hXe n).mono fun a ha => by simp only [ha])
    have e2 : ∫ x, Φ x ∂(κ : Measure E) = ∫ b, Φ (Y b) ∂ν := by
      show ∫ x, Φ x ∂ν.map Y' = _
      rw [integral_map hY'.aemeasurable Φ.continuous.measurable.aestronglyMeasurable]
      exact integral_congr_ae (hYe.mono fun a ha => by simp only [ha])
    simp only [e1, e2]; exact h Φ
  have h2 : Tendsto ρn atTop (𝓝 ρ) := by
    refine tendsto_of_forall_isClosed_limsup_le' fun K hK => ?_
    obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 hK
    have h3 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h1 hC
    have e1 : ∀ n, (ρn n : Measure G) (Subtype.val ⁻¹' C) = (κn n : Measure E) C := fun n => by
      show (μ n).map _ _ = (μ n).map _ _
      rw [Measure.map_apply (mX n) (measurable_subtype_coe hC.measurableSet), Measure.map_apply (hX' n) hC.measurableSet]; rfl
    have e2 : (ρ : Measure G) (Subtype.val ⁻¹' C) = (κ : Measure E) C := by
      show ν.map _ _ = ν.map _ _
      rw [Measure.map_apply mY (measurable_subtype_coe hC.measurableSet), Measure.map_apply hY' hC.measurableSet]; rfl
    simp only [e1, e2]; exact h3
  have hgc : Continuous fun x : G => g x := continuousOn_iff_continuous_domRestrict.1 hg
  have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h2 (Ψ.compContinuous ⟨_, hgc⟩)
  have m3 : Measurable fun x : G => Ψ (g x) := (Ψ.continuous.comp hgc).measurable
  have e1 : ∀ n, ∫ x, Ψ (g (x : G)) ∂(ρn n : Measure G) = ∫ a, Ψ (g (X n a)) ∂μ n := fun n => by
    show ∫ x : G, Ψ (g x) ∂(μ n).map _ = _
    rw [integral_map (mX n).aemeasurable m3.aestronglyMeasurable]
    exact integral_congr_ae ((hXe n).mono fun a ha => by simp only [ha])
  have e2 : ∫ x, Ψ (g (x : G)) ∂(ρ : Measure G) = ∫ b, Ψ (g (Y b)) ∂ν := by
    show ∫ x : G, Ψ (g x) ∂ν.map _ = _
    rw [integral_map mY.aemeasurable m3.aestronglyMeasurable]
    exact integral_congr_ae (hYe.mono fun a ha => by simp only [ha])
  have h5 : Tendsto (fun n => ∫ x, Ψ (g (x : G)) ∂(ρn n : Measure G)) atTop (𝓝 (∫ x, Ψ (g (x : G)) ∂(ρ : Measure G))) := h4
  simpa only [e1, e2] using h5

end MoT.S26TR12
