import MoT.S34J1C
import MoT.GENF

/-!
# 35.J1, part B: Borel maps

* `diskKer`: the laws `For.rootedAt γ l` of the rooted disks are a Markov kernel in `l`;
* `measurable_downPath`: the process of a list is a Borel function of the list;
* `seqLeft`: a left limit as a Borel function of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J1

variable {γ : ℝ}

/-! ## The kernel of the rooted disks -/

/-- The laws of the rooted disks as a kernel in the perimeter. -/
def diskKer (hγ : γ ∈ Ioo 0 2) : Kernel ℝ (For.RDisk γ) where
  toFun := For.rootedAt γ
  measurable' := by
    have := GEN.isProb_diskSeed hγ
    have h1 : Measurable fun q : ℝ × HField => For.RDisk.mk γ (For.resize γ q.1 q.2) :=
      (For.RDisk.measurable_mk γ).comp (S34J1.measurable_resize γ)
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h2 : (fun l => For.rootedAt γ l A) = fun l => For.diskSeed γ (Prod.mk l ⁻¹' ((fun q : ℝ × HField =>
        For.RDisk.mk γ (For.resize γ q.1 q.2)) ⁻¹' A)) := by
      funext l
      have hr : Measurable (For.resize γ l) := (S34J1.measurable_resize γ).comp measurable_prodMk_left
      unfold For.rootedAt
      rw [For.diskAt_eq_resize, Measure.map_map (For.RDisk.measurable_mk γ) hr,
        Measure.map_apply ((For.RDisk.measurable_mk γ).comp hr) hA]
      rfl
    rw [h2]
    exact measurable_measure_prodMk_left (h1 hA)

theorem diskKer_apply (hγ : γ ∈ Ioo 0 2) (l : ℝ) : diskKer hγ l = For.rootedAt γ l := rfl

instance (hγ : γ ∈ Ioo 0 2) : IsMarkovKernel (diskKer hγ) := ⟨fun l => by
  have := GEN.isProb_diskSeed hγ
  have hr : Measurable (For.resize γ l) := (S34J1.measurable_resize γ).comp measurable_prodMk_left
  rw [diskKer_apply]
  unfold For.rootedAt
  rw [For.diskAt_eq_resize]
  have h1 : IsProbabilityMeasure ((For.diskSeed γ).map (For.resize γ l)) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (For.RDisk.measurable_mk γ).aemeasurable).2 h1⟩

/-! ## The process of a list -/

theorem measurable_compPath {𝓓 : Type} [MeasurableSpace 𝓓] (p : ℝ) (t : ℝ≥0) :
    Measurable fun N : Measure (ℝ≥0 × ℝ × 𝓓) => Zip.compPath p N t := by
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => Measurable.stronglyMeasurable ?_).measurable
  refine Measurable.sub_const ?_ _
  have hS : MeasurableSet {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} :=
    (measurableSet_le measurable_fst measurable_const).inter (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
  have hf : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => q.2.1 := measurable_fst.comp measurable_snd
  have e : (fun N : Measure (ℝ≥0 × ℝ × 𝓓) => ∫ q in {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1}, q.2.1 ∂N) =
      fun N => (∫⁻ q, ({q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1}.indicator fun q => ENNReal.ofReal q.2.1) q ∂N).toReal := by
    funext N
    rw [lintegral_indicator hS, integral_eq_lintegral_of_nonneg_ae ?_ hf.aestronglyMeasurable]
    filter_upwards [ae_restrict_mem hS] with q hq
    exact (lt_trans (by positivity) hq.2).le
  rw [e]
  exact (Measure.measurable_lintegral (hf.ennreal_ofReal.indicator hS)).ennreal_toReal

theorem measurable_downPath (γ : ℝ) : Measurable (Sk33.downPath γ) :=
  measurable_pi_iff.2 fun t => (measurable_compPath _ t).neg

/-! ## One side of the code -/

/-- The left limit through the sequence `s - 1/(n+1)`. -/
def seqLeft (x : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := limUnder atTop fun n : ℕ => x (s - ((n : ℝ≥0) + 1)⁻¹)

theorem seqLeft_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {s : ℝ≥0} (hs : 0 < s) : seqLeft x s = Function.leftLim x s := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  refine Tendsto.limUnder_eq ((hx.tendsto_nhdsLT_leftLim s).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
  · have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      simpa only [one_div] using this
    have h2 := (tendsto_const_nhds (x := s)).sub h1
    rwa [tsub_zero] at h2
  · exact Eventually.of_forall fun n => tsub_lt_self hs (by positivity)

theorem measurable_seqLeft (s : ℝ≥0) : Measurable fun x : ℝ≥0 → ℝ => seqLeft x s :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) (x : ℝ≥0 → ℝ) => x (s - ((n : ℝ≥0) + 1)⁻¹))
    fun _ => (measurable_pi_apply _).stronglyMeasurable).measurable

end MoT.S35J1
