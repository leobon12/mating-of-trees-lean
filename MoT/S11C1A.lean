import QuantumZipper.Proofs.Section5.TVLocal
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# 11.C1, part A: the maximal coupling, with a kernel on one side (no fields)

`μ` is a law on any space `Ω`, `U : Ω → E`; `K` is a kernel from `E`. The coupling has the marginals `μ` and `K ∘ₘ q`, and outside an event of
probability at most the total variation distance of `U_* μ` and `q` the second coordinate is sampled from `K` at `U ω`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.TV (tvDist le_tvDist)
open scoped NNReal ENNReal

namespace MoT.S11C1

variable {E Ω Z : Type} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Z]

/-- **The common part** of two laws `p`, `q`, as a density `f ≤ 1` with respect to `p`. -/
theorem common_part (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    ∃ f : E → ℝ≥0∞, Measurable f ∧ (∀ e, f e ≤ 1) ∧ p.withDensity f ≤ q ∧ ∫⁻ e, (1 - f e) ∂p ≤ tvDist p q := by
  obtain ⟨s, hs, h1, h2⟩ := hahn_decomposition p q
  set m : Measure E := q.restrict s + p.restrict sᶜ with hm
  have mp : m ≤ p := by
    refine Measure.le_iff.2 fun t ht => ?_
    rw [hm, Measure.add_apply, Measure.restrict_apply ht, Measure.restrict_apply ht, ← measure_inter_add_sdiff t hs, sdiff_eq]
    exact add_le_add (h1 _ (ht.inter hs) inter_subset_right) le_rfl
  have mq : m ≤ q := by
    refine Measure.le_iff.2 fun t ht => ?_
    rw [hm, Measure.add_apply, Measure.restrict_apply ht, Measure.restrict_apply ht, ← measure_inter_add_sdiff t hs, sdiff_eq]
    exact add_le_add le_rfl (h2 _ (ht.inter hs.compl) inter_subset_right)
  have hfm : IsFiniteMeasure m := isFiniteMeasure_of_le p mp
  have hd : Measurable fun e => min (m.rnDeriv p e) 1 := (Measure.measurable_rnDeriv m p).min measurable_const
  have e1 : p.withDensity (fun e => min (m.rnDeriv p e) 1) = m := by
    rw [← Measure.withDensity_rnDeriv_eq m p (Measure.absolutelyContinuous_of_le mp)]
    refine withDensity_congr_ae ?_
    rw [Measure.withDensity_rnDeriv_eq m p (Measure.absolutelyContinuous_of_le mp)]
    filter_upwards [Measure.rnDeriv_le_one_of_le mp] with e he
    exact min_eq_left he
  refine ⟨_, hd, fun e => min_le_right _ _, e1.trans_le mq, ?_⟩
  have e2 : ∫⁻ e, min (m.rnDeriv p e) 1 ∂p = m univ := by
    rw [← congrArg (fun ν : Measure E => ν univ) e1]
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [lintegral_sub hd (by rw [e2]; exact measure_ne_top _ _) (Eventually.of_forall fun e => min_le_right _ _), e2, lintegral_const, one_mul]
  refine le_trans ?_ (le_tvDist hs)
  rw [hm, Measure.add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ, ← measure_add_measure_compl hs]
  refine tsub_le_iff_right.2 ?_
  calc p s + p sᶜ ≤ (p s - q s + q s) + p sᶜ := by gcongr; exact le_tsub_add
    _ = _ := by rw [add_assoc]

/-- **Maximal coupling with a kernel.** -/
theorem couple (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → E} (hU : Measurable U) (q : Measure E) [IsProbabilityMeasure q]
    (K : Kernel E Z) [IsMarkovKernel K] {A : Set (E × Z)} (hA : MeasurableSet A) (h : ∀ᵐ e ∂q, K e {z | (e, z) ∉ A} = 0) :
    ∃ Pr : Measure (Ω × Z), Pr.map Prod.fst = μ ∧ Pr.map Prod.snd = q.bind K ∧
      Pr {x | (U x.1, x.2) ∉ A} ≤ tvDist (μ.map U) q := by
  have hp : IsProbabilityMeasure (μ.map U) := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  obtain ⟨f, hf, f1, hfq, hft⟩ := common_part (μ.map U) q
  set m := (μ.map U).withDensity f with hm
  have hfm : IsFiniteMeasure m := isFiniteMeasure_of_le q hfq
  set μ₁ := μ.withDensity (f ∘ U) with hμ₁
  set μ₂ := μ.withDensity (fun ω => 1 - f (U ω)) with hμ₂
  have hg : Measurable fun ω => 1 - f (U ω) := measurable_const.sub (hf.comp hU)
  have hadd : μ₁ + μ₂ = μ := by
    rw [hμ₁, hμ₂, ← withDensity_add_left (hf.comp hU)]
    have : (f ∘ U + fun ω => 1 - f (U ω)) = 1 := funext fun ω => add_tsub_cancel_of_le (f1 _)
    rw [this, withDensity_one]
  have f1' : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ (hadd ▸ Measure.le_add_right le_rfl)
  have f2' : IsFiniteMeasure μ₂ := isFiniteMeasure_of_le μ (hadd ▸ Measure.le_add_left le_rfl)
  have hmap : μ₁.map U = m := by
    ext s hs
    rw [Measure.map_apply hU hs, hμ₁, hm, withDensity_apply _ (hU hs), withDensity_apply _ hs, setLIntegral_map hs hf hU]
    rfl
  set q' := q - m with hq'
  have hqq : m + q' = q := by rw [add_comm]; exact Measure.sub_add_cancel_of_le hfq
  have fq' : IsFiniteMeasure q' := isFiniteMeasure_of_le q (hqq ▸ Measure.le_add_left le_rfl)
  set c := μ₂ univ with hc
  have hcq : q' univ = c := by
    have a1 : μ₁ univ + c = 1 := by rw [hc, ← Measure.add_apply, hadd, measure_univ]
    have a2 : m univ + q' univ = 1 := by rw [← Measure.add_apply, hqq, measure_univ]
    have a3 : m univ = μ₁ univ := by rw [← hmap, Measure.map_apply hU MeasurableSet.univ, preimage_univ]
    rw [a3, ← a1] at a2
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 a2
  have hct : c ≠ ⊤ := measure_ne_top _ _
  have hKq : (K ∘ₘ q') univ = c := by
    rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]; simp [hcq]
  have hz : ∀ {X : Type} [MeasurableSpace X] (ρ : Measure X), ρ univ = c → c⁻¹ • c • ρ = ρ := fun ρ hρ => by
    rcases eq_or_ne c 0 with h0 | h0
    · rw [h0, Measure.measure_univ_eq_zero] at hρ; simp [hρ]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 hct, one_smul]
  refine ⟨μ₁ ⊗ₘ (K.comap U hU) + c⁻¹ • μ₂.prod (K ∘ₘ q'), ?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable]
    have b1 : (μ₁ ⊗ₘ (K.comap U hU)).map Prod.fst = μ₁ := Measure.fst_compProd _ _
    rw [b1, Measure.map_fst_prod, hKq, hz μ₂ rfl, hadd]
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable]
    have b1 : (μ₁ ⊗ₘ (K.comap U hU)).map Prod.snd = K ∘ₘ m := by
      have : (μ₁ ⊗ₘ (K.comap U hU)).map Prod.snd = (K.comap U hU) ∘ₘ μ₁ := Measure.snd_compProd _ _
      rw [this, ← hmap]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe K hs) hU]
      rfl
    rw [b1, Measure.map_snd_prod, hz _ hKq, ← Measure.comp_add, hqq]
  · have hB : MeasurableSet {x : Ω × Z | (U x.1, x.2) ∉ A} := (((hU.comp measurable_fst).prodMk measurable_snd) hA).compl
    rw [Measure.add_apply, Measure.compProd_apply hB]
    have b1 : ∫⁻ ω, (K.comap U hU) ω (Prod.mk ω ⁻¹' {x : Ω × Z | (U x.1, x.2) ∉ A}) ∂μ₁ = 0 := by
      have h' : ∀ᵐ e ∂m, K e {z | (e, z) ∉ A} = 0 := (Measure.absolutelyContinuous_of_le hfq).ae_le h
      rw [← hmap] at h'
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
      exact ae_of_ae_map hU.aemeasurable h'
    rw [b1, zero_add, Measure.smul_apply, smul_eq_mul]
    calc _ ≤ c⁻¹ * (c * c) := by
          gcongr
          refine (measure_mono (subset_univ _)).trans ?_
          rw [← univ_prod_univ, Measure.prod_prod, hKq]
      _ ≤ c := by
          rw [← mul_assoc]; exact mul_le_of_le_one_left zero_le (ENNReal.inv_mul_le_one _)
      _ = ∫⁻ e, (1 - f e) ∂(μ.map U) := by
          rw [hc, hμ₂, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            lintegral_map (f := fun e => 1 - f e) (measurable_const.sub hf) hU]
      _ ≤ _ := hft

end MoT.S11C1
