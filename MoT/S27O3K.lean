import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S17CutData
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# 27.O3, part K: two samples with the same code

`exists_couple`: if `f` under `μ` and `g` under `ν` have the same law, there is a joint law of the two samples with `f = g` almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S27O3

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [StandardBorelSpace B] [StandardBorelSpace C]

theorem exists_couple {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : A → C} {g : B → C}
    (h : IdentDistrib f g μ ν) : ∃ ρ : Measure (A × B), ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν ∧ ∀ᵐ x ∂ρ, f x.1 = g x.2 := by
  have : Nonempty B := nonempty_of_isProbabilityMeasure ν
  obtain ⟨f', hf', ef⟩ := h.aemeasurable_fst
  obtain ⟨g', hg', eg⟩ := h.aemeasurable_snd
  have hlaw : μ.map f' = ν.map g' := by rw [← Measure.map_congr ef, ← Measure.map_congr eg]; exact h.map_eq
  let κ : Kernel C B := condDistrib id g' ν
  have h1 : (ν.map g') ⊗ₘ κ = ν.map fun b => (g' b, b) := compProd_map_condDistrib hg'.aemeasurable aemeasurable_id
  let ρ : Measure (A × B) := μ ⊗ₘ (κ.comap f' hf')
  have hF : Measurable fun x : A × B => (f' x.1, x.2) := (hf'.comp measurable_fst).prodMk measurable_snd
  have hH : Measurable fun b => (g' b, b) := hg'.prodMk measurable_id
  have h2 : ρ.map (fun x => (f' x.1, x.2)) = ν.map fun b => (g' b, b) := by
    rw [← h1, ← hlaw]
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply hF (hs.prod ht),
      Measure.compProd_apply_prod hs ht, setLIntegral_map hs (κ.measurable_coe ht) hf']
    exact Measure.compProd_apply_prod (hf' hs) ht
  have e1 : ρ.map Prod.fst = μ := Measure.fst_compProd _ _
  have e2 : ρ.map Prod.snd = ν := by
    have h3 := congrArg (Measure.map Prod.snd) h2
    rw [Measure.map_map measurable_snd hF, Measure.map_map measurable_snd hH] at h3
    exact h3.trans Measure.map_id
  refine ⟨ρ, e1, e2, ?_⟩
  have h4 : ∀ᵐ x ∂ρ, f' x.1 = g' x.2 := by
    have hm : MeasurableSet {y : C × B | y.1 = g' y.2} := measurableSet_eq_fun measurable_fst (hg'.comp measurable_snd)
    have h5 : ∀ᵐ y ∂ρ.map (fun x => (f' x.1, x.2)), y.1 = g' y.2 := by
      rw [h2]
      exact (ae_map_iff hH.aemeasurable hm).2 (.of_forall fun _ => rfl)
    exact ae_of_ae_map hF.aemeasurable h5
  have h5 : ∀ᵐ x ∂ρ, f x.1 = f' x.1 := ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (by rw [e1]; exact ef)
  have h6 : ∀ᵐ x ∂ρ, g x.2 = g' x.2 := ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (by rw [e2]; exact eg)
  filter_upwards [h4, h5, h6] with x a b c
  rw [b, c, a]

/-- **Laws through codes.** If equal codes give equal values, the values have the same law. -/
theorem law_of_code {V : Type*} [MeasurableSpace V] {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → C} {g : B → C} (h : IdentDistrib f g μ ν) {S : A → V} {T : B → V} (hS : AEMeasurable S μ) (hT : AEMeasurable T ν)
    {G : A → Prop} {G' : B → Prop} (hG : ∀ᵐ a ∂μ, G a) (hG' : ∀ᵐ b ∂ν, G' b) (H : ∀ a b, G a → G' b → f a = g b → S a = T b) :
    IdentDistrib S T μ ν := by
  obtain ⟨ρ, rfl, rfl, h3⟩ := exists_couple h
  refine ⟨hS, hT, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hS measurable_fst.aemeasurable, AEMeasurable.map_map_of_aemeasurable hT measurable_snd.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [h3, ae_of_ae_map measurable_fst.aemeasurable hG, ae_of_ae_map measurable_snd.aemeasurable hG'] with x a b c
  exact H _ _ b c a

end MoT.S27O3
