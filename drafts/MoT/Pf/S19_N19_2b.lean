import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fillings which are independent where they are used

A family `b i` of variables is indexed by slots, and the data `X` say which slots are occupied. If each new slot is filled
independently of the data and of the other fillings, with the law `μ`, then, after the empty slots are filled with fresh
variables, the family is independent of the data with law `μ` in each slot.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace MoT.Pf.S19_N19_2

variable {Ω V Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y]

/-- One slot at a time gives all the slots. -/
theorem rect_of_step (P : Measure Ω) (μ : Measure Y) (X : Ω → V) (O : V → ι → Prop) (b : ι → Ω → Y)
    (step : ∀ (S : Finset ι) (i : ι), i ∉ S → ∀ (A : Set V) (B : ι → Set Y), MeasurableSet A → (∀ j, MeasurableSet (B j)) →
      P {x | X x ∈ A ∧ (∀ j ∈ insert i S, O (X x) j) ∧ ∀ j ∈ insert i S, b j x ∈ B j} =
        P {x | X x ∈ A ∧ (∀ j ∈ insert i S, O (X x) j) ∧ ∀ j ∈ S, b j x ∈ B j} * μ (B i))
    (S : Finset ι) (A : Set V) (B : ι → Set Y) (hA : MeasurableSet A) (hO : ∀ i, MeasurableSet {v | O v i})
    (hB : ∀ j, MeasurableSet (B j)) :
    P {x | X x ∈ A ∧ (∀ j ∈ S, O (X x) j) ∧ ∀ j ∈ S, b j x ∈ B j} =
      P {x | X x ∈ A ∧ ∀ j ∈ S, O (X x) j} * ∏ j ∈ S, μ (B j) := by
  induction S using Finset.induction_on generalizing A with
  | empty => simp
  | insert i S hi ih =>
    rw [step S i hi A B hA hB, Finset.prod_insert hi]
    have hA' : MeasurableSet (A ∩ {v | O v i}) := hA.inter (hO i)
    have e1 : {x | X x ∈ A ∧ (∀ j ∈ insert i S, O (X x) j) ∧ ∀ j ∈ S, b j x ∈ B j} =
        {x | X x ∈ A ∩ {v | O v i} ∧ (∀ j ∈ S, O (X x) j) ∧ ∀ j ∈ S, b j x ∈ B j} := by
      ext x; simp [and_assoc]
    have e2 : {x | X x ∈ A ∩ {v | O v i} ∧ ∀ j ∈ S, O (X x) j} = {x | X x ∈ A ∧ ∀ j ∈ insert i S, O (X x) j} := by
      ext x; simp [and_assoc]
    rw [e1, ih _ hA', e2, mul_assoc, mul_comm (∏ j ∈ S, μ (B j))]

/-- The fillings, with fresh variables in the empty slots. -/
def padded (X : Ω → V) (O : V → ι → Prop) (b : ι → Ω → Y) (q : Ω × (ι → Y)) (i : ι) : Y :=
  if O (X q.1) i then b i q.1 else q.2 i

theorem measurable_padded {X : Ω → V} (hX : Measurable X) {O : V → ι → Prop} (hO : ∀ i, MeasurableSet {v | O v i})
    {b : ι → Ω → Y} (hb : ∀ i, Measurable (b i)) : Measurable (padded X O b) :=
  measurable_pi_iff.2 fun i => Measurable.ite ((hX.comp measurable_fst) (hO i)) ((hb i).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)

/-- **The padded family is independent of the data, with law `μ` in each slot.** -/
theorem map_padded (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Y) [IsProbabilityMeasure μ] (X : Ω → V)
    (hX : Measurable X) (O : V → ι → Prop) (hO : ∀ i, MeasurableSet {v | O v i}) (b : ι → Ω → Y) (hb : ∀ i, Measurable (b i))
    (rect : ∀ (S : Finset ι) (A : Set V) (B : ι → Set Y), MeasurableSet A → (∀ j, MeasurableSet (B j)) →
      P {x | X x ∈ A ∧ (∀ j ∈ S, O (X x) j) ∧ ∀ j ∈ S, b j x ∈ B j} =
        P {x | X x ∈ A ∧ ∀ j ∈ S, O (X x) j} * ∏ j ∈ S, μ (B j)) :
    (P.prod (Measure.infinitePi fun _ : ι => μ)).map (fun q => (X q.1, padded X O b q)) =
      (P.map X).prod (Measure.infinitePi fun _ : ι => μ) := by
  set ν := Measure.infinitePi fun _ : ι => μ with hν
  have hm : Measurable fun q : Ω × (ι → Y) => (X q.1, padded X O b q) :=
    (hX.comp measurable_fst).prodMk (measurable_padded hX hO hb)
  have key : ∀ A : Set V, MeasurableSet A → ∀ (S : Finset ι) (B : ι → Set Y), (∀ j, MeasurableSet (B j)) →
      (P.prod ν) {q | X q.1 ∈ A ∧ ∀ j ∈ S, padded X O b q j ∈ B j} = P (X ⁻¹' A) * ∏ j ∈ S, μ (B j) := by
    intro A hA S B hB
    -- cut by the set of occupied slots among `S`
    let E : Finset ι → Set Ω := fun T => X ⁻¹' A ∩ {x | ∀ j ∈ S, O (X x) j ↔ j ∈ T}
    have hE : ∀ T, MeasurableSet (E T) := by
      intro T
      have e : {x | ∀ j ∈ S, O (X x) j ↔ j ∈ T} = ⋂ j ∈ S, {x | O (X x) j ↔ j ∈ T} := by ext x; simp
      refine (hX hA).inter (e ▸ S.measurableSet_biInter fun j _ => ?_)
      by_cases hj : j ∈ T
      · simp only [hj, iff_true]; exact hX (hO j)
      · simp only [hj, iff_false]; exact (hX (hO j)).compl
    have hdisj : (S.powerset : Set (Finset ι)).PairwiseDisjoint E := by
      intro T hT T' hT' hne
      refine disjoint_left.2 fun x h h' => hne ?_
      ext j
      rw [Finset.coe_powerset, mem_preimage, mem_powerset_iff, Finset.coe_subset] at hT hT'
      exact ⟨fun hj => (h'.2 j (hT hj)).1 ((h.2 j (hT hj)).2 hj), fun hj => (h.2 j (hT' hj)).1 ((h'.2 j (hT' hj)).2 hj)⟩
    have hcover : (⋃ T ∈ S.powerset, E T) = X ⁻¹' A := by
      ext x
      simp only [mem_iUnion, Finset.mem_powerset, exists_prop]
      refine ⟨fun ⟨_, _, h⟩ => h.1, fun h => ⟨S.filter fun j => O (X x) j, Finset.filter_subset _ _, h, fun j hj => ?_⟩⟩
      simp [hj]
    let F : Finset ι → Set (Ω × (ι → Y)) := fun T =>
      (E T ∩ {x | ∀ j ∈ T, b j x ∈ B j}) ×ˢ ((S \ T : Finset ι) : Set ι).pi B
    have hFm : ∀ T, MeasurableSet (F T) := by
      intro T
      have e : {x | ∀ j ∈ T, b j x ∈ B j} = ⋂ j ∈ T, b j ⁻¹' B j := by ext x; simp
      exact ((hE T).inter (e ▸ T.measurableSet_biInter fun j _ => hb j (hB j))).prod
        (MeasurableSet.pi (S \ T).countable_toSet fun j _ => hB j)
    have hsplit : {q : Ω × (ι → Y) | X q.1 ∈ A ∧ ∀ j ∈ S, padded X O b q j ∈ B j} = ⋃ T ∈ S.powerset, F T := by
      ext q
      simp only [mem_iUnion, Finset.mem_powerset, exists_prop, F, mem_prod, mem_inter_iff, Finset.coe_sdiff, Set.mem_pi,
        mem_diff, Finset.mem_coe, mem_setOf_eq, and_imp]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨S.filter fun j => O (X q.1) j, Finset.filter_subset _ _, ⟨⟨h1, fun j hj => by simp [hj]⟩, fun j hj => ?_⟩,
          fun j hj hj' => ?_⟩
        · obtain ⟨hjS, hjO⟩ := Finset.mem_filter.1 hj
          simpa [padded, hjO] using h2 j hjS
        · have hjO : ¬ O (X q.1) j := fun h => hj' (Finset.mem_filter.2 ⟨hj, h⟩)
          simpa [padded, hjO] using h2 j hj
      · rintro ⟨T, hT, ⟨⟨h1, h3⟩, h4⟩, h5⟩
        refine ⟨h1, fun j hj => ?_⟩
        by_cases hjT : j ∈ T
        · simpa [padded, (h3 j hj).2 hjT] using h4 j hjT
        · have hjO : ¬ O (X q.1) j := fun h => hjT ((h3 j hj).1 h)
          simpa [padded, hjO] using h5 j hj hjT
    have hFd : (S.powerset : Set (Finset ι)).PairwiseDisjoint F := by
      intro T hT T' hT' hne
      refine disjoint_left.2 fun q h h' => ?_
      exact disjoint_left.1 (hdisj hT hT' hne) h.1.1 h'.1.1
    have hval : ∀ T ∈ S.powerset, (P.prod ν) (F T) = P (E T) * ∏ j ∈ S, μ (B j) := by
      intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.1 hT
      have h1 : E T ∩ {x | ∀ j ∈ T, b j x ∈ B j} =
          {x | X x ∈ A ∩ {v | ∀ j ∈ S, O v j ↔ j ∈ T} ∧ (∀ j ∈ T, O (X x) j) ∧ ∀ j ∈ T, b j x ∈ B j} := by
        ext x
        simp only [E, mem_inter_iff, mem_preimage, mem_setOf_eq, and_assoc]
        exact ⟨fun ⟨a, c, d⟩ => ⟨a, c, fun j hj => (c j (hTS hj)).2 hj, d⟩, fun ⟨a, c, _, d⟩ => ⟨a, c, d⟩⟩
      have h2 : {x | X x ∈ A ∩ {v | ∀ j ∈ S, O v j ↔ j ∈ T} ∧ ∀ j ∈ T, O (X x) j} = E T := by
        ext x
        simp only [E, mem_inter_iff, mem_preimage, mem_setOf_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => (h.2 j (hTS hj)).2 hj⟩⟩
      have hV : MeasurableSet (A ∩ {v | ∀ j ∈ S, O v j ↔ j ∈ T}) := by
        have e : {v | ∀ j ∈ S, O v j ↔ j ∈ T} = ⋂ j ∈ S, {v | O v j ↔ j ∈ T} := by ext v; simp
        refine hA.inter (e ▸ S.measurableSet_biInter fun j _ => ?_)
        by_cases hj : j ∈ T
        · simp only [hj, iff_true]; exact hO j
        · simp only [hj, iff_false]; exact (hO j).compl
      simp only [F]
      rw [Measure.prod_prod, h1, rect T _ B hV hB, h2, hν,
        Measure.infinitePi_pi (μ := fun _ : ι => μ) (s := S \ T) (t := B) (fun j _ => hB j), mul_assoc,
        mul_comm (∏ j ∈ T, μ (B j)), Finset.prod_sdiff hTS]
    rw [hsplit, measure_biUnion_finset hFd fun T _ => hFm T, Finset.sum_congr rfl hval, ← Finset.sum_mul,
      ← measure_biUnion_finset hdisj fun T _ => hE T, hcover]
  refine (Measure.prod_eq (μ := P.map X) (ν := ν) fun A T hA hT => ?_).symm
  set lhs := (P.prod ν).map fun q => (X q.1, padded X O b q) with hlhs
  have happ : ∀ T : Set (ι → Y), MeasurableSet T → (lhs.restrict (A ×ˢ univ)).map Prod.snd T = lhs (A ×ˢ T) := by
    intro T hT
    rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)]
    congr 1
    ext q; simp [and_comm]
  have hbox : ∀ (S : Finset ι) (B : ι → Set Y), (∀ j, MeasurableSet (B j)) →
      lhs (A ×ˢ (S : Set ι).pi B) = P (X ⁻¹' A) * ∏ j ∈ S, μ (B j) := by
    intro S B hB
    rw [hlhs, Measure.map_apply hm (hA.prod (MeasurableSet.pi S.countable_toSet fun j _ => hB j))]
    exact key A hA S B hB
  have huniv : lhs (A ×ˢ univ) = P (X ⁻¹' A) := by
    have := hbox ∅ (fun _ => univ) fun _ => .univ
    simpa using this
  have : (lhs.restrict (A ×ˢ univ)).map Prod.snd = P (X ⁻¹' A) • ν := by
    rcases eq_or_ne (P (X ⁻¹' A)) 0 with h0 | h0
    · rw [h0, zero_smul, ← Measure.measure_univ_eq_zero, happ _ .univ, huniv, h0]
    have htop : P (X ⁻¹' A) ≠ ∞ := measure_ne_top _ _
    have e : (P (X ⁻¹' A))⁻¹ • (lhs.restrict (A ×ˢ univ)).map Prod.snd = ν := by
      refine Measure.eq_infinitePi _ fun S B hB => ?_
      rw [Measure.smul_apply, happ _ (MeasurableSet.pi S.countable_toSet fun j _ => hB j), hbox S B hB, smul_eq_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    rw [← e, smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
  rw [← happ T hT, this, Measure.smul_apply, Measure.map_apply hX hA, smul_eq_mul]

end MoT.Pf.S19_N19_2
