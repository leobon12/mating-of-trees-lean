import MoT.S32L6CF
import MoT.S32L6CD

/-!
# 32.L6c, part I: the concatenation is `psi` of the coded point measure
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev MoT.Sk31 MoT.POIA

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {B : ℕ → Set (Pt 𝓓)} (hB : ∀ i, MeasurableSet (B i))

/-- The starting time from the coded point measure. -/
theorem start_eq {J : Set ℝ≥0} {r : ℝ≥0 → Rec 𝓓} {n : Measure (Pt 𝓓)}
    (hI : ∀ {u : Pt 𝓓 → ℝ≥0∞}, Measurable u → integ hB n u = ∑' v : J, u (enc (v.1, r v)))
    (hl : ∀ v ∈ J, life (r v).2.2.1 = lifeC (code (r v).2.2.1)) (v : ℝ≥0) : startTime J r v = startC hB n v := by
  have hu : Measurable fun s : Pt 𝓓 => if s.1 < v then (lifeC s.2.2.2.1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      (measurable_coe_nnreal_ennreal.comp (measurable_lifeC.comp (by fun_prop))) measurable_const
  rw [startC, hI hu, startTime, NNReal.tsum_eq_toNNReal_tsum]
  congr 1
  have e1 := tsum_subtype {w | w ∈ J ∧ w < v} fun w => (life (r w).2.2.1 : ℝ≥0∞)
  have e2 := tsum_subtype J fun w => if w < v then (lifeC (code (r w).2.2.1) : ℝ≥0∞) else 0
  refine e1.trans (Eq.trans (tsum_congr fun w => ?_) e2.symm)
  by_cases hw : w ∈ J
  · rw [indicator_of_mem hw]
    by_cases hv : w < v
    · rw [indicator_of_mem (show w ∈ {w | w ∈ J ∧ w < v} from ⟨hw, hv⟩), ite_eq_left hv, hl w hw]
    · rw [indicator_of_notMem (fun h : w ∈ {w | w ∈ J ∧ w < v} => hv h.2), ite_eq_right hv]
  · rw [indicator_of_notMem hw, indicator_of_notMem fun h : w ∈ {w | w ∈ J ∧ w < v} => hw h.1]

/-- One jump inside a record. -/
theorem inner_eq {J : Set ℝ≥0} {r : ℝ≥0 → Rec 𝓓} {n : Measure (Pt 𝓓)} (hs : ∀ v, startTime J r v = startC hB n v) {v : ℝ≥0}
    (h1 : IsCadlag (r v).2.2.1) (hl : life (r v).2.2.1 = lifeC (code (r v).2.2.1)) (k : ℕ) (f : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞) :
    (if enc (v, r v) ∈ ranked k then f (inner hB k n (enc (v, r v))) else 0) =
      if 0 < jump (r v).2.2.1 (rankJump (r v).2.2.1 k) then f (startTime J r v + (life (r v).2.2.1 - rankJump (r v).2.2.1 k),
        jump (r v).2.2.1 (rankJump (r v).2.2.1 k), (r v).2.2.2.2 k, false) else 0 := by
  obtain ⟨a1, a2⟩ := rank_main h1 k
  by_cases hk : HasRank k (code (r v).2.2.1)
  · obtain ⟨a3, a4⟩ := a2 hk
    have e : inner hB k n (enc (v, r v)) = (startTime J r v + (life (r v).2.2.1 - rankJump (r v).2.2.1 k),
        jump (r v).2.2.1 (rankJump (r v).2.2.1 k), (r v).2.2.2.2 k, false) := by
      simp only [inner, enc]
      rw [hs v, a4, a3, hl]
    rw [ite_eq_left (show enc (v, r v) ∈ ranked k from hk), ite_eq_left (a1.1 hk), e]
  · rw [ite_eq_right (show enc (v, r v) ∉ ranked k from hk), ite_eq_right fun h => hk (a1.2 h)]

/-- A double sum over the pairs with a condition. -/
theorem sum_pairs (J : Set ℝ≥0) (c : ℝ≥0 × ℕ → Prop) (g : ℝ≥0 × ℕ → ℝ≥0∞) :
    ∑' x : {x : ℝ≥0 × ℕ // x.1 ∈ J ∧ c x}, g x = ∑' k : ℕ, ∑' v : J, if c (v.1, k) then g (v.1, k) else 0 := by
  have e4 := tsum_subtype {x : ℝ≥0 × ℕ | x.1 ∈ J ∧ c x} g
  refine e4.trans ?_
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  refine Eq.trans (tsum_congr fun v => ?_) (tsum_subtype J fun v => if c (v, k) then g (v, k) else 0).symm
  by_cases hv : v ∈ J
  · rw [indicator_of_mem hv]
    by_cases hc : c (v, k)
    · rw [indicator_of_mem (show (v, k) ∈ {x : ℝ≥0 × ℕ | x.1 ∈ J ∧ c x} from ⟨hv, hc⟩), ite_eq_left hc]
    · rw [indicator_of_notMem (fun h : (v, k) ∈ {x : ℝ≥0 × ℕ | x.1 ∈ J ∧ c x} => hc h.2), ite_eq_right hc]
  · rw [indicator_of_notMem hv, indicator_of_notMem fun h : (v, k) ∈ {x : ℝ≥0 × ℕ | x.1 ∈ J ∧ c x} => hv h.1]

theorem concat_apply (J : Set ℝ≥0) (r : ℝ≥0 → Rec 𝓓) {A : Set (ℝ≥0 × ℝ × 𝓓 × Bool)} (hA : MeasurableSet A) : concatList J r A =
    (∑' v : J, A.indicator (1 : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞)
      (startTime J r v + life (r v).2.2.1, (r v).1 + (r v).2.1, (r v).2.2.2.1, true)) +
    ∑' x : {x : ℝ≥0 × ℕ // x.1 ∈ J ∧ 0 < jump (r x.1).2.2.1 (rankJump (r x.1).2.2.1 x.2)}, A.indicator (1 : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞)
      (startTime J r x.1.1 + (life (r x.1.1).2.2.1 - rankJump (r x.1.1).2.2.1 x.1.2), jump (r x.1.1).2.2.1 (rankJump (r x.1.1).2.2.1 x.1.2),
        (r x.1.1).2.2.2.2 x.1.2, false) := by
  rw [concatList, Measure.add_apply, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  simp only [Measure.dirac_apply' _ hA]

/-- **The concatenation is `psi` of the coded point measure.** -/
theorem concat_eq (hd : Pairwise (Function.onFun Disjoint B)) (hU : ⋃ i, B i = univ) {J : Set ℝ≥0} {r : ℝ≥0 → Rec 𝓓}
    (h1 : ∀ v ∈ J, IsCadlag (r v).2.2.1) (h2 : ∀ v ∈ J, Good (code (r v).2.2.1)) (h3 : ∀ i, (markMeasure J r).map enc (B i) ≠ ⊤) :
    concatList J r = psi hB ((markMeasure J r).map enc) := by
  have hI : ∀ {u : Pt 𝓓 → ℝ≥0∞}, Measurable u → integ hB ((markMeasure J r).map enc) u = ∑' v : J, u (enc (v.1, r v)) := fun hu => by
    rw [integ_eq hB hd hU h3, lintegral_enc hu]
  generalize (markMeasure J r).map enc = n at hI
  have hl : ∀ v ∈ J, life (r v).2.2.1 = lifeC (code (r v).2.2.1) := fun v hv => life_eq (h1 v hv) (h2 v hv)
  have hs := start_eq hB hI hl
  have m1 : Measurable (last hB n) := (measurable_last hB).comp measurable_prodMk_left
  have m2 : ∀ k, Measurable (inner hB k n) := fun k => (measurable_inner hB k).comp measurable_prodMk_left
  ext A hA
  have hA1 : Measurable (A.indicator (1 : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞)) := measurable_one.indicator hA
  have hI1 := hI (u := fun s => A.indicator 1 (last hB n s)) (hA1.comp m1)
  have hI2 : ∀ k, _ := fun k => hI (u := fun s => if s ∈ ranked k then A.indicator 1 (inner hB k n s) else 0)
    (Measurable.ite (measurableSet_ranked k) (hA1.comp (m2 k)) measurable_const)
  rw [psi_apply hB _ hA, concat_apply J r hA, hI1]
  simp only [hI2]
  congr 1
  · refine tsum_congr fun v => ?_
    rw [hs, hl v v.2]
    rfl
  · rw [sum_pairs J (fun x => 0 < jump (r x.1).2.2.1 (rankJump (r x.1).2.2.1 x.2)) fun x => A.indicator (1 : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞)
      (startTime J r x.1 + (life (r x.1).2.2.1 - rankJump (r x.1).2.2.1 x.2), jump (r x.1).2.2.1 (rankJump (r x.1).2.2.1 x.2),
        (r x.1).2.2.2.2 x.2, false)]
    exact tsum_congr fun k => tsum_congr fun v => (inner_eq hB hs (h1 v v.2) (hl v v.2) k _).symm

end MoT.S32L6C
