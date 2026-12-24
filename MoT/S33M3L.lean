import MoT.S32LMF
import MoT.Pf.S27_F1

/-!
# 33.M3, part L: marks which are measurable in the time and the sample point

`Lev.CondIndepMarks` says nothing on the measurability of the marks; 27.F3 asks for it. The marks at the jumps have such a version.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.Sec27

/-- Every jump is in the enumeration of 27.F1. -/
theorem exists_tm {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ≥0} (hr : r ∈ jumps x) : ∃ q : ℕ × ℕ, r = tm (lev q.1) q.2 x := by
  have hA : MeasurableSet (({r} : Set ℝ≥0) ×ˢ (univ : Set ℝ)) := (measurableSet_singleton r).prod .univ
  have h1 : Psi x ({r} ×ˢ univ) ≠ 0 := by
    rw [Psi_eq hx, markMeasure, Measure.sum_apply _ hA]
    intro h0
    have := ENNReal.tsum_eq_zero.1 h0 ⟨r, hr⟩
    rw [Measure.dirac_apply' _ hA, indicator_of_mem (by simp)] at this
    exact one_ne_zero this
  rw [Psi_apply x hA] at h1
  by_contra hne
  push Not at hne
  refine h1 (ENNReal.tsum_eq_zero.2 fun q => ?_)
  by_cases hq : x ∈ {x | q ∈ idx x}
  · rw [indicator_of_mem hq, indicator_of_notMem]
    exact fun h => hne q h.1.symm
  · rw [indicator_of_notMem hq]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

/-- **A measurable version of the marks.** -/
theorem exists_marks (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r))) :
    ∃ D' : ℝ≥0 → Ω → 𝓓, HasMarks K X D' P ∧ ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), D' r ω = D r ω := by
  obtain ⟨Y, hYm, hXY⟩ := exists_modification hX.meas hX.cadlag
  have hYp : Measurable (path Y) := measurable_pi_iff.2 hYm
  have htot : ∀ᵐ ω ∂P, ∀ j, IsCadlag (path X ω) ∧ total (lev j) (path X ω) = ⊤ := ae_all_iff.2 fun j => ae_total hp hX (lev_pos j)
  let e : ℕ → ℕ × ℕ := Nat.unpair
  have hJ : ∀ᵐ ω ∂P, ∀ n, tm (lev (e n).1) (e n).2 (path X ω) ∈ jumps (path X ω) := by
    filter_upwards [htot] with ω h n
    obtain ⟨r, -, h2, -, h4⟩ := exists_nth (h 0).1 (lev_pos (e n).1) (show (((e n).2 + 1 : ℕ) : ℕ∞) ≤ total (lev (e n).1) (path X ω) by
      rw [(h _).2]; exact le_top)
    rw [h4]
    exact (lev_pos _).trans h2
  have hM : ∀ n, AEMeasurable (fun ω => D (tm (lev (e n).1) (e n).2 (path X ω)) ω) P := fun n =>
    S32LM.aem_mark hD (fun t ω => inferInstance) ((measurable_tm _ _).comp (comap_measurable (path X))) (hJ.mono fun ω h => h n)
  let V : ℕ → Ω → ℝ≥0 := fun n ω => tm (lev (e n).1) (e n).2 (path Y ω)
  have hV : ∀ n, Measurable (V n) := fun n => (measurable_tm _ _).comp hYp
  let pr : ℕ → ℝ≥0 × Ω → Prop := fun n z => z.1 = V n z.2 ∨ ¬ ∃ m, z.1 = V m z.2
  have hpr : ∀ z, ∃ n, pr n z := fun z => by
    by_cases h : ∃ m, z.1 = V m z.2
    · obtain ⟨m, hm⟩ := h; exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr h⟩
  have hs : ∀ m, MeasurableSet {z : ℝ≥0 × Ω | z.1 = V m z.2} := fun m => measurableSet_eq_fun measurable_fst ((hV m).comp measurable_snd)
  have hprm : ∀ n, MeasurableSet {z | pr n z} := fun n => by
    refine (hs n).union (MeasurableSet.compl ?_)
    have : {z : ℝ≥0 × Ω | ∃ m, z.1 = V m z.2} = ⋃ m, {z | z.1 = V m z.2} := by ext z; simp
    have h2 := MeasurableSet.iUnion hs
    rw [← this] at h2
    exact h2
  let F : ℝ≥0 × Ω → 𝓓 := fun z => (hM (Nat.find (hpr z))).mk _ z.2
  have hF : Measurable F := Measurable.find (f := fun n (z : ℝ≥0 × Ω) => (hM n).mk _ z.2)
    (fun n => (hM n).measurable_mk.comp measurable_snd) hprm hpr
  have hae : ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), F (r, ω) = D r ω := by
    filter_upwards [hXY, htot, ae_all_iff.2 fun n => (hM n).ae_eq_mk] with ω h1 h2 h3 r hr
    obtain ⟨q, hq⟩ := exists_tm (h2 0).1 hr
    have h4 : ∃ m, r = V m ω := ⟨Nat.pair q.1 q.2, by
      show r = tm (lev (Nat.unpair _).1) (Nat.unpair _).2 (path Y ω)
      rw [Nat.unpair_pair, ← h1]; exact hq⟩
    have h5 : r = V (Nat.find (hpr (r, ω))) ω := (Nat.find_spec (hpr (r, ω))).resolve_right (not_not.2 h4)
    show (hM (Nat.find (hpr (r, ω)))).mk _ ω = D r ω
    rw [← h3]
    have h6 : tm (lev (e (Nat.find (hpr (r, ω)))).1) (e (Nat.find (hpr (r, ω)))).2 (path X ω) = r := by
      rw [h1]; exact h5.symm
    rw [h6]
  refine ⟨fun r ω => F (r, ω), ⟨hF, fun n W hW hWJ hWi G hG A hA => ?_⟩, hae⟩
  rw [← hD n W hW hWJ hWi G hG A hA]
  refine measure_congr ?_
  filter_upwards [hae, hWJ] with ω h1 h2
  exact propext (and_congr_right fun _ => forall_congr' fun i => by rw [h1 _ (h2 i)])

end MoT.S33M3
