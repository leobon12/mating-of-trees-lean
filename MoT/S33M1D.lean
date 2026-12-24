import MoT.S33M1B
import MoT.Pf.S27_F3e
import MoT.S33M1A

/-!
# 33.M1, part D: almost every time is left downwards at once

`ae_fall`: almost surely, for almost every `r`, the path falls below `X_r` immediately after `r`. For a fixed `r` this is `Pf.S27_F3.f3_both_signs` for the
increments after `r`; Fubini is applied to a version of the process which is measurable in time and chance together (`exists_joint`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.S33M1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The first point of the grid of step `1/(n+1)` after `r`. -/
def grid (n : ℕ) (r : ℝ≥0) : ℝ≥0 := ((⌊(n + 1 : ℝ≥0) * r⌋₊ : ℝ≥0) + 1) / (n + 1)

theorem tendsto_grid (r : ℝ≥0) : Tendsto (fun n => grid n r) atTop (𝓝[>] r) := by
  have h0 : ∀ n : ℕ, (0 : ℝ≥0) < n + 1 := fun n => by positivity
  have h1 : ∀ n, r < grid n r := fun n => by
    rw [grid, lt_div_iff₀ (h0 n), mul_comm]
    exact Nat.lt_floor_add_one _
  have h2 : ∀ n, grid n r ≤ r + 1 / (n + 1) := fun n => by
    rw [grid, add_div]
    gcongr
    rw [div_le_iff₀ (h0 n), mul_comm]
    exact Nat.floor_le zero_le
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall h1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (h1 n).le) h2
  have h3 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / (n + 1)) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa using h3.const_add r

omit [IsProbabilityMeasure P] in
/-- A version which is measurable in time and chance together. -/
theorem exists_joint (hm : ∀ t, AEMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) :
    ∃ Y : Ω × ℝ≥0 → ℝ, Measurable Y ∧ ∀ᵐ ω ∂P, ∀ r, Y (ω, r) = X r ω := by
  have hm' : ∀ n k : ℕ, ∃ g : Ω → ℝ, Measurable g ∧ X (((k : ℝ≥0) + 1) / (n + 1)) =ᵐ[P] g := fun n k => hm _
  choose Z mZ' eZ using hm'
  have mZ : ∀ n, Measurable fun b : Ω × ℕ => Z n b.2 b.1 := fun n =>
    measurable_from_prod_countable_left fun k => mZ' n k
  have mfl : ∀ n : ℕ, Measurable fun a : Ω × ℝ≥0 => (a.1, ⌊(n + 1 : ℝ≥0) * a.2⌋₊) := fun n =>
    measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.const_mul _))
  have mlim : Measurable fun a : Ω × ℝ≥0 => limsup (fun n => Z n ⌊(n + 1 : ℝ≥0) * a.2⌋₊ a.1) atTop :=
    Measurable.limsup fun n => (mZ n).comp (mfl n)
  refine ⟨_, mlim, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ n k : ℕ, X (((k : ℝ≥0) + 1) / (n + 1)) ω = Z n k ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => eZ n k
  filter_upwards [hall, hc] with ω h1 h2 r
  refine Tendsto.limsup_eq ?_
  have h3 : Tendsto (path X ω) (𝓝[>] r) (𝓝 (X r ω)) := h2.isRightContinuous r
  exact (h3.comp (tendsto_grid r)).congr fun n => h1 n _

theorem ae_fall (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂leb, ∀ t, r < t → infOn (path X ω) r t < path X ω r := by
  obtain ⟨Y, mY, hY⟩ := exists_joint hX.meas hX.cadlag
  have hmeas : MeasurableSet {a : Ω × ℝ≥0 | ∀ n : ℕ, ∃ v : ℚ≥0, (v : ℝ≥0) ≤ 1 / (n + 1) ∧ Y (a.1, a.2 + v) < Y (a.1, a.2)} := by
    simp only [ofPred_exists, ofPred_forall, ofPred_and]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun v => (MeasurableSet.const _).inter (measurableSet_lt ?_ mY)
    exact mY.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  have h1 : ∀ᵐ r ∂leb, ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ v : ℚ≥0, (v : ℝ≥0) ≤ 1 / (n + 1) ∧ Y (ω, r + v) < Y (ω, r) := by
    refine ae_of_all _ fun r => ?_
    have hS := shift_stable hX r
    filter_upwards [hY, hS.cadlag, MoT.Pf.S27_F3.f3_both_signs hp hS] with ω g1 g2 g3 n
    have hpos : (0 : ℝ≥0) < 1 / (n + 1) := by positivity
    obtain ⟨e, he0, he⟩ := exists_between hpos
    obtain ⟨⟨t, ht, ht'⟩, -⟩ := g3 e he0
    obtain ⟨b, hb, hb'⟩ := right_near' g2 t (c := 0) ht'
    obtain ⟨v, h2, h3⟩ := exists_rat (lt_min hb (ht.trans_lt he))
    refine ⟨v, (h3.trans_le (min_le_right _ _)).le, ?_⟩
    have h4 : X (r + v) ω - X r ω < 0 := hb' v h2.le (h3.trans_le (min_le_left _ _))
    rw [g1, g1]
    linarith
  have h2 := (Measure.ae_ae_comm (p := fun ω r => ∀ n : ℕ, ∃ v : ℚ≥0, (v : ℝ≥0) ≤ 1 / (n + 1) ∧ Y (ω, r + v) < Y (ω, r)) hmeas).2 h1
  filter_upwards [h2, hY, hX.cadlag] with ω g1 g2 g3
  filter_upwards [g1] with r hr t hrt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hrt)
  obtain ⟨v, h3, h4⟩ := hr n
  rw [g2, g2] at h4
  refine (S33J1.inf_le g3 ⟨le_self_add, ?_⟩).trans_lt h4
  exact (add_le_add_right (h3.trans hn.le) r).trans_eq (add_tsub_cancel_of_le hrt.le)

end MoT.S33M1
