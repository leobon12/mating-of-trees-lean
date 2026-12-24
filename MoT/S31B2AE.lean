import MoT.Sk33Join

/-!
# 31.B2a, part E: the lists are locally finite

Up to a bounded time, only finitely many disks of the chord have perimeter above a positive level (33.P3 and the finiteness of the large jumps of the stable
process), and no perimeter in the list is `≤ 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2A

/-- Time at most `n`, and the size above `2^{-n}` or not positive. -/
def big {S : Type} (n : ℕ) : Set (ℝ≥0 × ℝ × S) := {q | q.1 ≤ n ∧ ((1 / 2 : ℝ) ^ n < q.2.1 ∨ q.2.1 ≤ 0)}

theorem measurable_big {S : Type} [MeasurableSpace S] (n : ℕ) : MeasurableSet (big (S := S) n) :=
  (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_const measurable_snd.fst).union (measurableSet_le measurable_snd.fst measurable_const))

theorem iUnion_big {S : Type} : ⋃ n, big (S := S) n = univ := eq_univ_of_forall fun q => by
  obtain ⟨n, hn⟩ := exists_nat_ge q.1
  by_cases h : q.2.1 ≤ 0
  · exact mem_iUnion.2 ⟨n, hn, Or.inr h⟩
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (not_le.1 h) (by norm_num : (1 / 2 : ℝ) < 1)
    refine mem_iUnion.2 ⟨max n m, hn.trans (Nat.cast_le.2 (le_max_left _ _)), Or.inl ?_⟩
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right n m)).trans_lt hm

theorem mark_big {S : Type} [MeasurableSpace S] {y : ℝ≥0 → ℝ} {d : ℝ≥0 → S} {n : ℕ}
    (h : {r | r ≤ (n : ℝ≥0) ∧ (1 / 2 : ℝ) ^ n < -Lev.jump y r}.Finite) :
    Lev.markMeasure {t | Lev.jump y t < 0} (fun t => (-Lev.jump y t, d t)) (big n) < ⊤ := by
  unfold Lev.markMeasure
  rw [Measure.sum_apply _ (measurable_big n)]
  let f : {t | Lev.jump y t < 0} → ℝ≥0∞ := fun v => Measure.dirac ((v : ℝ≥0), -Lev.jump y v, d v) (big n)
  have h1 : (Function.support f).Finite := by
    refine (h.preimage (f := fun v : {t | Lev.jump y t < 0} => (v : ℝ≥0)) Subtype.coe_injective.injOn).subset fun v hv => ?_
    have h2 : ((v : ℝ≥0), -Lev.jump y v, d v) ∈ big n := by
      by_contra hne
      exact hv (by show Measure.dirac _ _ = 0; rw [Measure.dirac_apply' _ (measurable_big n), indicator_of_notMem hne])
    refine ⟨h2.1, h2.2.resolve_right fun h3 => absurd (show Lev.jump y v < 0 from v.2) (not_lt.2 (by have h4 : -Lev.jump y v ≤ 0 := h3; linarith))⟩
  show ∑' v, f v < ⊤
  rw [tsum_eq_sum (s := h1.toFinset) fun v hv => by simpa using hv]
  exact ENNReal.sum_lt_top.2 fun v _ => measure_lt_top _ _

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- **The lists of the chord are locally finite.** -/
theorem list_finite (hγ : Zip.Range γ) (hp : 1 < Zip.pIdx γ ∧ Zip.pIdx γ < 2) (H : Zip.Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e n, Zip.cutList γ (h ω, c ω) e (big n) < ⊤ := by
  have := H.prob
  obtain ⟨a1, a2, -⟩ := MoT.Sk33.n33_2 hγ H
  have b1 := ae_all_iff.2 fun e => S27F8.clock hp (a1 e)
  filter_upwards [a2, b1] with ω k1 k2 e n
  rw [k1 e]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  refine mark_big (((k2 e).1 ((1 / 2 : ℝ) ^ n) hpos n).subset fun r hr => ⟨hr.1, ?_⟩)
  have h1 : Lev.jump (Lev.path (fun u ω => -Zip.netPath γ (h ω, c ω) e u) ω) r = -Lev.jump (Zip.netPath γ (h ω, c ω) e) r :=
    S33J2.jump_neg (Zip.netPath γ (h ω, c ω) e) r
  show _ < Lev.jump _ r
  rw [h1]; exact hr.2

end MoT.S31B2A
