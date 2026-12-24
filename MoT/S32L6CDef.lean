import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch

/-!
# 32.L6c, words: a path read along a countable dense set of times
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

/-- A countable dense set of times. -/
def q (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

theorem exists_q {a b : ℝ≥0} (h : a < b) : ∃ n, a < q n ∧ q n < b := by
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨n, hn⟩

/-- A path along these times. -/
def code (V : ℝ≥0 → ℝ) (n : ℕ) : ℝ := V (q n)

theorem measurable_code : Measurable code := measurable_pi_iff.2 fun n => measurable_pi_apply (q n)

/-- Codes of paths which are bounded below by a positive number up to each time before a positive value. -/
def Good (c : ℕ → ℝ) : Prop := ∀ m n, q m < q n → 0 < c n → ∃ e, 0 < q e ∧ ∀ l, q l ≤ q m → (q e : ℝ) ≤ c l

/-- The lifetime, from the code. -/
def lifeC (c : ℕ → ℝ) : ℝ≥0 := (⨅ n, if c n ≤ 0 then (q n : ℝ≥0∞) else ⊤).toNNReal

/-- "There is a jump `> h` in `(q i, q j]`", from the code. -/
def Big (i j : ℕ) (h : ℝ≥0∞) (c : ℕ → ℝ) : Prop :=
  ∃ m, h < q m ∧ ∀ n : ℕ, ∃ a b, q i ≤ q a ∧ q a < q b ∧ q b ≤ q j ∧ q b < q a + 1 / (n + 1) ∧ (q m : ℝ) < c b - c a

/-- "There are at least `m` jumps `> h` in `(0, q j]`", from the code. -/
def Many (h : ℝ≥0∞) (c : ℕ → ℝ) : ℕ → ℕ → Prop
  | 0, _ => True
  | m + 1, j => ∃ i, Many h c m i ∧ q i < q j ∧ Big i j h c

/-- "There is a jump of size `x` in `(0, q j]`", from the code; `x > 0`. -/
def Hit (j : ℕ) (x : ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ a b, q a < q b ∧ q b ≤ q j ∧ q b < q a + 1 / (n + 1) ∧ |c b - c a - x| < 1 / (n + 1)

/-- The size of the jump with exactly `k` larger ones, from the code. -/
def sizeC (k : ℕ) (c : ℕ → ℝ) : ℝ≥0∞ := ⨆ n, if ∃ j, Many (q n) c (k + 1) j then (q n : ℝ≥0∞) else 0

/-- The codes of the paths with a jump which has exactly `k` larger ones. -/
def HasRank (k : ℕ) (c : ℕ → ℝ) : Prop :=
  0 < sizeC k c ∧ sizeC k c ≠ ⊤ ∧ (∃ j, Many (sizeC k c) c k j) ∧ (¬ ∃ j, Many (sizeC k c) c (k + 1) j) ∧ ∃ j, Hit j (sizeC k c).toReal c

/-- The time of this jump, from the code. -/
def timeC (k : ℕ) (c : ℕ → ℝ) : ℝ≥0 := (⨅ n, if Hit n (sizeC k c).toReal c then (q n : ℝ≥0∞) else ⊤).toNNReal

/-! ## Measurability -/

theorem measurableSet_good : MeasurableSet {c | Good c} := by
  have e : {c | Good c} = ⋂ m, ⋂ n, ⋂ (_ : q m < q n), ({c : ℕ → ℝ | 0 < c n}ᶜ ∪ ⋃ e, ⋃ (_ : 0 < q e), ⋂ l, ⋂ (_ : q l ≤ q m),
      {c : ℕ → ℝ | (q e : ℝ) ≤ c l}) := by
    ext c
    simp only [Good, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion, exists_prop, imp_iff_not_or]
  rw [e]
  refine .iInter fun m => .iInter fun n => .iInter fun _ => .union (measurableSet_lt measurable_const (measurable_pi_apply n)).compl ?_
  exact .iUnion fun e => .iUnion fun _ => .iInter fun l => .iInter fun _ => measurableSet_le measurable_const (measurable_pi_apply l)

theorem measurable_lifeC : Measurable lifeC := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun n => ?_)
  exact Measurable.ite (measurableSet_le (measurable_pi_apply n) measurable_const) measurable_const measurable_const

theorem measurableSet_big (i j : ℕ) : MeasurableSet {x : ℝ≥0∞ × (ℕ → ℝ) | Big i j x.1 x.2} := by
  have e : {x : ℝ≥0∞ × (ℕ → ℝ) | Big i j x.1 x.2} = ⋃ m, ({x : ℝ≥0∞ × (ℕ → ℝ) | x.1 < (q m : ℝ≥0∞)} ∩ ⋂ n : ℕ, ⋃ a, ⋃ b,
      ⋃ (_ : q i ≤ q a ∧ q a < q b ∧ q b ≤ q j ∧ q b < q a + 1 / (n + 1)), {x | (q m : ℝ) < x.2 b - x.2 a}) := by
    ext x
    simp only [Big, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop, mem_inter_iff, and_assoc]
  rw [e]
  refine .iUnion fun m => .inter (measurableSet_lt measurable_fst measurable_const) (.iInter fun n => .iUnion fun a => .iUnion fun b =>
    .iUnion fun _ => measurableSet_lt measurable_const ?_)
  exact ((measurable_pi_apply b).comp measurable_snd).sub ((measurable_pi_apply a).comp measurable_snd)

theorem measurableSet_many (m : ℕ) : ∀ j, MeasurableSet {x : ℝ≥0∞ × (ℕ → ℝ) | Many x.1 x.2 m j} := by
  induction m with
  | zero => exact fun j => by simp [Many]
  | succ m ih =>
    intro j
    have e : {x : ℝ≥0∞ × (ℕ → ℝ) | Many x.1 x.2 (m + 1) j} = ⋃ i, ⋃ (_ : q i < q j),
        ({x | Many x.1 x.2 m i} ∩ {x | Big i j x.1 x.2}) := by
      ext x
      simp only [Many, mem_ofPred_eq, mem_iUnion, exists_prop, mem_inter_iff]
      exact exists_congr fun i => by tauto
    rw [e]
    exact .iUnion fun i => .iUnion fun _ => (ih i).inter (measurableSet_big i j)

theorem measurableSet_many' (m : ℕ) : MeasurableSet {x : ℝ≥0∞ × (ℕ → ℝ) | ∃ j, Many x.1 x.2 m j} := by
  rw [ofPred_exists]
  exact .iUnion fun j => measurableSet_many m j

theorem measurableSet_hit (j : ℕ) : MeasurableSet {x : ℝ × (ℕ → ℝ) | Hit j x.1 x.2} := by
  have e : {x : ℝ × (ℕ → ℝ) | Hit j x.1 x.2} = ⋂ n : ℕ, ⋃ a, ⋃ b, ⋃ (_ : q a < q b ∧ q b ≤ q j ∧ q b < q a + 1 / (n + 1)),
      {x : ℝ × (ℕ → ℝ) | |x.2 b - x.2 a - x.1| < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [Hit, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop, and_assoc]
  rw [e]
  refine .iInter fun n => .iUnion fun a => .iUnion fun b => .iUnion fun _ => measurableSet_lt ?_ measurable_const
  have h : Measurable fun x : ℝ × (ℕ → ℝ) => x.2 b - x.2 a - x.1 := by fun_prop
  exact continuous_abs.measurable.comp h

theorem measurable_sizeC (k : ℕ) : Measurable (sizeC k) := by
  refine Measurable.iSup fun n => Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_const.prodMk measurable_id : Measurable fun c : ℕ → ℝ => ((q n : ℝ≥0∞), c)) (measurableSet_many' (k + 1))

theorem measurableSet_hitC (k j : ℕ) : MeasurableSet {c | Hit j (sizeC k c).toReal c} :=
  ((measurable_sizeC k).ennreal_toReal.prodMk measurable_id : Measurable fun c : ℕ → ℝ => ((sizeC k c).toReal, c)) (measurableSet_hit j)

theorem measurableSet_manyC (k m : ℕ) : MeasurableSet {c | ∃ j, Many (sizeC k c) c m j} :=
  ((measurable_sizeC k).prodMk measurable_id : Measurable fun c : ℕ → ℝ => (sizeC k c, c)) (measurableSet_many' m)

theorem measurableSet_hasRank (k : ℕ) : MeasurableSet {c | HasRank k c} := by
  have e : {c | HasRank k c} = {c | 0 < sizeC k c} ∩ ({c | sizeC k c = ⊤}ᶜ ∩ ({c | ∃ j, Many (sizeC k c) c k j} ∩
      ({c | ∃ j, Many (sizeC k c) c (k + 1) j}ᶜ ∩ ⋃ j, {c | Hit j (sizeC k c).toReal c}))) := by
    ext c
    simp only [HasRank, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion, ne_eq]
  rw [e]
  exact (measurableSet_lt measurable_const (measurable_sizeC k)).inter ((measurableSet_eq_fun (measurable_sizeC k) measurable_const).compl.inter
    ((measurableSet_manyC k k).inter ((measurableSet_manyC k (k + 1)).compl.inter (.iUnion fun j => measurableSet_hitC k j))))

theorem measurable_timeC (k : ℕ) : Measurable (timeC k) :=
  ENNReal.measurable_toNNReal.comp (Measurable.iInf fun n => Measurable.ite (measurableSet_hitC k n) measurable_const measurable_const)

end MoT.S32L6C
