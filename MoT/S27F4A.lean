import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S17CutData
import IGBlueprint.S76QuantumData
import MoT.Pf.S27_F1a
import MoT.Sec27

/-!
# 27.F4, part A: deterministic facts about heights and the running supremum

* `sum_height_le`: the heights of the jumps in `(a,t]` add up to at most `x_t - inf_[a,t] x`.
* `sum_supJump_le`: the increases of the running supremum by jumps in `(s,t]` add up to at most `M_t - M_s`.
* `vertical_of_dense`: (vertical) at a dense set of times gives (vertical) at all times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology MoT.Lev MoT.Sec27
open scoped NNReal ENNReal

namespace MoT.S27F4

variable {x : ℝ≥0 → ℝ}

lemma bdd (hx : IsCadlag x) (a t : ℝ≥0) : Bornology.IsBounded (x '' Icc a t) :=
  isBounded_image_of_isCadlag_of_isCompact hx isCompact_Icc

lemma infOn_le (hx : IsCadlag x) {a r t : ℝ≥0} (h : r ∈ Icc a t) : infOn x a t ≤ x r :=
  csInf_le (bdd hx a t).bddBelow ⟨r, h, rfl⟩

lemma le_infOn {a t : ℝ≥0} (h : a ≤ t) {c : ℝ} (hc : ∀ r ∈ Icc a t, c ≤ x r) : c ≤ infOn x a t :=
  le_csInf ⟨_, a, ⟨le_rfl, h⟩, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hc r hr)

lemma le_runSup (hx : IsCadlag x) {r t : ℝ≥0} (h : r ≤ t) : x r ≤ runSup x t :=
  le_csSup (bdd hx 0 t).bddAbove ⟨r, ⟨zero_le, h⟩, rfl⟩

lemma runSup_le {t : ℝ≥0} {c : ℝ} (hc : ∀ r ≤ t, x r ≤ c) : runSup x t ≤ c :=
  csSup_le ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hc r hr.2)

lemma runSup_mono (hx : IsCadlag x) : Monotone (runSup x) := fun _ _ h =>
  runSup_le fun _ hr => le_runSup hx (hr.trans h)

lemma neBot {a r : ℝ≥0} (h : a < r) : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, h⟩

lemma leftLim_zero (x : ℝ≥0 → ℝ) : Function.leftLim x 0 = x 0 :=
  leftLim_eq_of_eq_bot _ (by rw [show Iio (0 : ℝ≥0) = ∅ from Iio_bot, nhdsWithin_empty])

lemma le_leftLim (hx : IsCadlag x) {a r : ℝ≥0} (har : a < r) {c : ℝ} (h : ∀ q ∈ Ico a r, c ≤ x q) :
    c ≤ Function.leftLim x r := by
  have := neBot har
  refine ge_of_tendsto (Pf.S27_F1.tendsto_left hx r) ?_
  filter_upwards [Ico_mem_nhdsLT har] with q hq using h q hq

lemma leftLim_le (hx : IsCadlag x) {a r : ℝ≥0} (har : a < r) {c : ℝ} (h : ∀ q ∈ Ico a r, x q ≤ c) :
    Function.leftLim x r ≤ c := by
  have := neBot har
  refine le_of_tendsto (Pf.S27_F1.tendsto_left hx r) ?_
  filter_upwards [Ico_mem_nhdsLT har] with q hq using h q hq

lemma leftLim_le_runSup (hx : IsCadlag x) (r : ℝ≥0) : Function.leftLim x r ≤ runSup x r := by
  rcases eq_or_ne r 0 with rfl | h
  · rw [leftLim_zero]; exact le_runSup hx le_rfl
  · exact leftLim_le hx (pos_iff_ne_zero.2 h) fun q hq => le_runSup hx hq.2.le

lemma leftLim_le_leftLim_runSup (hx : IsCadlag x) (r : ℝ≥0) :
    Function.leftLim x r ≤ Function.leftLim (runSup x) r := by
  rcases eq_or_ne r 0 with rfl | h
  · rw [leftLim_zero, leftLim_zero]; exact le_runSup hx le_rfl
  · exact leftLim_le hx (pos_iff_ne_zero.2 h) fun q hq =>
      (le_runSup hx le_rfl).trans ((runSup_mono hx).le_leftLim hq.2)

lemma height_nonneg (x : ℝ≥0 → ℝ) (r t : ℝ≥0) : 0 ≤ height x r t := by
  unfold height; split_ifs
  exacts [le_rfl, le_max_right _ _]

/-- The heights of finitely many times in `(a,t]`. -/
theorem sum_height_le (hx : IsCadlag x) (t : ℝ≥0) (F : Finset ℝ≥0) :
    ∀ a ≤ t, (∀ r ∈ F, a < r ∧ r ≤ t) → ∑ r ∈ F, height x r t ≤ x t - infOn x a t := by
  induction F using Finset.induction_on_min with
  | empty => intro a ha _; simpa using infOn_le hx (right_mem_Icc.2 ha)
  | insert r F hr ih =>
    intro a ha h
    obtain ⟨har, hrt⟩ := h r (Finset.mem_insert_self _ _)
    have h1 := ih r hrt fun q hq => ⟨hr q hq, (h q (Finset.mem_insert_of_mem hq)).2⟩
    rw [Finset.sum_insert fun hm => lt_irrefl _ (hr r hm)]
    have h2 : infOn x a t ≤ Function.leftLim x r :=
      le_leftLim hx har fun q hq => infOn_le hx ⟨hq.1, hq.2.le.trans hrt⟩
    have h3 : infOn x a t ≤ infOn x r t := le_infOn hrt fun q hq => infOn_le hx ⟨har.le.trans hq.1, hq.2⟩
    rw [height, ite_eq_right hrt.not_gt]
    rcases max_cases (infOn x r t - Function.leftLim x r) 0 with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] <;> linarith

/-- The increase of the running supremum at the time `r`. -/
def supJump (x : ℝ≥0 → ℝ) (r : ℝ≥0) : ℝ := max (x r - Function.leftLim (runSup x) r) 0

lemma supJump_nonneg (x : ℝ≥0 → ℝ) (r : ℝ≥0) : 0 ≤ supJump x r := le_max_right _ _

lemma supJump_le (hx : IsCadlag x) (r : ℝ≥0) : supJump x r ≤ runSup x r - Function.leftLim (runSup x) r :=
  max_le (sub_le_sub_right (le_runSup hx le_rfl) _) (sub_nonneg.2 ((runSup_mono hx).leftLim_le le_rfl))

/-- The increases of the running supremum at finitely many times in `(s,t]`. -/
theorem sum_supJump_le (hx : IsCadlag x) (t : ℝ≥0) (F : Finset ℝ≥0) :
    ∀ s ≤ t, (∀ r ∈ F, s < r ∧ r ≤ t) → ∑ r ∈ F, supJump x r ≤ runSup x t - runSup x s := by
  induction F using Finset.induction_on_min with
  | empty => intro s hs _; simpa using runSup_mono hx hs
  | insert r F hr ih =>
    intro s hs h
    obtain ⟨hsr, hrt⟩ := h r (Finset.mem_insert_self _ _)
    have h1 := ih r hrt fun q hq => ⟨hr q hq, (h q (Finset.mem_insert_of_mem hq)).2⟩
    rw [Finset.sum_insert fun hm => lt_irrefl _ (hr r hm)]
    have h2 := supJump_le hx r
    have h3 := (runSup_mono hx).le_leftLim hsr
    linarith

lemma pos_of_mem_jumps (hx : IsCadlag x) {r : ℝ≥0} (h : r ∈ jumps x) : 0 < r := Pf.S27_F1.pos_of_jump (ne_of_gt h)

lemma countable_jumps (hx : IsCadlag x) : (jumps x).Countable := by
  have : jumps x ⊆ ⋃ n : ℕ, {r : ℝ≥0 | r ≤ (n : ℝ≥0) ∧ 1 / ((n : ℝ) + 1) < |jump x r|} := by
    intro r hr
    have hr' : 0 < jump x r := hr
    obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ≥0)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr'
    refine mem_iUnion.2 ⟨max n m, hn.trans (by exact_mod_cast le_max_left n m), ?_⟩
    rw [abs_of_pos hr']
    refine lt_of_le_of_lt ?_ hm
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (m : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast le_max_right n m
    linarith
  exact (countable_iUnion fun n => (Pf.S27_F1.finite_jumps hx (by positivity) _).countable).mono this

/-- Finite partial sums of the heights over jumps after `a`. -/
lemma sum_height_jumps_le' (hx : IsCadlag x) {a t : ℝ≥0} (hat : a ≤ t) (F : Finset (jumps x)) (hF : ∀ r ∈ F, a < (r : ℝ≥0)) :
    ∑ r ∈ F, height x r t ≤ x t - infOn x a t := by
  have h1 : ∑ r ∈ F, height x r t = ∑ r ∈ (F.map (Function.Embedding.subtype _)).filter (· ≤ t), height x r t := by
    rw [Finset.sum_filter, Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Function.Embedding.subtype_apply]
    by_cases h : (r : ℝ≥0) ≤ t
    · simp [h]
    · simp [h, height, not_le.1 h]
  rw [h1]
  refine sum_height_le hx t _ a hat fun r hr => ?_
  rw [Finset.mem_filter, Finset.mem_map] at hr
  obtain ⟨⟨q, hq, rfl⟩, h⟩ := hr
  exact ⟨hF q hq, h⟩

lemma sum_height_jumps_le (hx : IsCadlag x) (t : ℝ≥0) (F : Finset (jumps x)) :
    ∑ r ∈ F, height x r t ≤ x t - infOn x 0 t :=
  sum_height_jumps_le' hx zero_le F fun r _ => pos_of_mem_jumps hx r.2

lemma summable_height (hx : IsCadlag x) (t : ℝ≥0) : Summable fun r : jumps x => height x r t :=
  summable_of_sum_le (fun r => height_nonneg x r t) (sum_height_jumps_le hx t)

lemma tsum_height_le (hx : IsCadlag x) (t : ℝ≥0) : ∑' r : jumps x, height x r t ≤ x t - infOn x 0 t :=
  (summable_height hx t).tsum_le_of_sum_le (sum_height_jumps_le hx t)

/-- One inequality is enough for (vertical). -/
lemma vertical_of_le (hx : IsCadlag x) {t : ℝ≥0} (h : x t - infOn x 0 t ≤ ∑' r : jumps x, height x r t) :
    HasSum (fun r : jumps x => height x r t) (x t - infOn x 0 t) := by
  rw [← le_antisymm (tsum_height_le hx t) h]
  exact (summable_height hx t).hasSum

/-- The change of the sum of the heights from `t` to `s > t`. -/
lemma tsum_height_step (hx : IsCadlag x) {t s : ℝ≥0} (hts : t ≤ s) :
    ∑' r : jumps x, height x r s ≤ (∑' r : jumps x, height x r t) + (x s - infOn x t s) := by
  refine (summable_height hx s).tsum_le_of_sum_le fun F => ?_
  rw [← Finset.sum_filter_add_sum_filter_not F fun r : jumps x => (r : ℝ≥0) ≤ t]
  refine add_le_add ?_ ?_
  · refine le_trans (Finset.sum_le_sum fun r hr => ?_)
      ((summable_height hx t).sum_le_tsum (F.filter fun r : jumps x => (r : ℝ≥0) ≤ t) fun r _ => height_nonneg x r t)
    have hrt := (Finset.mem_filter.1 hr).2
    rw [height, height, ite_eq_right (hrt.trans hts).not_gt, ite_eq_right hrt.not_gt]
    refine max_le_max (sub_le_sub_right ?_ _) le_rfl
    exact le_infOn hrt fun q hq => infOn_le hx ⟨hq.1, hq.2.trans hts⟩
  · exact sum_height_jumps_le' hx hts _ fun r hr => not_le.1 (Finset.mem_filter.1 hr).2

/-- **(vertical) for all times** from (vertical) for a dense set of times. -/
theorem vertical_of_dense (hx : IsCadlag x)
    (hd : ∀ t u : ℝ≥0, t < u → ∃ s ∈ Ioo t u, HasSum (fun r : jumps x => height x r s) (x s - infOn x 0 s)) (t : ℝ≥0) :
    HasSum (fun r : jumps x => height x r t) (x t - infOn x 0 t) := by
  refine vertical_of_le hx (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨δ, hδ, H⟩ := Pf.S27_F1.near hx t hε
  obtain ⟨s, hs, hsum⟩ := hd t (t + δ.toNNReal) (lt_add_of_pos_right t (Real.toNNReal_pos.2 hδ))
  have h1 := tsum_height_step hx hs.1.le
  rw [hsum.tsum_eq] at h1
  have h2 : x t - ε ≤ infOn x t s := le_infOn hs.1.le fun q hq => by
    have h3 : (t : ℝ) ≤ q := NNReal.coe_le_coe.2 hq.1
    have h4 : (q : ℝ) < t + δ := by
      have := NNReal.coe_lt_coe.2 (hq.2.trans_lt hs.2)
      rwa [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at this
    have := abs_lt.1 ((H q (by rw [abs_lt]; constructor <;> linarith)).2 hq.1)
    linarith [this.1]
  have h3 : infOn x 0 s ≤ infOn x 0 t := le_infOn zero_le fun q hq => infOn_le hx ⟨hq.1, hq.2.trans hs.1.le⟩
  linarith

end MoT.S27F4
