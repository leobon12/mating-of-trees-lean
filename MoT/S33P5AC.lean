import MoT.S33P5AB

/-!
# 33.P5a, part C: the mark of a list at a given time

`pick`: the mark which a list has at a given time. A list has only finitely many large sizes in bounded time, so small dyadic intervals see
one entry only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P5A

open MoT.Lev MoT.Pf.S27_F1

/-! ## The mark at a given time -/

/-- Lists of times, sizes and embedded disks. -/
abbrev Lst : Type := Measure (ℝ≥0 × ℝ × HField)

/-- The entries of size above `lev j` in the dyadic interval of level `m` which ends at `k / 2^m`. -/
def win (j m k : ℕ) : Set (ℝ≥0 × ℝ × HField) := {q | (k : ℝ≥0) / 2 ^ m < q.1 + 1 / 2 ^ m ∧ q.1 ≤ (k : ℝ≥0) / 2 ^ m ∧ lev j < q.2.1}

theorem measurable_win (j m k : ℕ) : MeasurableSet (win j m k) :=
  (measurableSet_lt (g := fun q : ℝ≥0 × ℝ × HField => q.1 + 1 / 2 ^ m) measurable_const (measurable_fst.add_const _)).inter
    ((measurableSet_le measurable_fst measurable_const).inter (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)))

/-- A code of the fields. -/
def ι (h : HField) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (embeddingReal HField h))

theorem measurable_ι : Measurable ι := (Real.measurable_exp.comp (measurableEmbedding_embeddingReal HField).measurable).ennreal_ofReal

theorem ι_inj : Function.Injective ι := fun h h' H => (measurableEmbedding_embeddingReal HField).injective
  (Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 H))

theorem exists_dec : ∃ κ : ℝ≥0∞ → HField, Measurable κ ∧ ∀ h, κ (ι h) = h := by
  obtain ⟨κ, h1, h2⟩ := (measurable_ι.measurableEmbedding ι_inj).exists_measurable_extend measurable_id fun _ => ⟨(0 : HField)⟩
  exact ⟨κ, h1, fun h => congrFun h2 h⟩

def dec : ℝ≥0∞ → HField := exists_dec.choose
theorem measurable_dec : Measurable dec := exists_dec.choose_spec.1
theorem dec_ι (h : HField) : dec (ι h) = h := exists_dec.choose_spec.2 h

theorem measurable_mk3 : Measurable fun q : ℝ≥0 × ℝ × HField => ι q.2.2 := measurable_ι.comp (measurable_snd.comp measurable_snd)

/-- The code seen by the list `M` in one dyadic interval. -/
def code (j m k : ℕ) (M : Lst) : ℝ≥0∞ := ∫⁻ q in win j m k, ι q.2.2 ∂M

theorem measurable_code (j m k : ℕ) : Measurable (code j m k) := by
  have h2 := Measure.measurable_lintegral (measurable_mk3.indicator (measurable_win j m k))
  simp only [lintegral_indicator (measurable_win j m k)] at h2
  exact h2

attribute [irreducible] code

/-- The code at the time `t`. -/
def codeAt (j : ℕ) (q : ℝ≥0 × Lst) : ℝ≥0∞ := liminf (fun m : ℕ => code j m ⌈q.1 * 2 ^ m⌉₊ q.2) atTop

theorem measurable_codeAt (j : ℕ) : Measurable (codeAt j) := by
  have hall : ∀ m : ℕ, Measurable fun q : ℝ≥0 × Lst => code j m ⌈q.1 * 2 ^ m⌉₊ q.2 := fun m => by
    have h : Measurable fun p : ℕ × Lst => code j m p.1 p.2 :=
      measurable_from_prod_countable_right (f := fun p : ℕ × Lst => code j m p.1 p.2) fun k => measurable_code j m k
    have hc : Measurable fun q : ℝ≥0 × Lst => ⌈q.1 * 2 ^ m⌉₊ := (measurable_fst.mul_const _).nat_ceil
    exact h.comp (hc.prodMk measurable_snd)
  exact Measurable.liminf hall

/-- The mark of the list `M` at the time `t`, if the entry there has size above `lev j`. -/
def pick (j : ℕ) (t : ℝ≥0) (M : Lst) : HField := dec (codeAt j (t, M))

theorem measurable_pick (j : ℕ) : Measurable fun q : ℝ≥0 × Lst => pick j q.1 q.2 := measurable_dec.comp (measurable_codeAt j)

/-- The list of the marked jumps of a path. -/
def lst (x : ℝ≥0 → ℝ) (m : ℝ≥0 → HField) : Lst := markMeasure (jumps x) fun t => (jump x t, m t)

theorem lintegral_lst (x : ℝ≥0 → ℝ) (m : ℝ≥0 → HField) {f : ℝ≥0 × ℝ × HField → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂lst x m = ∑' t : jumps x, f (t, jump x t, m t) := by
  unfold lst markMeasure
  rw [lintegral_sum_measure]
  exact tsum_congr fun t => lintegral_dirac' _ hf

/-- **The mark is read at each entry of the enumeration.** -/
theorem pick_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (m : ℝ≥0 → HField) {p : ℕ × ℕ} (hp : p ∈ idx x) : pick p.1 (tmP p x) (lst x m) = m (tmP p x) := by
  set t := tmP p x with ht
  have hj := (idx_spec hx hp).2.2
  rw [← ht] at hj
  have hfin : {r : ℝ≥0 | r ≤ t + 1 ∧ lev p.1 < |jump x r|}.Finite := finite_jumps hx (lev_pos _) _
  -- the other large jumps keep a distance
  have hsep : ∀ᶠ n : ℕ in atTop, ∀ r ∈ {r : ℝ≥0 | r ≤ t + 1 ∧ lev p.1 < |jump x r|}, r ≠ t → ¬ (up t n < r + 1 / 2 ^ n ∧ r ≤ up t n) := by
    refine (hfin.eventually_all).2 fun r _ => ?_
    by_cases hr : r = t
    · exact Eventually.of_forall fun _ h _ => absurd hr h
    have h1 : Tendsto (up t) atTop (𝓝 t) := (tendsto_nhdsWithin_iff.1 (tendsto_up t)).1
    rcases lt_or_gt_of_ne hr with h | h
    · have h2 : Tendsto (fun n : ℕ => r + 1 / 2 ^ n) atTop (𝓝 r) := by simpa using tendsto_half.const_add r
      filter_upwards [h2.eventually (gt_mem_nhds h)] with n hn _ hh
      exact absurd (hh.1.trans hn) (not_lt.2 (le_up t n))
    · filter_upwards [h1.eventually (gt_mem_nhds h)] with n hn _ hh
      exact absurd hn (not_lt.2 hh.2)
  have hev : ∀ᶠ n : ℕ in atTop, code p.1 n ⌈t * 2 ^ n⌉₊ (lst x m) = ι (m t) := by
    filter_upwards [hsep] with n hn
    rw [code]
    have hW := measurable_win p.1 n ⌈t * 2 ^ n⌉₊
    rw [← lintegral_indicator hW, lintegral_lst x m (measurable_mk3.indicator hW),
      tsum_eq_single (⟨t, idx_mem hx hp⟩ : jumps x)]
    · exact indicator_of_mem (show (t, jump x t, m t) ∈ win p.1 n ⌈t * 2 ^ n⌉₊ from ⟨up_lt t n, le_up t n, hj⟩) _
    · intro r hr
      refine indicator_of_notMem (fun h => ?_) _
      have h1 : up t n < r + 1 / 2 ^ n := h.1
      have h2 : (r : ℝ≥0) ≤ up t n := h.2.1
      have h3 : lev p.1 < jump x r := h.2.2
      have h4 : (1 : ℝ≥0) / 2 ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
      exact hn r ⟨h2.trans ((up_lt t n).le.trans (add_le_add_right h4 t)), h3.trans_le (le_abs_self _)⟩ (fun h => hr (Subtype.ext h)) ⟨h1, h2⟩
  unfold pick codeAt
  dsimp only
  rw [(tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).liminf_eq, dec_ι]

attribute [irreducible] pick

end MoT.S33P5A
