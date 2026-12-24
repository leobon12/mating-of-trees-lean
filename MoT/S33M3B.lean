import MoT.S32L6CDef
import MoT.ZipCode
import MoT.Pf.S27_F1b

/-!
# 33.M3, part B: a record read by Borel functions

`pth p ρ` is the path of the record `ρ`; `CT`, `LT` are Borel versions of the passage times, which look at the path before the end `d` only.
They are the true passage times when the path is regular before `d` and the passage takes place before `d`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C

/-! ## The path of a record -/

/-- A record: duration, and the points (time, size, mark). -/
abbrev Rcd (𝓓 : Type*) [MeasurableSpace 𝓓] : Type _ := ℝ≥0 × Measure (ℝ≥0 × ℝ × 𝓓)

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {p : ℝ}

/-- The points of a record without marks. -/
def nu (ρ : Rcd 𝓓) : Measure (ℝ≥0 × ℝ) := ρ.2.map fun q => (q.1, q.2.1)

theorem measurable_nu : Measurable (nu : Rcd 𝓓 → _) :=
  (Measure.measurable_map _ (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).comp measurable_snd

/-- The path of a record. -/
def pth (p : ℝ) (ρ : Rcd 𝓓) (t : ℝ≥0) : ℝ := Phi 1 p (nu ρ) t

theorem measurable_pth (p : ℝ) : Measurable (pth p : Rcd 𝓓 → ℝ≥0 → ℝ) :=
  measurable_pi_iff.2 fun t => (measurable_Phi 1 p t).comp measurable_nu

theorem compPath_eq (ρ : Rcd 𝓓) : Zip.compPath p ρ.2 = pth p ρ := by
  funext t
  unfold Zip.compPath pth Phi
  congr 1
  funext n
  have hm : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hs : MeasurableSet {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} :=
    (measurableSet_le measurable_fst measurable_const).inter (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
  have hi := integral_eq_lintegral_of_nonneg_ae (f := fun q : ℝ≥0 × ℝ × 𝓓 => q.2.1)
    (μ := ρ.2.restrict {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1})
    (by filter_upwards [ae_restrict_mem hs] with q hq using (pow_pos (by norm_num) n).le.trans hq.2.le)
    (measurable_fst.comp measurable_snd).aestronglyMeasurable
  rw [Sn, nu, setLIntegral_map (measurableSet_Iic.prod measurableSet_Ioi) measurable_size hm, hi]
  simp only [mm, un, one_mul]
  rfl

/-! ## Values and left limits as Borel functions -/

/-- Dyadic times after `s`, and before `s`. -/
def up (n : ℕ) (s : ℝ≥0) : ℝ≥0 := (⌊s * 2 ^ n⌋₊ + 1 : ℕ) / 2 ^ n
def dn (n : ℕ) (s : ℝ≥0) : ℝ≥0 := (⌈s * 2 ^ n⌉₊ - 1 : ℕ) / 2 ^ n

theorem tendsto_two : Tendsto (fun n : ℕ => (1 : ℝ≥0) / 2 ^ n) atTop (𝓝 0) := by
  simpa [one_div, ← inv_pow] using NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by
    rw [← NNReal.coe_lt_coe]; norm_num)

theorem tendsto_up (s : ℝ≥0) : Tendsto (fun n => up n s) atTop (𝓝[>] s) := by
  have h2 : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => by positivity
  have h1 : ∀ n, s < up n s := fun n => (lt_div_iff₀ (h2 n)).2 (by exact_mod_cast Nat.lt_floor_add_one (s * 2 ^ n))
  have h3 : ∀ n, up n s ≤ s + 1 / 2 ^ n := fun n => by
    rw [up, div_le_iff₀ (h2 n), add_mul, one_div, inv_mul_cancel₀ (h2 n).ne']
    push_cast
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall h1⟩
  have h4 := (tendsto_const_nhds (x := s)).add tendsto_two
  rw [add_zero] at h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun n => (h1 n).le) h3

theorem tendsto_dn {s : ℝ≥0} (hs : 0 < s) : Tendsto (fun n => dn n s) atTop (𝓝[<] s) := by
  have h2 : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => by positivity
  have hc : ∀ n : ℕ, 0 < ⌈s * 2 ^ n⌉₊ := fun n => Nat.ceil_pos.2 (mul_pos hs (h2 n))
  have h1 : ∀ n, dn n s < s := fun n => (div_lt_iff₀ (h2 n)).2 (Nat.lt_ceil.1 (Nat.sub_lt (hc n) one_pos))
  have h3 : ∀ n, s ≤ dn n s + 1 / 2 ^ n := fun n => by
    rw [dn, ← add_div, le_div_iff₀ (h2 n)]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (Nat.sub_add_cancel (hc n)).ge
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall h1⟩
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => .of_forall fun n => (h1 n).trans ha⟩
  have h4 := (tendsto_const_nhds (x := a)).add tendsto_two
  rw [add_zero] at h4
  filter_upwards [h4.eventually (gt_mem_nhds ha)] with n hn
  by_contra h
  exact absurd ((h3 n).trans (add_le_add (not_lt.1 h) le_rfl)) (not_le.2 hn)

/-- The value at `s`, and the left limit at `s`. -/
def Rr (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := limUnder atTop fun n => y (up n s)
def Ll (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := limUnder atTop fun n => y (dn n s)

theorem measurable_at {f : ℝ≥0 → ℕ} (hf : Measurable f) (n : ℕ) :
    Measurable fun x : (ℝ≥0 → ℝ) × ℝ≥0 => x.1 ((f x.2 : ℝ≥0) / 2 ^ n) := by
  have h : Measurable fun x : (ℝ≥0 → ℝ) × ℕ => x.1 ((x.2 : ℝ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply ((k : ℝ≥0) / 2 ^ n)
  exact h.comp (measurable_fst.prodMk (hf.comp measurable_snd))

theorem measurable_Rr : Measurable fun x : (ℝ≥0 → ℝ) × ℝ≥0 => Rr x.1 x.2 :=
  (StronglyMeasurable.limUnder fun n => (measurable_at (f := fun s => ⌊s * 2 ^ n⌋₊ + 1)
    ((measurable_id.mul_const _).nat_floor.add_const 1) n).stronglyMeasurable).measurable

theorem measurable_Ll : Measurable fun x : (ℝ≥0 → ℝ) × ℝ≥0 => Ll x.1 x.2 :=
  (StronglyMeasurable.limUnder fun n => (measurable_at (f := fun s => ⌈s * 2 ^ n⌉₊ - 1)
    ((measurable_id.mul_const _).nat_ceil.sub_const 1) n).stronglyMeasurable).measurable

/-- The path is right continuous with left limits before `d`. -/
def Reg (y : ℝ≥0 → ℝ) (d : ℝ≥0) : Prop := ∀ s < d, ContinuousWithinAt y (Ioi s) s ∧ ∃ l, Tendsto y (𝓝[<] s) (𝓝 l)

variable {y : ℝ≥0 → ℝ} {d s : ℝ≥0}

theorem Reg.value (h : Reg y d) (hs : s < d) : Rr y s = y s := ((h s hs).1.tendsto.comp (tendsto_up s)).limUnder_eq

theorem Reg.left (h : Reg y d) (hs : s < d) : Tendsto y (𝓝[<] s) (𝓝 (Function.leftLim y s)) := by
  obtain ⟨l, hl⟩ := (h s hs).2
  rcases eq_or_ne (𝓝[<] s) ⊥ with h0 | h0
  · simp [h0]
  · have : (𝓝[<] s).NeBot := ⟨h0⟩
    rwa [leftLim_eq_of_tendsto hl]

theorem Reg.left_value (h : Reg y d) (hs : s < d) (h0 : 0 < s) : Ll y s = Function.leftLim y s :=
  ((h.left hs).comp (tendsto_dn h0)).limUnder_eq

/-! ## Passage times as Borel functions -/

/-- The infimum of `A`, seen along the dense sequence before `d`. -/
def dinf (A : Set ℝ≥0) (d : ℝ≥0) : ℝ≥0∞ := ⨅ k, if q k ∈ A ∧ q k < d then (q k : ℝ≥0∞) else ⊤

/-- The passage below `y_{s-} + h` after `s`, seen before `d`. -/
def CT (y : ℝ≥0 → ℝ) (d s : ℝ≥0) (h : ℝ) : ℝ≥0 :=
  (dinf {t | s ≤ t ∧ y t < Ll y s + h} d).toNNReal

/-- The passage of the line below `-b`, seen before `d`; it is `d` if there is none. -/
def LT (y : ℝ≥0 → ℝ) (d : ℝ≥0) (b : ℝ) : ℝ≥0 := (min (d : ℝ≥0∞) (dinf {t | y t < -b} d)).toNNReal

theorem measurable_CT : Measurable fun x : (ℝ≥0 → ℝ) × ℝ≥0 × ℝ≥0 × ℝ => CT x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hL : Measurable fun x : (ℝ≥0 → ℝ) × ℝ≥0 × ℝ≥0 × ℝ => Ll x.1 x.2.2.1 :=
    measurable_Ll.comp (measurable_fst.prodMk (by fun_prop))
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun k => Measurable.ite ?_ measurable_const measurable_const)
  refine ((measurableSet_le (by fun_prop) measurable_const).inter ?_).inter (measurableSet_lt measurable_const (by fun_prop))
  exact measurableSet_lt ((measurable_pi_apply (q k)).comp measurable_fst) (hL.add (by fun_prop))

theorem measurable_LT : Measurable fun x : (ℝ≥0 → ℝ) × ℝ≥0 × ℝ => LT x.1 x.2.1 x.2.2 := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.min (by fun_prop)
    (Measurable.iInf fun k => Measurable.ite ?_ measurable_const measurable_const))
  exact (measurableSet_lt ((measurable_pi_apply (q k)).comp measurable_fst) (by fun_prop)).inter
    (measurableSet_lt measurable_const (by fun_prop))

/-- An infimum over the dense sequence. -/
theorem inf_dense {A : Set ℝ≥0} (hA : ∀ t ∈ A, t < d → ∃ b, t < b ∧ Ioo t b ⊆ A) (h : ∃ t ∈ A, t < d) :
    dinf A d = (sInf A : ℝ≥0) := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun k => ?_)
  · obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    have h1 : sInf A < c' := by exact_mod_cast h1
    obtain ⟨t, ht, htd, htc⟩ : ∃ t ∈ A, t < d ∧ t < c' := by
      obtain ⟨t0, h0, h0d⟩ := h
      obtain ⟨t, ht, htc⟩ := exists_lt_of_csInf_lt ⟨t0, h0⟩ h1
      rcases lt_or_ge t d with h3 | h3
      · exact ⟨t, ht, h3, htc⟩
      · exact ⟨t0, h0, h0d, (h0d.trans_le h3).trans htc⟩
    obtain ⟨b, hb, hbA⟩ := hA t ht htd
    obtain ⟨k, hk1, hk2⟩ := exists_q (lt_min hb (lt_min htd htc))
    have hk3 := lt_min_iff.1 hk2
    have hk4 := lt_min_iff.1 hk3.2
    refine (iInf_le _ k).trans_lt ?_
    rw [ite_eq_left ⟨hbA ⟨hk1, hk3.1⟩, hk4.1⟩]
    exact lt_trans (by exact_mod_cast hk4.2) h2
  · split_ifs with hk
    · exact_mod_cast csInf_le (OrderBot.bddBelow _) hk.1
    · exact le_top

theorem Reg.right_open (h : Reg y d) {t : ℝ≥0} {c : ℝ} (ht : t < d) (hc : y t < c) : ∃ b, t < b ∧ Ioo t b ⊆ {u | y u < c} := by
  have h1 := (h t ht).1.tendsto.eventually (gt_mem_nhds hc)
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  exact ⟨b, hb, hb'⟩

theorem CT_eq (hy : Reg y d) (hs : 0 < s) {h : ℝ} (hne : ∃ t, s ≤ t ∧ y t < Function.leftLim y s + h ∧ t < d) :
    CT y d s h = circleTime y s h := by
  obtain ⟨t, h1, h2, h3⟩ := hne
  have e := hy.left_value (h1.trans_lt h3) hs
  have := inf_dense (d := d) (A := {t | s ≤ t ∧ y t < Function.leftLim y s + h}) (fun t ht htd => by
    obtain ⟨b, hb, hb'⟩ := hy.right_open htd ht.2
    exact ⟨b, hb, fun u hu => ⟨ht.1.trans hu.1.le, hb' hu⟩⟩) ⟨t, ⟨h1, h2⟩, h3⟩
  unfold CT circleTime
  rw [e]
  exact (congrArg ENNReal.toNNReal this).trans (ENNReal.toNNReal_coe _)

theorem LT_eq (hy : Reg y d) {b : ℝ} (hne : ∃ t, y t < -b ∧ t < d) : LT y d b = lineTime y b := by
  obtain ⟨t, h2, h3⟩ := hne
  have := inf_dense (d := d) (A := {t | y t < -b}) (fun t ht htd => hy.right_open htd ht) ⟨t, h2, h3⟩
  have h4 : lineTime y b ≤ d := (csInf_le (OrderBot.bddBelow {t | y t < -b}) h2).trans h3.le
  unfold LT
  have e : (min (d : ℝ≥0∞) (dinf {t | y t < -b} d)) = (lineTime y b : ℝ≥0) := by
    rw [min_eq_right]
    · exact this
    · exact this.trans_le (by exact_mod_cast h4)
  rw [e, ENNReal.toNNReal_coe]

theorem LT_top {b : ℝ} (h : ∀ t < d, -b ≤ y t) : LT y d b = d := by
  unfold LT
  rw [min_eq_left, ENNReal.toNNReal_coe]
  refine le_iInf fun k => ?_
  rw [ite_eq_right fun hk => absurd hk.1 (not_lt.2 (h _ hk.2))]
  exact le_top

end MoT.S33M3
