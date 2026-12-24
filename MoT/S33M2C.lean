import MoT.S33M2B
import MoT.S33M2A

/-!
# 33.M2, part C: cutting a path at the passages of the levels `k h`, and the path with the first `N` pieces reversed

`pcs h w` is the list of the pieces, `cat h` puts a list of pieces together again, `Ro N h w` does so after reversing the first `N` pieces.
All are Borel functions. For a regular path: `cat h (pcs h w) = w`, and `Ro N h w` is `w` read through the time map `swp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

/-- The passage of the depth `k h`. -/
def tk (h : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) : ℝ≥0 := LT w (k * h)

/-- The pieces between the passages, with their durations. -/
def pcs (h : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) : (ℝ≥0 → ℝ) × ℝ≥0 :=
  (fun u => ev w (tk h w k + min u (tk h w (k + 1) - tk h w k)) - ev w (tk h w k), tk h w (k + 1) - tk h w k)

/-- The time at which the piece `n` begins. -/
def csum (e : ℕ → (ℝ≥0 → ℝ) × ℝ≥0) (n : ℕ) : ℝ≥0 := ∑ i ∈ Finset.range n, (e i).2

/-- The contribution of the piece `n` at the time `t`. -/
def catT (h : ℝ) (e : ℕ → (ℝ≥0 → ℝ) × ℝ≥0) (t : ℝ≥0) (n : ℕ) : ℝ :=
  if csum e n < t ∧ t ≤ csum e (n + 1) then ev (e n).1 (t - csum e n) - n * h else 0

/-- Pieces of depth `h` one after the other. -/
def cat (h : ℝ) (e : ℕ → (ℝ≥0 → ℝ) × ℝ≥0) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun M : ℕ => ∑ n ∈ Finset.range M, catT h e t n

/-- The reversal of the first `N` numbers. -/
def rvf (N n : ℕ) : ℕ := if n < N then N - 1 - n else n

theorem rvf_invol (N : ℕ) : Function.Involutive (rvf N) := fun n => by
  unfold rvf
  by_cases h : n < N
  · rw [ite_eq_left h, ite_eq_left (by omega)]; omega
  · rw [ite_eq_right h, ite_eq_right h]

def Rv (N : ℕ) : Equiv.Perm ℕ := (rvf_invol N).toPerm

theorem Rv_lt {N n : ℕ} (h : n < N) : Rv N n = N - 1 - n := ite_eq_left h
theorem Rv_ge {N n : ℕ} (h : N ≤ n) : Rv N n = n := ite_eq_right (not_lt.2 h)

/-- The path with the first `N` pieces in the opposite order. -/
def Ro (N : ℕ) (h : ℝ) (w : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := cat h fun k => pcs h w (Rv N k)

/-! ## Measurability -/

section
variable {α : Type*} [MeasurableSpace α] {h : α → ℝ} {w : α → ℝ≥0 → ℝ} {e : α → ℕ → (ℝ≥0 → ℝ) × ℝ≥0} {t : α → ℝ≥0}

theorem measurable_tk (hh : Measurable h) (hw : Measurable w) (k : ℕ) : Measurable fun a => tk (h a) (w a) k :=
  measurable_LT.comp (hw.prodMk (hh.const_mul _))

theorem measurable_csum (he : ∀ n, Measurable fun a => (e a n).2) (n : ℕ) : Measurable fun a => csum (e a) n :=
  Finset.measurable_fun_sum _ fun i _ => he i

theorem meas_ev {z : α → ℝ≥0 → ℝ} (hz : Measurable z) (ht : Measurable t) : Measurable fun a => ev (z a) (t a) :=
  measurable_ev.comp (hz.prodMk ht)

theorem measurable_catT (hh : Measurable h) (he1 : ∀ n, Measurable fun a => (e a n).1) (he2 : ∀ n, Measurable fun a => (e a n).2)
    (ht : Measurable t) (n : ℕ) : Measurable fun a => catT (h a) (e a) (t a) n := by
  have h1 := measurable_csum he2 n
  have h2 := measurable_csum he2 (n + 1)
  have h4 : MeasurableSet {a | csum (e a) n < t a} := measurableSet_lt h1 ht
  have h5 : MeasurableSet {a | t a ≤ csum (e a) (n + 1)} := measurableSet_le ht h2
  have h3 : Measurable fun a => ev (e a n).1 (t a - csum (e a) n) := meas_ev (z := fun a => (e a n).1) (he1 n) (ht.sub h1)
  set S : Set α := {a | csum (e a) n < t a} ∩ {a | t a ≤ csum (e a) (n + 1)} with hS
  have h7 : (fun a => catT (h a) (e a) (t a) n) = S.indicator fun a => ev (e a n).1 (t a - csum (e a) n) - n * h a := by
    funext a
    by_cases ha : a ∈ S
    · rw [indicator_of_mem ha]; exact ite_eq_left ha
    · rw [indicator_of_notMem ha]; exact ite_eq_right ha
  rw [h7]
  exact (h3.sub (hh.const_mul _)).indicator (h4.inter h5)

theorem measurable_cat (hh : Measurable h) (he1 : ∀ n, Measurable fun a => (e a n).1) (he2 : ∀ n, Measurable fun a => (e a n).2)
    (ht : Measurable t) : Measurable fun a => cat (h a) (e a) (t a) := by
  have h1 : ∀ M : ℕ, StronglyMeasurable fun a => ∑ n ∈ Finset.range M, catT (h a) (e a) (t a) n := fun M =>
    (Finset.measurable_fun_sum _ fun n _ => measurable_catT hh he1 he2 ht n).stronglyMeasurable
  exact (StronglyMeasurable.limUnder h1).measurable

theorem measurable_pcs1 (hh : Measurable h) (hw : Measurable w) (k : ℕ) : Measurable fun a => (pcs (h a) (w a) k).1 := by
  refine measurable_pi_iff.2 fun u => ?_
  have h1 := measurable_tk hh hw k
  have h2 := measurable_tk hh hw (k + 1)
  have h3 : Measurable fun a => ev (w a) (tk (h a) (w a) k) := measurable_ev.comp (hw.prodMk h1)
  have h4 : Measurable fun a => ev (w a) (tk (h a) (w a) k + min u (tk (h a) (w a) (k + 1) - tk (h a) (w a) k)) :=
    measurable_ev.comp (hw.prodMk (h1.add (measurable_const.min (h2.sub h1))))
  exact h4.sub h3

theorem measurable_pcs2 (hh : Measurable h) (hw : Measurable w) (k : ℕ) : Measurable fun a => (pcs (h a) (w a) k).2 :=
  (measurable_tk hh hw (k + 1)).sub (measurable_tk hh hw k)

theorem measurable_Ro (N : ℕ) (hh : Measurable h) (hw : Measurable w) (ht : Measurable t) :
    Measurable fun a => Ro N (h a) (w a) (t a) :=
  measurable_cat (e := fun a k => pcs (h a) (w a) (Rv N k)) hh (fun _ => measurable_pcs1 hh hw _) (fun _ => measurable_pcs2 hh hw _) ht

end

/-! ## Values -/

theorem csum_succ (e : ℕ → (ℝ≥0 → ℝ) × ℝ≥0) (n : ℕ) : csum e (n + 1) = csum e n + (e n).2 := Finset.sum_range_succ _ _

theorem csum_mono (e : ℕ → (ℝ≥0 → ℝ) × ℝ≥0) : Monotone (csum e) :=
  monotone_nat_of_le_succ fun n => by rw [csum_succ]; exact le_self_add

theorem cat_eq (h : ℝ) (e : ℕ → (ℝ≥0 → ℝ) × ℝ≥0) {n : ℕ} {t : ℝ≥0} (h1 : csum e n < t) (h2 : t ≤ csum e (n + 1)) :
    cat h e t = ev (e n).1 (t - csum e n) - n * h := by
  refine (tendsto_atTop_of_eventually_const (i₀ := n + 1) fun M hM => ?_).limUnder_eq
  rw [Finset.sum_eq_single n]
  · exact ite_eq_left ⟨h1, h2⟩
  · intro m _ hmn
    refine ite_eq_right ?_
    rintro ⟨h3, h4⟩
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact absurd (h1.trans_le (h4.trans (csum_mono e (by omega : m + 1 ≤ n)))) (lt_irrefl _)
    · exact absurd (h3.trans_le (h2.trans (csum_mono e (by omega : n + 1 ≤ m)))) (lt_irrefl _)
  · intro hn
    exact absurd (Finset.mem_range.2 (by omega)) hn

theorem cat_zero (h : ℝ) (e : ℕ → (ℝ≥0 → ℝ) × ℝ≥0) : cat h e 0 = 0 :=
  (tendsto_atTop_of_eventually_const (i₀ := 0) fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right fun hh =>
    absurd hh.1 (not_lt.2 zero_le)).limUnder_eq

/-! ## Regular paths -/

/-- A path which can be cut at all depths. -/
structure Reg (w : ℝ≥0 → ℝ) : Prop where
  cad : IsCadlag w
  up : ∀ t, 0 ≤ jump w t
  zero : w 0 = 0
  unb : ∀ v, ∃ t, w t < v
  dip : Dips w 0 0

section

variable {w : ℝ≥0 → ℝ} (hw : Reg w) {h : ℝ} (hh : 0 < h)
include hw hh

omit hh in
theorem tk_pass (k : ℕ) : IsPass w 0 (-(k * h)) (tk h w k) := by
  rw [tk, LT_eq hw.cad, lineTime_eq]
  obtain ⟨t, ht⟩ := hw.unb (-(k * h))
  exact isPass ⟨t, zero_le, ht⟩

omit hh in
theorem tk_zero : tk h w 0 = 0 := by
  have h1 : IsPass w 0 (-(((0 : ℕ) : ℝ) * h)) 0 := ⟨le_rfl, fun t _ h => absurd h (not_lt.2 zero_le), by simpa using hw.dip⟩
  rw [tk, LT_eq hw.cad, lineTime_eq]
  exact h1.eq

theorem tk_val (k : ℕ) : w (tk h w k) = -(k * h) :=
  (tk_pass hw k).val hw.cad hw.up (by
    rw [hw.zero]
    have : (0 : ℝ) ≤ k * h := by positivity
    linarith)

theorem tk_strict : StrictMono (tk h w) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  by_contra hle
  have h1 := tk_val hw hh k
  have h2 := tk_val hw hh (k + 1)
  rcases (not_lt.1 hle).eq_or_lt with h3 | h3
  · rw [h3, h1] at h2; push_cast at h2; linarith
  · have := (tk_pass hw k).low _ zero_le h3
    rw [h2] at this; push_cast at this; linarith

theorem tk_top (t : ℝ≥0) : ∃ n, t ≤ tk h w n := by
  by_contra hne
  push Not at hne
  have hb : BddAbove (range (tk h w)) := ⟨t, by rintro _ ⟨n, rfl⟩; exact (hne n).le⟩
  set s := ⨆ n, tk h w n with hs
  have hlt : ∀ n, tk h w n < s := fun n => (tk_strict hw hh n.lt_succ_self).trans_le (le_ciSup hb (n + 1))
  have h1 : Tendsto (tk h w) atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_atTop_ciSup (tk_strict hw hh).monotone hb, .of_forall hlt⟩
  have h2 := (tendsto_left hw.cad s).comp h1
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have h4 : Tendsto (fun n : ℕ => w (tk h w n)) atTop atBot := by
    simp_rw [tk_val hw hh]
    exact tendsto_neg_atTop_atBot.comp h3
  exact not_tendsto_nhds_of_tendsto_atBot h4 _ h2

omit hh in
theorem ev_pcs (k : ℕ) (u : ℝ≥0) :
    ev (pcs h w k).1 u = w (tk h w k + min u (tk h w (k + 1) - tk h w k)) - w (tk h w k) := by
  have e : (pcs h w k).1 = fun u => w (tk h w k + min u (tk h w (k + 1) - tk h w k)) - w (tk h w k) := by
    funext u; simp only [pcs, ev_cad hw.cad]
  rw [e]
  refine ev_eq (ContinuousWithinAt.sub ?_ continuousWithinAt_const)
  have hc : ContinuousWithinAt (fun u : ℝ≥0 => tk h w k + min u (tk h w (k + 1) - tk h w k)) (Ici u) u := by fun_prop
  exact (cad_right hw.cad _).comp hc fun v (hv : u ≤ v) => add_le_add_right (min_le_min_right _ hv) _

theorem csum_pcs (n : ℕ) : csum (pcs h w) n = tk h w n := by
  induction n with
  | zero => rw [tk_zero hw]; rfl
  | succ n ih => rw [csum_succ, ih]; exact add_tsub_cancel_of_le ((tk_strict hw hh).monotone n.le_succ)

/-- The pieces together are the path. -/
theorem cat_pcs : cat h (pcs h w) = w := by
  funext t
  rcases eq_zero_or_pos t with rfl | ht
  · rw [cat_zero, hw.zero]
  · obtain ⟨n, hn⟩ := tk_top hw hh t
    obtain ⟨k, -, h1, h2⟩ := exists_blk (tk_zero hw) ht hn
    have e1 : csum (pcs h w) k < t := by rw [csum_pcs hw hh]; exact h1
    have e2 : t ≤ csum (pcs h w) (k + 1) := by rw [csum_pcs hw hh]; exact h2
    rw [cat_eq h _ e1 e2, ev_pcs hw, csum_pcs hw hh, min_eq_left (tsub_le_tsub_right h2 _), add_tsub_cancel_of_le h1.le, tk_val hw hh]
    ring

variable {N : ℕ}

theorem csum_rev {j : ℕ} (hj : j ≤ N) : csum (fun k => pcs h w (Rv N k)) j = tk h w N - tk h w (N - j) := by
  have hm := (tk_strict hw hh).monotone
  induction j with
  | zero => simp [csum]
  | succ j ih =>
    rw [csum_succ, ih (by omega), Rv_lt (by omega)]
    show _ + (tk h w (N - 1 - j + 1) - tk h w (N - 1 - j)) = _
    have e1 : N - 1 - j + 1 = N - j := by omega
    have e2 : N - (j + 1) = N - 1 - j := by omega
    rw [e1, e2]
    exact tsub_add_tsub_cancel (hm (by omega)) (hm (by omega))

theorem csum_rev' {n : ℕ} (hn : N ≤ n) : csum (fun k => pcs h w (Rv N k)) n = tk h w n := by
  induction n, hn using Nat.le_induction with
  | base => rw [csum_rev hw hh le_rfl]; simp [tk_zero hw]
  | succ n hn ih =>
    rw [csum_succ, ih, Rv_ge hn]
    exact add_tsub_cancel_of_le ((tk_strict hw hh).monotone n.le_succ)

omit hw hh in
theorem Ro_zero : Ro N h w 0 = 0 := cat_zero _ _

/-- The reversed path, read through the time map. -/
theorem Ro_blk {k : ℕ} (hk : k < N) {t : ℝ≥0} (h1 : tk h w k < t) (h2 : t ≤ tk h w (k + 1)) :
    Ro N h w (swp (tk h w) N t) = w t + (2 * k + 1 - N) * h := by
  have hm := (tk_strict hw hh).monotone
  obtain ⟨h3, h4⟩ := swp_mem hm hk h1 h2
  have e1 : N - (N - 1 - k) = k + 1 := by omega
  have e2 : N - (N - 1 - k + 1) = k := by omega
  have e3 : N - 1 - (N - 1 - k) = k := by omega
  have c1 := csum_rev hw hh (N := N) (j := N - 1 - k) (by omega)
  have c2 := csum_rev hw hh (N := N) (j := N - 1 - k + 1) (by omega)
  rw [e1] at c1
  rw [e2] at c2
  rw [Ro, cat_eq h _ (n := N - 1 - k) (c1 ▸ h3) (c2 ▸ h4), c1, Rv_lt (by omega), e3, ev_pcs hw, swp_blk hm hk h1 h2,
    add_tsub_cancel_left, min_eq_left (tsub_le_tsub_right h2 _), add_tsub_cancel_of_le h1.le, tk_val hw hh]
  have : ((N - 1 - k : ℕ) : ℝ) = N - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [this]
  ring

/-- After the passage of `N h` nothing changes. -/
theorem Ro_after (hN : 1 ≤ N) {t : ℝ≥0} (ht : tk h w N ≤ t) : Ro N h w t = w t := by
  have hm := (tk_strict hw hh).monotone
  rcases ht.eq_or_lt with rfl | hlt
  · have h1 := Ro_blk hw hh (N := N) (k := 0) (by omega) (t := tk h w 1) ((tk_strict hw hh) Nat.zero_lt_one) le_rfl
    have h2 : swp (tk h w) N (tk h w 1) = tk h w N := by
      rw [swp_blk hm (k := 0) (by omega) ((tk_strict hw hh) Nat.zero_lt_one) le_rfl, tk_zero hw, tsub_zero]
      exact tsub_add_cancel_of_le (hm hN)
    rw [h2] at h1
    rw [h1, tk_val hw hh, tk_val hw hh]
    push_cast; ring
  · obtain ⟨n, hn⟩ := tk_top hw hh t
    obtain ⟨k, -, h1, h2⟩ := exists_blk (tk_zero hw) (zero_le.trans_lt hlt) hn
    have hk : N ≤ k := by
      by_contra hk
      exact absurd (hlt.trans_le (h2.trans (hm (by omega : k + 1 ≤ N)))) (lt_irrefl _)
    have c1 := csum_rev' hw hh hk
    have c2 := csum_rev' hw hh (hk.trans k.le_succ)
    rw [Ro, cat_eq h _ (n := k) (c1 ▸ h1) (c2 ▸ h2), c1, Rv_ge hk, ev_pcs hw,
      min_eq_left (tsub_le_tsub_right h2 _), add_tsub_cancel_of_le h1.le, tk_val hw hh]
    ring

end

end MoT.S33M2
