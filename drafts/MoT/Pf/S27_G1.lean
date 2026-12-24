import MoT.LevGood
import MoT.SfcTree
import MoT.Pf.S27_F5

/-!
# 27.G1: links of the plane path and zero distance of the looptrees

`docs/reading/sections-27-28.md`, node G1. Deterministic. `z j` is the coordinate of colour `j`, `F` the retained set,
`ℓ` its clock, `(T_{v-}, T_v) = (invL ℓ v, invR ℓ v)` the gaps, `x^j_v = z^j(T_v)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MoT.Lev
open MoT.Sfc (treeRel)
open IGBlueprint (Side)
open scoped NNReal

namespace MoT.Sec27G1

/-- `a ~ b` for the tree of the path `w` on `[0, oo)`: equal values, and nowhere below them in between. -/
def Linked (w : ℝ≥0 → ℝ) (a b : ℝ≥0) : Prop := ((a : ℝ), (b : ℝ)) ∈ treeRel fun u => w u.toNNReal

/-- The path of colour `j` in the clock of the retained set: `x^j_v = z^j(T_v)`. -/
def recPath (z : Side → ℝ≥0 → ℝ) (ℓ : ℝ≥0 → ℝ≥0) (j : Side) : ℝ≥0 → ℝ := fun v => z j (invR ℓ v)

/-- The hypotheses of the node: a continuous plane path, a retained set with its clock, what happens in each gap
`(T_{v-}, T_v)`, and good paths in the clock. -/
structure IsCut (z : Side → ℝ≥0 → ℝ) (F : Set ℝ≥0) (ℓ : ℝ≥0 → ℝ≥0) : Prop where
  cont : ∀ j, Continuous (z j)
  clock : IsClock F ℓ
  zero_mem : (0 : ℝ≥0) ∈ F
  /-- inside a gap both coordinates are above their values at the opening -/
  above : ∀ v j, ∀ u ∈ Ioo (invL ℓ v) (invR ℓ v), z j (invL ℓ v) < z j u
  /-- one coordinate returns to its value at the opening, the other ends higher -/
  ends : ∀ v, invL ℓ v < invR ℓ v →
    ∃ i : Side, z i (invR ℓ v) = z i (invL ℓ v) ∧ z i.opp (invL ℓ v) < z i.opp (invR ℓ v)
  good : ∀ j, IsGoodPath (recPath z ℓ j)

end MoT.Sec27G1

namespace MoT.Pf.S27_G1

open MoT.Sec27G1
open MoT.Pf.S27_F5 (le_leftLim leftLim_le leftLim_zero circleTime_spec infOn_le le_infOn infOn_le_leftLim)

/-! ## The clock -/

section Clock

variable {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0}

theorem exists_gt (h : IsClock F ℓ) (v : ℝ≥0) : {t | v < ℓ t}.Nonempty :=
  (h.top.eventually_gt_atTop v).exists

theorem exists_ge (h : IsClock F ℓ) (v : ℝ≥0) : {t | v ≤ ℓ t}.Nonempty :=
  (h.top.eventually_ge_atTop v).exists

theorem clock_invL (h : IsClock F ℓ) (v : ℝ≥0) : ℓ (invL ℓ v) = v := by
  have hmem : invL ℓ v ∈ {t | v ≤ ℓ t} :=
    (isClosed_le continuous_const h.cont).csInf_mem (exists_ge h v) (OrderBot.bddBelow _)
  refine le_antisymm ?_ hmem
  obtain ⟨t, ht, htv⟩ : v ∈ ℓ '' Icc 0 (invL ℓ v) :=
    intermediate_value_Icc zero_le h.cont.continuousOn ⟨by rw [h.zero]; exact zero_le, hmem⟩
  have : invL ℓ v ≤ t := csInf_le (OrderBot.bddBelow _) htv.ge
  rw [← le_antisymm ht.2 this, htv]

theorem invL_le_iff (h : IsClock F ℓ) {v t : ℝ≥0} : invL ℓ v ≤ t ↔ v ≤ ℓ t :=
  ⟨fun ht => (clock_invL h v).symm.le.trans (h.mono ht), fun ht => csInf_le (OrderBot.bddBelow _) ht⟩

theorem le_invR_iff (h : IsClock F ℓ) {v t : ℝ≥0} : t ≤ invR ℓ v ↔ ℓ t ≤ v := by
  constructor
  · intro ht
    refine (h.mono ht).trans ?_
    by_contra hc
    rw [not_le] at hc
    obtain ⟨s, hs, hsv⟩ : ∃ s ∈ Ico 0 (invR ℓ v), v < ℓ s := by
      obtain ⟨c, hvc, hc'⟩ := exists_between hc
      obtain ⟨s, hs, hsc⟩ : c ∈ ℓ '' Icc 0 (invR ℓ v) :=
        intermediate_value_Icc zero_le h.cont.continuousOn ⟨by rw [h.zero]; exact zero_le, hc'.le⟩
      refine ⟨s, ⟨zero_le, hs.2.lt_of_ne fun e => ?_⟩, hsc ▸ hvc⟩
      rw [e] at hsc
      exact hc'.ne' hsc
    exact (csInf_le (OrderBot.bddBelow _) (show s ∈ {t | v < ℓ t} from hsv)).not_gt hs.2
  · intro ht
    refine le_csInf (exists_gt h v) fun s hs => ?_
    by_contra hc
    exact ((h.mono (not_le.1 hc).le).trans ht).not_gt hs

theorem clock_invR (h : IsClock F ℓ) (v : ℝ≥0) : ℓ (invR ℓ v) = v := by
  refine le_antisymm ((le_invR_iff h).1 le_rfl) ?_
  have hsub : {t | v < ℓ t} ⊆ {t | v ≤ ℓ t} := fun t (ht : v < ℓ t) => ht.le
  have : invR ℓ v ∈ closure {t | v < ℓ t} := csInf_mem_closure (exists_gt h v) (OrderBot.bddBelow _)
  exact (closure_minimal hsub (isClosed_le continuous_const h.cont)) this

theorem invL_le_invR (h : IsClock F ℓ) (v : ℝ≥0) : invL ℓ v ≤ invR ℓ v :=
  (invL_le_iff h).2 (clock_invR h v).ge

theorem invR_lt_invL (h : IsClock F ℓ) {v w : ℝ≥0} (hvw : v < w) : invR ℓ v < invL ℓ w := by
  refine h.mono.reflect_lt ?_
  rwa [clock_invR h, clock_invL h]

theorem invR_mono (h : IsClock F ℓ) {v w : ℝ≥0} (hvw : v ≤ w) : invR ℓ v ≤ invR ℓ w :=
  (le_invR_iff h).2 ((clock_invR h v).le.trans hvw)

theorem invL_zero (h : IsClock F ℓ) : invL ℓ 0 = 0 :=
  le_antisymm ((invL_le_iff h).2 zero_le) zero_le

theorem invR_zero (h : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) : invR ℓ 0 = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) zero_le
  have := (h.supp 0).1 h0 ε hε
  rw [zero_tsub, zero_add, h.zero] at this
  exact csInf_le (OrderBot.bddBelow _) this

/-- Every time lies in the closed gap of its own level. -/
theorem mem_level (h : IsClock F ℓ) (t : ℝ≥0) : invL ℓ (ℓ t) ≤ t ∧ t ≤ invR ℓ (ℓ t) :=
  ⟨(invL_le_iff h).2 le_rfl, (le_invR_iff h).2 le_rfl⟩

theorem clock_of_mem_Ioo (h : IsClock F ℓ) {v u : ℝ≥0} (hu : u ∈ Ioo (invL ℓ v) (invR ℓ v)) : ℓ u = v :=
  le_antisymm ((le_invR_iff h).1 hu.2.le) ((invL_le_iff h).1 hu.1.le)

theorem invL_mem (h : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) (v : ℝ≥0) : invL ℓ v ∈ F := by
  rcases eq_zero_or_pos (invL ℓ v) with e | e
  · rwa [e]
  refine (h.supp _).2 fun ε hε => ?_
  have h1 : ℓ (invL ℓ v - ε) < v := by
    by_contra hc
    exact ((invL_le_iff h).2 (not_lt.1 hc)).not_gt (tsub_lt_self e hε)
  exact h1.trans_le ((clock_invL h v).symm.le.trans (h.mono le_self_add))

theorem invR_mem (h : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) (v : ℝ≥0) : invR ℓ v ∈ F := by
  refine (h.supp _).2 fun ε hε => ?_
  have h1 : v < ℓ (invR ℓ v + ε) := by
    by_contra hc
    exact ((le_invR_iff h).2 (not_lt.1 hc)).not_gt (lt_add_of_pos_right _ hε)
  exact ((h.mono tsub_le_self).trans_eq (clock_invR h v)).trans_lt h1

theorem tendsto_invR_left (h : IsClock F ℓ) {v : ℝ≥0} (hv : 0 < v) : Tendsto (invR ℓ) (𝓝[<] v) (𝓝 (invL ℓ v)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hcv : ℓ c < v := by
      by_contra hh
      exact ((invL_le_iff h).2 (not_lt.1 hh)).not_gt hc
    filter_upwards [Ioo_mem_nhdsLT hcv] with w hw
    by_contra hh
    have := h.mono (not_lt.1 hh)
    rw [clock_invR h] at this
    exact this.not_gt hw.1
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (invR_lt_invL h hw).trans hc

end Clock

/-! ## Links -/

theorem linked_iff {w : ℝ≥0 → ℝ} {a b : ℝ≥0} : Linked w a b ↔ w a = w b ∧ ∀ u ∈ uIcc a b, w a ≤ w u := by
  unfold Linked treeRel
  simp only [mem_setOf_eq, Real.toNNReal_coe]
  refine and_congr_right fun _ => ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · have hu' : (u : ℝ) ∈ uIcc (a : ℝ) b := by
      rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
    have := h u hu'
    rwa [Real.toNNReal_coe] at this
  · have h0 : (0 : ℝ) ≤ u := (le_min a.coe_nonneg b.coe_nonneg).trans hu.1
    refine h u.toNNReal ?_
    rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine mem_uIcc.2 (Or.inl ⟨?_, ?_⟩) <;> rw [← NNReal.coe_le_coe, Real.coe_toNNReal u h0] <;> assumption
    · refine mem_uIcc.2 (Or.inr ⟨?_, ?_⟩) <;> rw [← NNReal.coe_le_coe, Real.coe_toNNReal u h0] <;> assumption

theorem linked_of_le {w : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b) :
    Linked w a b ↔ w a = w b ∧ ∀ u ∈ Icc a b, w a ≤ w u := by
  rw [linked_iff, uIcc_of_le hab]

theorem Linked.symm' {w : ℝ≥0 → ℝ} {a b : ℝ≥0} (h : Linked w a b) : Linked w b a := by
  rw [linked_iff] at h ⊢
  exact ⟨h.1.symm, fun u hu => h.1 ▸ h.2 u (uIcc_comm a b ▸ hu)⟩

theorem Linked.trans' {w : ℝ≥0 → ℝ} {a b c : ℝ≥0} (h : Linked w a b) (h' : Linked w b c) : Linked w a c := by
  rw [linked_iff] at h h' ⊢
  refine ⟨h.1.trans h'.1, fun u hu => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := b) hu with hu | hu
  · exact h.2 u hu
  · exact h.1.le.trans (h'.2 u hu)

/-! ## The cut -/

variable {z : Side → ℝ≥0 → ℝ} {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0}

theorem leftLim_rec (hz : IsCut z F ℓ) (j : Side) (v : ℝ≥0) :
    Function.leftLim (recPath z ℓ j) v = z j (invL ℓ v) := by
  rcases eq_zero_or_pos v with rfl | hv
  · rw [leftLim_zero, invL_zero hz.clock]
    simp only [recPath, invR_zero hz.clock hz.zero_mem]
  · have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
    exact leftLim_eq_of_tendsto (((hz.cont j).tendsto _).comp (tendsto_invR_left hz.clock hv))

theorem jump_rec (hz : IsCut z F ℓ) (j : Side) (v : ℝ≥0) :
    jump (recPath z ℓ j) v = z j (invR ℓ v) - z j (invL ℓ v) := by
  unfold jump
  rw [leftLim_rec hz]
  rfl

theorem gap_of_jump (hz : IsCut z F ℓ) {j : Side} {r : ℝ≥0} (hr : r ∈ jumps (recPath z ℓ j)) : invL ℓ r < invR ℓ r := by
  have hr' : 0 < jump (recPath z ℓ j) r := hr
  rw [jump_rec hz] at hr'
  refine (invL_le_invR hz.clock r).lt_of_ne fun e => ?_
  rw [e, sub_self] at hr'
  exact lt_irrefl _ hr'

theorem g1_record (hz : IsCut z F ℓ) :
    (∀ j v, Function.leftLim (recPath z ℓ j) v = z j (invL ℓ v)) ∧
      (∀ j, ∀ r ∈ jumps (recPath z ℓ j), invL ℓ r < invR ℓ r) ∧
      ∀ r, r ∈ jumps (recPath z ℓ .left) → r ∉ jumps (recPath z ℓ .right) := by
  refine ⟨leftLim_rec hz, fun j r hr => gap_of_jump hz hr, fun r hL hR => ?_⟩
  obtain ⟨i, hi, _⟩ := hz.ends r (gap_of_jump hz hL)
  have key : r ∈ jumps (recPath z ℓ i) := by cases i <;> assumption
  have : 0 < jump (recPath z ℓ i) r := key
  rw [jump_rec hz, hi, sub_self] at this
  exact lt_irrefl _ this

/-- The closing end of a gap is not below the opening. -/
theorem ends_le (hz : IsCut z F ℓ) (j : Side) (v : ℝ≥0) : z j (invL ℓ v) ≤ z j (invR ℓ v) := by
  rcases (invL_le_invR hz.clock v).eq_or_lt with e | e
  · rw [e]
  obtain ⟨i, hi, hlt⟩ := hz.ends v e
  have : j = i ∨ j = i.opp := by cases i <;> cases j <;> simp [Side.opp]
  rcases this with rfl | rfl
  · exact hi.ge
  · exact hlt.le

/-- Every time is at or above the value at the opening of its level. -/
theorem opening_le (hz : IsCut z F ℓ) (j : Side) (u : ℝ≥0) : z j (invL ℓ (ℓ u)) ≤ z j u := by
  obtain ⟨h1, h2⟩ := mem_level hz.clock u
  rcases h1.eq_or_lt with e | e
  · rw [e]
  rcases h2.eq_or_lt with e' | e'
  · exact (ends_le hz j (ℓ u)).trans_eq (congrArg (z j) e'.symm)
  exact (hz.above _ j u ⟨e, e'⟩).le

/-- Levels after `r` and up to `t` stay above a bound which `x^j` keeps on `[r, t)`. -/
theorem le_of_level (hz : IsCut z F ℓ) (j : Side) {r t u : ℝ≥0} {c : ℝ}
    (h : ∀ v ∈ Ico r t, c ≤ recPath z ℓ j v) (hr : r < ℓ u) (ht : ℓ u ≤ t) : c ≤ z j u := by
  refine le_trans ?_ (opening_le hz j u)
  rw [← leftLim_rec hz]
  exact le_leftLim (hz.good j) hr fun v hv => h v ⟨hv.1, hv.2.trans_le ht⟩

theorem g1_access (hz : IsCut z F ℓ) (j : Side) {s t : ℝ≥0} (hst : s < t) :
    Linked (z j) (invL ℓ s) (invL ℓ t) ↔ loopDist (recPath z ℓ j) s t = 0 := by
  have hx := hz.good j
  have hab : invL ℓ s ≤ invL ℓ t := (invL_le_invR hz.clock s).trans (invR_lt_invL hz.clock hst).le
  rw [linked_of_le hab, MoT.Pf.S27_F5.f5_zero hx hst, leftLim_rec hz, leftLim_rec hz]
  refine and_congr_right fun he => ⟨fun h => ?_, fun h u hu => ?_⟩
  · refine le_antisymm (le_infOn hst.le fun v hv => ?_) ?_
    · rw [← he]
      rcases hv.2.eq_or_lt with e | e
      · rw [e, he, ← leftLim_rec hz]
        exact leftLim_le hx t
      · exact h _ ⟨(invL_le_invR hz.clock s).trans (invR_mono hz.clock hv.1), (invR_lt_invL hz.clock e).le⟩
    · rw [← leftLim_rec hz]
      exact infOn_le_leftLim hx hst le_rfl
  · have hs : s ≤ ℓ u := (invL_le_iff hz.clock).1 hu.1
    have ht : ℓ u ≤ t := (hz.clock.mono hu.2).trans_eq (clock_invL hz.clock t)
    rcases hs.eq_or_lt with e | e
    · rw [e]
      exact opening_le hz j u
    · refine le_of_level hz j (fun v hv => ?_) e ht
      rw [he, h]
      exact infOn_le hx hv.1 hv.2.le

theorem g1_retained (hz : IsCut z F ℓ) (j : Side) {s t a b : ℝ≥0} (hst : s < t)
    (ha : a = invL ℓ s ∨ a = invR ℓ s) (hb : b = invL ℓ t ∨ b = invR ℓ t) (hab : Linked (z j) a b) :
    loopDist (recPath z ℓ j) s t = 0 := by
  have hx := hz.good j
  have hsL := invL_le_invR hz.clock s
  have htL := invL_le_invR hz.clock t
  have hgap := invR_lt_invL hz.clock hst
  have hsa : invL ℓ s ≤ a ∧ a ≤ invR ℓ s := by
    rcases ha with rfl | rfl
    exacts [⟨le_rfl, hsL⟩, ⟨hsL, le_rfl⟩]
  have htb : invL ℓ t ≤ b := by
    rcases hb with rfl | rfl
    exacts [le_rfl, htL]
  have hab' : a ≤ b := hsa.2.trans (hgap.le.trans htb)
  obtain ⟨heq, hmin⟩ := (linked_of_le hab').1 hab
  have ht : z j (invL ℓ t) = z j a := by
    refine le_antisymm ?_ (hmin _ ⟨hsa.2.trans hgap.le, htb⟩)
    rcases hb with rfl | rfl
    exacts [heq.ge, (ends_le hz j t).trans_eq heq.symm]
  have hs : z j (invL ℓ s) = z j a := by
    rcases ha with rfl | rfl
    · rfl
    refine le_antisymm (ends_le hz j s) (not_lt.1 fun hlt => ?_)
    have hr : s ∈ jumps (recPath z ℓ j) := by
      change 0 < jump (recPath z ℓ j) s
      rw [jump_rec hz]
      linarith
    have hpos : 0 < (t - s) / 2 := div_pos (tsub_pos_of_lt hst) two_pos
    have hlt' : s + (t - s) / 2 < t := by
      calc s + (t - s) / 2 < s + (t - s) := by gcongr; exact NNReal.half_lt_self (tsub_pos_of_lt hst).ne'
        _ = t := add_tsub_cancel_of_le hst.le
    obtain ⟨_, ⟨v, hv, rfl⟩, hlow⟩ := exists_lt_of_csInf_lt
      ((nonempty_Icc.2 le_self_add).image _) (hx.fall s hr _ hpos)
    have hvt : v < t := hv.2.trans_lt hlt'
    exact hlow.not_ge (hmin _ ⟨invR_mono hz.clock hv.1, (invR_lt_invL hz.clock hvt).le.trans htb⟩)
  refine (g1_access hz j hst).1 ((linked_of_le (hsL.trans hgap.le)).2 ⟨hs.trans ht.symm, fun u hu => ?_⟩)
  rw [hs]
  rcases le_or_gt a u with h | h
  · exact hmin u ⟨h, hu.2.trans htb⟩
  · have hu' : ℓ u = s :=
      le_antisymm ((le_invR_iff hz.clock).1 (h.le.trans hsa.2)) ((invL_le_iff hz.clock).1 hu.1)
    have := opening_le hz j u
    rwa [hu', hs] at this

/-- The passage time of a circle: the retained access there is at the level, and everything on the way is above it. -/
theorem passage_access (hz : IsCut z F ℓ) (j : Side) {r : ℝ≥0} {h : ℝ} (h0 : 0 < h)
    (h1 : h < jump (recPath z ℓ j) r) :
    r < circleTime (recPath z ℓ j) r h ∧
      z j (invL ℓ (circleTime (recPath z ℓ j) r h)) = z j (invL ℓ r) + h ∧
      ∀ v ∈ Ico r (circleTime (recPath z ℓ j) r h), z j (invL ℓ r) + h ≤ recPath z ℓ j v := by
  have hx := hz.good j
  obtain ⟨_, hrτ, hxτ, hiτ⟩ := circleTime_spec hx (r := r) ⟨h0.le, h1.le⟩
  rw [leftLim_rec hz] at hxτ hiτ
  set τ := circleTime (recPath z ℓ j) r h with hτ
  have hbefore : ∀ v ∈ Ico r τ, z j (invL ℓ r) + h ≤ recPath z ℓ j v :=
    fun v hv => hiτ ▸ infOn_le hx hv.1 hv.2.le
  have hlt : r < τ := by
    refine hrτ.lt_of_ne fun e => ?_
    rw [← e] at hxτ
    rw [jump_rec hz] at h1
    simp only [recPath] at hxτ
    linarith
  refine ⟨hlt, ?_, hbefore⟩
  rw [← leftLim_rec hz]
  refine le_antisymm ?_ (le_leftLim hx hlt hbefore)
  exact (leftLim_le hx τ).trans_eq hxτ

theorem g1_circle (hz : IsCut z F ℓ) (j : Side) {r : ℝ≥0} (hr : r ∈ jumps (recPath z ℓ j)) {h : ℝ}
    (h0 : 0 < h) (h1 : h < jump (recPath z ℓ j) r) :
    ∃ u, IsGreatest {u | u ∈ Icc (invL ℓ r) (invR ℓ r) ∧ z j u = z j (invL ℓ r) + h} u ∧
      u ∈ Ioo (invL ℓ r) (invR ℓ r) ∧
      Linked (z j) u (invL ℓ (circleTime (recPath z ℓ j) r h)) := by
  have hLR := invL_le_invR hz.clock r
  have h1' := h1
  rw [jump_rec hz] at h1'
  set S := {u | u ∈ Icc (invL ℓ r) (invR ℓ r) ∧ z j u = z j (invL ℓ r) + h} with hS
  have hcomp : IsCompact S :=
    (isCompact_Icc (a := invL ℓ r) (b := invR ℓ r)).inter_right
      (isClosed_eq (hz.cont j) (continuous_const (y := z j (invL ℓ r) + h)))
  have hne : S.Nonempty := by
    obtain ⟨u, hu, he⟩ : z j (invL ℓ r) + h ∈ z j '' Icc (invL ℓ r) (invR ℓ r) :=
      intermediate_value_Icc hLR (hz.cont j).continuousOn ⟨by linarith, by linarith⟩
    exact ⟨u, hu, he⟩
  obtain ⟨u, hu⟩ := hcomp.exists_isGreatest hne
  obtain ⟨⟨huI, hue⟩, hmax⟩ := hu
  have huL : invL ℓ r < u := by
    refine huI.1.lt_of_ne fun e => ?_
    rw [← e] at hue
    linarith
  have huR : u < invR ℓ r := by
    refine huI.2.lt_of_ne fun e => ?_
    rw [e] at hue
    linarith
  obtain ⟨hlt, hval, hbefore⟩ := passage_access hz j h0 h1
  set τ := circleTime (recPath z ℓ j) r h with hτ
  have hRτ : invR ℓ r < invL ℓ τ := invR_lt_invL hz.clock hlt
  refine ⟨u, ⟨⟨huI, hue⟩, hmax⟩, ⟨huL, huR⟩, (linked_of_le (huR.trans hRτ).le).2 ⟨hue.trans hval.symm, fun w hw => ?_⟩⟩
  rw [hue]
  rcases le_or_gt w (invR ℓ r) with hwR | hwR
  · by_contra hc
    rw [not_le] at hc
    obtain ⟨p, hp, hpe⟩ : z j (invL ℓ r) + h ∈ z j '' Icc w (invR ℓ r) :=
      intermediate_value_Icc hwR (hz.cont j).continuousOn ⟨hc.le, by linarith⟩
    have hpu : p ≤ u := hmax ⟨⟨huI.1.trans (hw.1.trans hp.1), hp.2⟩, hpe⟩
    have hwu : w = u := le_antisymm (hp.1.trans hpu) hw.1
    rw [hwu, hue] at hc
    exact lt_irrefl _ hc
  · refine le_of_level hz j hbefore ?_ ((hz.clock.mono hw.2).trans_eq (clock_invL hz.clock τ))
    by_contra hc
    exact ((le_invR_iff hz.clock).2 (not_lt.1 hc)).not_gt hwR

theorem g1_out (hz : IsCut z F ℓ) (j : Side) {r u b : ℝ≥0}
    (hsuf : ∀ w ∈ Ioo (invL ℓ r) (invR ℓ r), (∀ v ∈ Icc w (invR ℓ r), z j w ≤ z j v) → z j w < z j (invR ℓ r))
    (hu : u ∈ Ioo (invL ℓ r) (invR ℓ r)) (hb : b ∉ Ioo (invL ℓ r) (invR ℓ r)) (hub : Linked (z j) u b) :
    r ∈ jumps (recPath z ℓ j) ∧ invR ℓ r < b ∧ b ∈ F ∧
      z j u - z j (invL ℓ r) ∈ Ioo 0 (jump (recPath z ℓ j) r) ∧
      ℓ b ≤ circleTime (recPath z ℓ j) r (z j u - z j (invL ℓ r)) ∧
      Linked (z j) b (invL ℓ (circleTime (recPath z ℓ j) r (z j u - z j (invL ℓ r)))) ∧
      Linked (z j) u (invL ℓ (circleTime (recPath z ℓ j) r (z j u - z j (invL ℓ r)))) := by
  have hx := hz.good j
  have habove : z j (invL ℓ r) < z j u := hz.above r j u hu
  obtain ⟨heq, hmin⟩ := linked_iff.1 hub
  have hub' : u < b := by
    refine lt_of_not_ge fun hbu => ?_
    have hbL : b ≤ invL ℓ r := by
      refine le_of_not_gt fun h => hb ⟨h, hbu.trans_lt hu.2⟩
    exact (hmin _ (mem_uIcc.2 (Or.inr ⟨hbL, hu.1.le⟩))).not_gt habove
  rw [uIcc_of_le hub'.le] at hmin
  have hRb : invR ℓ r ≤ b := le_of_not_gt fun h => hb ⟨hu.1.trans hub', h⟩
  have hlt : z j u < z j (invR ℓ r) := hsuf u hu fun v hv => hmin v ⟨hv.1, hv.2.trans hRb⟩
  have hRb' : invR ℓ r < b := hRb.lt_of_ne fun e => hlt.ne (heq.trans (congrArg (z j) e.symm))
  set h := z j u - z j (invL ℓ r) with hh
  have hc : z j (invL ℓ r) + h = z j u := by rw [hh]; ring
  have h0 : 0 < h := sub_pos.2 habove
  have h1 : h < jump (recPath z ℓ j) r := by
    rw [jump_rec hz]
    linarith
  have hrt : r < ℓ b := lt_of_not_ge fun h => ((le_invR_iff hz.clock).2 h).not_gt hRb'
  obtain ⟨htL, htR⟩ := mem_level hz.clock b
  have hend : b = invL ℓ (ℓ b) ∨ b = invR ℓ (ℓ b) := by
    rcases htL.eq_or_lt with e | e
    · exact Or.inl e.symm
    rcases htR.eq_or_lt with e' | e'
    · exact Or.inr e'
    refine absurd (hz.above _ j b ⟨e, e'⟩) (not_lt.2 ?_)
    rw [← heq]
    exact hmin _ ⟨hu.2.le.trans (invR_lt_invL hz.clock hrt).le, e.le⟩
  have hbF : b ∈ F := by
    rcases hend with e | e <;> rw [e]
    exacts [invL_mem hz.clock hz.zero_mem _, invR_mem hz.clock hz.zero_mem _]
  have hupto : ∀ v ∈ Icc r (ℓ b), z j (invL ℓ r) + h ≤ recPath z ℓ j v := by
    intro v hv
    rw [hc]
    have huv : u ≤ invR ℓ v := hu.2.le.trans (invR_mono hz.clock hv.1)
    rcases hv.2.eq_or_lt with e | e
    · change z j u ≤ z j (invR ℓ v)
      rw [e, heq]
      rcases hend with e' | e'
      · exact (congrArg (z j) e').trans_le (ends_le hz j _)
      · exact (congrArg (z j) e').le
    · exact hmin _ ⟨huv, (invR_lt_invL hz.clock e).le.trans htL⟩
  have htτ : ℓ b ≤ circleTime (recPath z ℓ j) r h := by
    obtain ⟨hne, _⟩ := circleTime_spec hx (r := r) ⟨h0.le, h1.le⟩
    refine le_csInf hne fun v hv => le_of_not_gt fun hvt => ?_
    have := hv.2
    rw [leftLim_rec hz] at this
    exact this.not_ge (hupto v ⟨hv.1, hvt.le⟩)
  obtain ⟨hrτ, hval, hbefore⟩ := passage_access hz j h0 h1
  set τ := circleTime (recPath z ℓ j) r h with hτ
  have huτ : u ≤ invL ℓ τ := hu.2.le.trans (invR_lt_invL hz.clock hrτ).le
  have huT : Linked (z j) u (invL ℓ τ) := by
    refine (linked_of_le huτ).2 ⟨by rw [hval, hc], fun w hw => ?_⟩
    rcases le_or_gt w b with hwb | hwb
    · exact hmin w ⟨hw.1, hwb⟩
    · rw [← hc]
      refine le_of_level hz j hbefore (hrt.trans_le (hz.clock.mono hwb.le))
        ((hz.clock.mono hw.2).trans_eq (clock_invL hz.clock τ))
  refine ⟨?_, hRb', hbF, ⟨h0, h1⟩, htτ, Linked.trans' (Linked.symm' hub) huT, huT⟩
  exact h0.trans h1

theorem g1_test : IsCut (fun _ t => -(t : ℝ)) univ id := by
  have hR : ∀ v : ℝ≥0, invR id v = v := fun v => csInf_Ioi
  have hL : ∀ v : ℝ≥0, invL id v = v := fun v => csInf_Ici
  refine ⟨fun _ => by fun_prop, ⟨continuous_id, monotone_id, rfl, tendsto_id, fun t => ?_⟩, mem_univ _,
    fun v j u hu => ?_, fun v hv => ?_, fun j => ?_⟩
  · exact ⟨fun _ ε hε => tsub_le_self.trans_lt (lt_add_of_pos_right t hε), fun _ => mem_univ _⟩
  · rw [hL, hR] at hu
    exact absurd (hu.1.trans hu.2) (lt_irrefl _)
  · rw [hL, hR] at hv
    exact absurd hv (lt_irrefl _)
  · have : recPath (fun (_ : Side) (t : ℝ≥0) => -(t : ℝ)) id j = fun t : ℝ≥0 => -(t : ℝ) := funext fun v => by simp only [recPath, hR]
    rw [this]
    exact isGoodPath_neg

end MoT.Pf.S27_G1
