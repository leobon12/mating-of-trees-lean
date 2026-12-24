import MoT.S32LMA
import MoT.S32L6CI
import MoT.S32L1AA
import MoT.S32L6CJ

/-!
# 32.L6b, part C: the list of all jumps of one path is the concatenation of the records

One path only: `y` is a `LadderPath` and a `JumpPath`, `ℓ` a clock of its zero set, and `T_v` is the sum of the lifetimes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32LM

open MoT.Lev MoT.Sk31 MoT.S32L6C

variable {y : ℝ≥0 → ℝ} {ℓ : ℝ≥0 → ℝ≥0} {F : Set ℝ≥0}

theorem JumpPath.nice (h : JumpPath y) : S32L1A.Nice y :=
  S32L1A.nice_of_neg (h.cadlag.continuous_comp continuous_neg) fun t => by
    rw [jump_neg h.cadlag]; exact neg_nonneg.2 (h.down t)

/-! ## Labels and gaps -/

theorem invL_le (v t : ℝ≥0) (h : v ≤ ℓ t) : invL ℓ v ≤ t := csInf_le (OrderBot.bddBelow {t | v ≤ ℓ t}) h

theorem le_invR (hc : IsClock F ℓ) (t : ℝ≥0) : t ≤ invR ℓ (ℓ t) :=
  le_csInf (hc.top.eventually_gt_atTop (ℓ t)).exists fun _ hs => (hc.mono.reflect_lt hs).le

theorem invR_mem (hc : IsClock F ℓ) (v : ℝ≥0) : invR ℓ v ∈ F := by
  refine (hc.supp _).2 fun ε hε => ?_
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt (hc.top.eventually_gt_atTop v).exists (lt_add_of_pos_right (invR ℓ v) hε)
  exact ((hc.mono tsub_le_self).trans (clock_inv hc v).le).trans_lt (lt_of_lt_of_le hs (hc.mono hs'.le))

theorem clock_invL (hc : IsClock F ℓ) (v : ℝ≥0) : v ≤ ℓ (invL ℓ v) :=
  (isClosed_le continuous_const hc.cont : IsClosed {t | v ≤ ℓ t}).csInf_mem (hc.top.eventually_ge_atTop v).exists (OrderBot.bddBelow _)

theorem invL_mem (hc : IsClock F ℓ) (h0 : 0 ∈ F) (v : ℝ≥0) : invL ℓ v ∈ F := by
  rcases eq_or_ne (invL ℓ v) 0 with h | h
  · rwa [h]
  refine (hc.supp _).2 fun ε hε => lt_of_lt_of_le ?_ ((clock_invL hc v).trans (hc.mono le_self_add))
  exact not_le.1 fun h' => absurd (invL_le _ _ h') (not_le.2 (tsub_lt_self (pos_iff_ne_zero.2 h) hε))

/-- Inside the interval of a label the clock is constant. -/
theorem clock_const (hc : IsClock F ℓ) {v t : ℝ≥0} (h1 : invL ℓ v ≤ t) (h2 : t ≤ invR ℓ v) : ℓ t = v :=
  le_antisymm ((hc.mono h2).trans (clock_inv hc v).le) ((clock_invL hc v).trans (hc.mono h1))

theorem gap_of_label (hc : IsClock F ℓ) (h0 : 0 ∈ F) {v : ℝ≥0} (hv : v ∈ gapLabels ℓ) : IsGap F (invL ℓ v) (invR ℓ v) where
  lt := hv
  left := invL_mem hc h0 v
  right := invR_mem hc v
  empty t ht hF := by
    have hε : 0 < min (t - invL ℓ v) (invR ℓ v - t) := lt_min (tsub_pos_of_lt ht.1) (tsub_pos_of_lt ht.2)
    have h := (hc.supp t).1 hF _ hε
    rw [clock_const hc (v := v), clock_const hc (v := v)] at h
    · exact lt_irrefl _ h
    · exact ht.1.le.trans le_self_add
    · exact (add_le_add_right (min_le_right _ _) t).trans (add_tsub_cancel_of_le ht.2.le).le
    · exact le_tsub_of_add_le_left ((add_le_add_left (min_le_left _ _) _).trans (tsub_add_cancel_of_le ht.1.le).le)
    · exact tsub_le_self.trans ht.2.le

/-- A time outside the zero set lies in the interval of its label. -/
theorem label_of_not_mem (hc : IsClock F ℓ) (h0 : 0 ∈ F) {t : ℝ≥0} (ht : t ∉ F) :
    ℓ t ∈ gapLabels ℓ ∧ t ∈ Ioo (invL ℓ (ℓ t)) (invR ℓ (ℓ t)) := by
  have h1 : invL ℓ (ℓ t) < t := lt_of_le_of_ne (invL_le _ _ le_rfl) fun e => ht (e ▸ invL_mem hc h0 _)
  have h2 : t < invR ℓ (ℓ t) := lt_of_le_of_ne (le_invR hc t) fun e => ht (e ▸ invR_mem hc _)
  exact ⟨h1.trans h2, h1, h2⟩

/-- **Every jump** is inside a gap or at the right end of a gap. -/
theorem jump_place (h : JumpPath y) (hL : LadderPath y) (hc : IsClock (infSet y) ℓ) {t : ℝ≥0} (ht : jump y t < 0) :
    ∃ v ∈ gapLabels ℓ, t = invR ℓ v ∨ t ∈ Ioo (invL ℓ v) (invR ℓ v) := by
  have h0 := h.nice.zero_mem
  by_cases hF : t ∈ infSet y
  swap
  · exact ⟨_, (label_of_not_mem hc h0 hF).1, Or.inr (label_of_not_mem hc h0 hF).2⟩
  have htp : 0 < t := S32L6C.pos_of_jump ht.ne
  obtain ⟨m, hm1, hm2⟩ := exists_between (hL.start t ht)
  obtain ⟨_, ⟨u, hu, rfl⟩, hum⟩ := exists_lt_of_csInf_lt ((nonempty_Ico.2 htp).image y) hm1
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htp⟩
  have h1 : ∀ᶠ s in 𝓝[<] t, m < y s := (h.cadlag.tendsto_nhdsLT_leftLim t).eventually (lt_mem_nhds hm2)
  obtain ⟨a, ha, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' htp).1 h1
  have free : ∀ s, max a u < s → s < t → s ∉ infSet y := fun s hs hst hsF => by
    have h3 := h.nice.mem_iff.1 hsF u ((le_max_right a u).trans hs.le)
    have h4 : m < y s := h2 ⟨(le_max_left a u).trans_lt hs, hst⟩
    linarith
  obtain ⟨s, hs, hst⟩ := exists_between (max_lt ha hu.2)
  obtain ⟨h5, h6⟩ := label_of_not_mem hc h0 (free s hs hst)
  refine ⟨_, h5, Or.inl (le_antisymm ?_ ?_)⟩
  · by_contra hlt
    exact free _ (hs.trans h6.2) (not_le.1 hlt) (invR_mem hc _)
  · by_contra hlt
    exact (gap_of_label hc h0 h5).empty t ⟨h6.1.trans hst, not_le.1 hlt⟩ hF

theorem label_unique (hc : IsClock F ℓ) {v w t : ℝ≥0} (h1 : invL ℓ v ≤ t) (h2 : t ≤ invR ℓ v) (h3 : invL ℓ w ≤ t) (h4 : t ≤ invR ℓ w) :
    v = w := (clock_const hc h1 h2).symm.trans (clock_const hc h3 h4)

/-! ## Starting times -/

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {D : ℝ≥0 → 𝓓}

theorem life_exc (h : JumpPath y) (hL : LadderPath y) (hc : IsClock (infSet y) ℓ) {v : ℝ≥0} (hv : v ∈ gapLabels ℓ) :
    life (backExc ℓ y v) = invR ℓ v - invL ℓ v := by
  obtain ⟨h1, h2, -, -⟩ := hL.gap _ _ (gap_of_label hc h.nice.zero_mem hv)
  exact life_back h.down h1 h2

omit [MeasurableSpace 𝓓] in
/-- The starting time of the excursion `v` is `T_{v-}`. -/
theorem start_exc (h : JumpPath y) (hL : LadderPath y) (hc : IsClock (infSet y) ℓ)
    (hsum : ∀ v, HasSum (fun w : {w // w ∈ gapLabels ℓ ∧ w ≤ v} => ((invR ℓ w - invL ℓ w : ℝ≥0) : ℝ)) (invR ℓ v))
    {v : ℝ≥0} (hv : v ∈ gapLabels ℓ) : startTime (gapLabels ℓ) (excRecord ℓ y D) v = invL ℓ v := by
  let f : ℝ≥0 → ℝ := fun w => ((invR ℓ w - invL ℓ w : ℝ≥0) : ℝ)
  have h1 : HasSum ({w | w ∈ gapLabels ℓ ∧ w ≤ v}.indicator f) (invR ℓ v) := hasSum_subtype_iff_indicator.1 (hsum v)
  have h2 := h1.sub (hasSum_pi_single v (f v))
  have e1 : (fun w => {w | w ∈ gapLabels ℓ ∧ w ≤ v}.indicator f w - Pi.single (M := fun _ => ℝ) v (f v) w) =
      {w | w ∈ gapLabels ℓ ∧ w < v}.indicator f := by
    funext w
    rcases eq_or_ne w v with rfl | hw
    · rw [indicator_of_mem (show w ∈ {u | u ∈ gapLabels ℓ ∧ u ≤ w} from ⟨hv, le_rfl⟩), Pi.single_eq_same, sub_self,
        indicator_of_notMem fun h : w ∈ {u | u ∈ gapLabels ℓ ∧ u < w} => lt_irrefl _ h.2]
    · rw [Pi.single_eq_of_ne hw, sub_zero]
      have : w ∈ {w | w ∈ gapLabels ℓ ∧ w ≤ v} ↔ w ∈ {w | w ∈ gapLabels ℓ ∧ w < v} :=
        and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h hw, le_of_lt⟩
      by_cases hm : w ∈ {w | w ∈ gapLabels ℓ ∧ w ≤ v}
      · rw [indicator_of_mem hm, indicator_of_mem (this.1 hm)]
      · rw [indicator_of_notMem hm, indicator_of_notMem fun h => hm (this.2 h)]
  have e2 : (invR ℓ v : ℝ) - f v = (invL ℓ v : ℝ) := by
    show (invR ℓ v : ℝ) - ((invR ℓ v - invL ℓ v : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_sub (le_of_lt hv)]; ring
  rw [e1, e2] at h2
  have h3 : HasSum (fun w : {w // w ∈ gapLabels ℓ ∧ w < v} => ((invR ℓ w - invL ℓ w : ℝ≥0) : ℝ)) (invL ℓ v) :=
    hasSum_subtype_iff_indicator.2 h2
  rw [startTime, ← (NNReal.hasSum_coe.1 h3).tsum_eq]
  exact tsum_congr fun w => life_exc h hL hc w.2.1

/-! ## The bijection -/

/-- **32.L6b for one path.** -/
theorem concat_one (h : JumpPath y) (hL : LadderPath y) (hc : IsClock (infSet y) ℓ)
    (hsum : ∀ v, HasSum (fun w : {w // w ∈ gapLabels ℓ ∧ w ≤ v} => ((invR ℓ w - invL ℓ w : ℝ≥0) : ℝ)) (invR ℓ v)) :
    concatList (gapLabels ℓ) (excRecord ℓ y D) = flagList y D := by
  have h0 := h.nice.zero_mem
  have gap := fun v (hv : v ∈ gapLabels ℓ) => gap_of_label hc h0 hv
  have hin : ∀ v ∈ gapLabels ℓ, ∀ t ∈ Ioo (invL ℓ v) (invR ℓ v), t ∉ drops y := fun v hv t ht hd => by
    obtain ⟨a, ha⟩ := (hL.drop t).1 hd
    exact (gap v hv).empty t ht ha.right
  have hend : ∀ v ∈ gapLabels ℓ, invR ℓ v ∈ drops y := fun v hv => (hL.drop _).2 ⟨_, gap v hv⟩
  have hfin : ∀ v ∈ gapLabels ℓ, -jump y (invR ℓ v) = preHeight ℓ y v + undershoot ℓ y v := fun v _ => by
    rw [jump, preHeight, undershoot]; ring
  have rk := fun v (hv : v ∈ gapLabels ℓ) => back_rank h (show invL ℓ v < invR ℓ v from hv)
  have rin : ∀ v ∈ gapLabels ℓ, ∀ k, invR ℓ v - rankJump (backExc ℓ y v) k ∈ Ioo (invL ℓ v) (invR ℓ v) := fun v hv k =>
    ⟨lt_tsub_comm.1 ((rk v hv).1 k).2.1, tsub_lt_self (zero_le.trans_lt hv) ((rk v hv).1 k).1⟩
  let I := {x : ℝ≥0 × ℕ // x.1 ∈ gapLabels ℓ ∧ 0 < jump (backExc ℓ y x.1) (rankJump (backExc ℓ y x.1) x.2)}
  let φ : gapLabels ℓ ⊕ I → {t | jump y t < 0} := Sum.elim
    (fun v => ⟨invR ℓ v, by
      obtain ⟨-, a, b, -⟩ := hL.gap _ _ (gap v v.2)
      show y (invR ℓ v) - Function.leftLim y (invR ℓ v) < 0
      linarith⟩)
    fun x => ⟨invR ℓ x.1.1 - rankJump (backExc ℓ y x.1.1) x.1.2, ((rk _ x.2.1).1 _).2.2.1⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (v | x) (w | z) e
      · have e' : invR ℓ v = invR ℓ w := congrArg Subtype.val e
        have : v.1 = w.1 := by rw [← clock_inv hc v, e', clock_inv hc w]
        rw [Subtype.ext this]
      · have e' : invR ℓ v = invR ℓ z.1.1 - rankJump (backExc ℓ y z.1.1) z.1.2 := congrArg Subtype.val e
        exact absurd (hend v v.2) (e' ▸ hin _ z.2.1 _ (rin _ z.2.1 _))
      · have e' : invR ℓ x.1.1 - rankJump (backExc ℓ y x.1.1) x.1.2 = invR ℓ w := congrArg Subtype.val e
        exact absurd (hend w w.2) (e' ▸ hin _ x.2.1 _ (rin _ x.2.1 _))
      · obtain ⟨⟨v, k⟩, hv, hk⟩ := x
        obtain ⟨⟨w, l⟩, hw, hl⟩ := z
        have e' : invR ℓ v - rankJump (backExc ℓ y v) k = invR ℓ w - rankJump (backExc ℓ y w) l := congrArg Subtype.val e
        have a := rin v hv k
        have b := rin w hw l
        rw [← e'] at b
        have hvw : v = w := label_unique hc a.1.le a.2.le b.1.le b.2.le
        subst hvw
        have hkl : k = l := (rk v hv).2.1 e'
        subst hkl
        rfl
    · rintro ⟨t, ht⟩
      obtain ⟨v, hv, rfl | hi⟩ := jump_place h hL hc ht
      · exact ⟨.inl ⟨v, hv⟩, rfl⟩
      · obtain ⟨k, hk⟩ := (rk v hv).2.2 t hi ht
        refine ⟨.inr ⟨(v, k), hv, ?_⟩, Subtype.ext hk⟩
        have a := (rk v hv).1 k
        exact (neg_pos.2 a.2.2.1).trans_eq a.2.2.2.symm
  ext A hA
  rw [concat_apply _ _ hA, flagList, Measure.sum_apply _ hA]
  simp only [Measure.dirac_apply' _ hA]
  rw [← (Equiv.ofBijective φ hφ).tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable]
  congr 1
  · refine tsum_congr fun v => ?_
    have e : ((startTime (gapLabels ℓ) (excRecord ℓ y D) v + life (backExc ℓ y v), preHeight ℓ y v + undershoot ℓ y v, D (invR ℓ v), true) :
        ℝ≥0 × ℝ × 𝓓 × Bool) = (invR ℓ v, -jump y (invR ℓ v), D (invR ℓ v), decide (invR ℓ v ∈ drops y)) := by
      rw [start_exc h hL hc hsum v.2, life_exc h hL hc v.2, add_tsub_cancel_of_le (le_of_lt v.2), hfin v v.2,
        decide_eq_true (hend v v.2)]
    exact congrArg _ e
  · refine tsum_congr fun x => ?_
    obtain ⟨⟨v, k⟩, hv, hk⟩ := x
    have a := (rk v hv).1 k
    set s := rankJump (backExc ℓ y v) k with hs
    have a1 : s < invR ℓ v - invL ℓ v := a.2.1
    have a2 : jump (backExc ℓ y v) s = -jump y (invR ℓ v - s) := a.2.2.2
    have e : ((startTime (gapLabels ℓ) (excRecord ℓ y D) v + (life (backExc ℓ y v) - s), jump (backExc ℓ y v) s, D (invR ℓ v - s), false) :
        ℝ≥0 × ℝ × 𝓓 × Bool) = (invR ℓ v - s, -jump y (invR ℓ v - s), D (invR ℓ v - s), decide (invR ℓ v - s ∈ drops y)) := by
      rw [start_exc h hL hc hsum hv, life_exc h hL hc hv, a2, decide_eq_false (hin v hv _ (rin v hv k)), ← add_tsub_assoc_of_le a1.le,
        add_tsub_cancel_of_le (le_of_lt hv)]
    exact congrArg _ e

end MoT.S32LM
