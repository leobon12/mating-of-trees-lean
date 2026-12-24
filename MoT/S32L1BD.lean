import MoT.Sk31Def
import MoT.S32L1AA

/-!
# 32.L1b, part D: one path

`Pre y`: what is proved almost surely in the parts B, C and E. `Pre.ladder`: then `y` is a `LadderPath`. No probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1B

open MoT.Lev MoT.S32L1A MoT.Sk31

/-- The almost sure facts from which `LadderPath` follows. -/
structure Pre (y : ℝ≥0 → ℝ) : Prop where
  nice : Nice y
  left : ∀ t, Tendsto y (𝓝[<] t) (𝓝 (Function.leftLim y t))
  null : leb (infSet y) = 0
  /-- no jump from the infimum -/
  start : ∀ t, y t < Function.leftLim y t → ∃ r < t, y r < Function.leftLim y t
  /-- the old minimum is not reached a second time -/
  nocreep : ∀ a b, IsGap (infSet y) a b → y b ≠ y a
  neg : ∀ ε, 0 < ε → ∃ t ≤ ε, y t < y 0
  sum : ∀ t, HasSum (fun r : {r // r ∈ drops y ∧ r ≤ t} => oldMin y r - y r) (-infOn y 0 t)
  zero : y 0 = 0

variable {y : ℝ≥0 → ℝ}

theorem nice_bdd (h : Nice y) (t : ℝ≥0) : BddBelow (y '' Icc 0 t) := by
  obtain ⟨u, hu, hm⟩ := h.attains (zero_le : 0 ≤ t)
  exact ⟨y u, by rintro _ ⟨r, hr, rfl⟩; exact hm r hr⟩

theorem nice_oldMin_le (h : Nice y) {r t : ℝ≥0} (hr : r < t) : oldMin y t ≤ y r :=
  csInf_le ((nice_bdd h t).mono (image_mono Ico_subset_Icc_self)) ⟨r, ⟨zero_le, hr⟩, rfl⟩

theorem le_oldMin {t : ℝ≥0} (ht : 0 < t) {c : ℝ} (h : ∀ r < t, c ≤ y r) : c ≤ oldMin y t :=
  le_csInf ⟨y 0, 0, ⟨le_rfl, ht⟩, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact h r hr.2)

/-- Between the ends of a gap the path is above the value at the left end. -/
theorem nice_gap_above (h : Nice y) {a b : ℝ≥0} (hg : IsGap (infSet y) a b) {t : ℝ≥0} (ht : t ∈ Ioo a b) : y a < y t := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨u, hu, hm⟩ := h.attains (zero_le : 0 ≤ t)
  have h1 : u ∈ infSet y := h.mem_iff.2 fun r hr => hm r ⟨zero_le, hr.trans hu.2⟩
  have h2 : u ≤ a := by
    by_contra hlt
    exact hg.empty u ⟨not_le.1 hlt, hu.2.trans_lt ht.2⟩ h1
  have h3 : y a ≤ y u := h.mem_iff.1 hg.left u h2
  exact hg.empty t ht (h.mem_iff.2 fun r hr => (hle.trans h3).trans (hm r ⟨zero_le, hr⟩))

theorem nice_gap_oldMin (h : Nice y) {a b : ℝ≥0} (hg : IsGap (infSet y) a b) : y a = oldMin y b := by
  refine le_antisymm (le_oldMin (zero_le.trans_lt hg.lt) fun r hr => ?_) (nice_oldMin_le h hg.lt)
  rcases le_or_gt r a with h1 | h1
  · exact h.mem_iff.1 hg.left r h1
  · exact (nice_gap_above h hg ⟨h1, hr⟩).le

/-- The gap around a time which is not a zero, when there is a later zero. -/
theorem nice_exists_gap (h : Nice y) {u t : ℝ≥0} (hu : u ∉ infSet y) (ht : t ∈ infSet y) (hut : u ≤ t) :
    ∃ a b, IsGap (infSet y) a b ∧ a < u ∧ u < b ∧ b ≤ t := by
  have hA : (infSet y ∩ Iic u).Nonempty := ⟨0, h.zero_mem, mem_Iic.2 zero_le⟩
  have hB : (infSet y ∩ Ici u).Nonempty := ⟨t, ht, hut⟩
  have ha := (h.isClosed.inter isClosed_Iic).csSup_mem hA ⟨u, fun _ h => h.2⟩
  have hb := (h.isClosed.inter isClosed_Ici).csInf_mem hB (OrderBot.bddBelow _)
  set a := sSup (infSet y ∩ Iic u)
  set b := sInf (infSet y ∩ Ici u)
  have hau : a < u := lt_of_le_of_ne ha.2 fun e => hu (e ▸ ha.1)
  have hub : u < b := lt_of_le_of_ne hb.2 fun e => hu (e ▸ hb.1)
  refine ⟨a, b, ⟨hau.trans hub, ha.1, hb.1, fun r hr hrF => ?_⟩, hau, hub, csInf_le (OrderBot.bddBelow _) ⟨ht, hut⟩⟩
  rcases le_total r u with h1 | h1
  · exact absurd (le_csSup ⟨u, fun _ h => h.2⟩ (show r ∈ infSet y ∩ Iic u from ⟨hrF, h1⟩)) (not_le.2 hr.1)
  · exact absurd (csInf_le (OrderBot.bddBelow _) (show r ∈ infSet y ∩ Ici u from ⟨hrF, h1⟩)) (not_le.2 hr.2)

theorem Pre.oldMin_lt (h : Pre y) {t : ℝ≥0} (ht : y t < Function.leftLim y t) : oldMin y t < Function.leftLim y t := by
  obtain ⟨r, hr, h1⟩ := h.start t ht
  exact (nice_oldMin_le h.nice hr).trans_lt h1

theorem Pre.gap (h : Pre y) {a b : ℝ≥0} (hg : IsGap (infSet y) a b) :
    (∀ t ∈ Ioo a b, y a < y t) ∧ y a < Function.leftLim y b ∧ y b < y a ∧ y a = oldMin y b := by
  have hne : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hg.lt⟩
  have h1 : y b < y a := lt_of_le_of_ne (h.nice.mem_iff.1 hg.right a hg.lt.le) (h.nocreep a b hg)
  have h2 : y a ≤ Function.leftLim y b := ge_of_tendsto (h.left b) (by
    filter_upwards [Ioo_mem_nhdsLT hg.lt] with t ht using (nice_gap_above h.nice hg ht).le)
  refine ⟨fun t => nice_gap_above h.nice hg, ?_, h1, nice_gap_oldMin h.nice hg⟩
  rw [nice_gap_oldMin h.nice hg]
  exact h.oldMin_lt (h1.trans_le h2)

theorem Pre.gap_of_drop (h : Pre y) {b : ℝ≥0} (hb : b ∈ drops y) : ∃ a, IsGap (infSet y) a b := by
  obtain ⟨hb0, hlt⟩ := hb
  have hne : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hb0⟩
  have h2 : oldMin y b ≤ Function.leftLim y b := ge_of_tendsto (h.left b) (by
    filter_upwards [self_mem_nhdsWithin] with t ht using nice_oldMin_le h.nice ht)
  have h3 := h.oldMin_lt (hlt.trans_le h2)
  obtain ⟨c, hc1, hc2⟩ := exists_between h3
  obtain ⟨_, ⟨r, hr, rfl⟩, hrc⟩ := (csInf_lt_iff ((nice_bdd h.nice b).mono (image_mono Ico_subset_Icc_self))
    ⟨y 0, 0, ⟨le_rfl, hb0⟩, rfl⟩).1 hc1
  have h4 : ∀ᶠ t in 𝓝[<] b, c < y t ∧ t ∈ Ioo r b := ((h.left b).eventually (lt_mem_nhds hc2)).and (Ioo_mem_nhdsLT hr.2)
  obtain ⟨u, hu1, hu2⟩ := h4.exists
  have hbF : b ∈ infSet y := h.nice.mem_iff.2 fun q hq => by
    rcases hq.eq_or_lt with rfl | hq
    · exact le_rfl
    · exact hlt.le.trans (nice_oldMin_le h.nice hq)
  have huF : ∀ t ∈ Ico u b, c < y t → t ∉ infSet y := fun t ht h5 h6 =>
    absurd (h.nice.mem_iff.1 h6 r (hu2.1.le.trans ht.1)) (not_le.2 (hrc.trans h5))
  -- the last zero before `b`, seen from times close to `b`
  obtain ⟨v, hv, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hb0).1 h4
  have hvb : v < b := hv
  obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt hvb hu2.2)
  have hwv : v < w := (le_max_left _ _).trans_lt hw1
  have hw : w ∉ infSet y := huF w ⟨((le_max_right _ _).trans_lt hw1).le, hw2⟩ (hsub ⟨hwv, hw2⟩).1
  obtain ⟨a, b', hg, haw, hwb', hb'b⟩ := nice_exists_gap h.nice hw hbF hw2.le
  rcases hb'b.eq_or_lt with rfl | hlt'
  · exact ⟨a, hg⟩
  · exact absurd hg.right (huF b' ⟨(((le_max_right _ _).trans_lt hw1).trans hwb').le, hlt'⟩ (hsub ⟨hwv.trans hwb', hlt'⟩).1)

theorem Pre.drop_of_gap (h : Pre y) {a b : ℝ≥0} (hg : IsGap (infSet y) a b) : b ∈ drops y := by
  obtain ⟨-, -, h1, h2⟩ := h.gap hg
  exact ⟨zero_le.trans_lt hg.lt, h2 ▸ h1⟩

theorem leb_Ioo {a b : ℝ≥0} (hab : a < b) : leb (Ioo a b) ≠ 0 := by
  rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Ioo, Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioo)]
  have : Ioo (a : ℝ) b ⊆ Real.toNNReal ⁻¹' Ioo a b ∩ Ici 0 := fun x hx => by
    have h0 : 0 ≤ x := a.coe_nonneg.trans hx.1.le
    exact ⟨⟨(Real.lt_toNNReal_iff_coe_lt).2 hx.1, (Real.toNNReal_lt_iff_lt_coe h0).2 hx.2⟩, h0⟩
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono this))
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 (NNReal.coe_lt_coe.2 hab))

theorem Pre.dense (h : Pre y) {t : ℝ≥0} (ht : t ∈ infSet y) {ε : ℝ≥0} (hε : 0 < ε) : ∃ b ∈ drops y, t - ε < b ∧ b < t + ε := by
  rcases (zero_le : 0 ≤ t).eq_or_lt with rfl | ht0
  · obtain ⟨s, hs, hneg⟩ := h.neg (ε / 2) (half_pos hε)
    rw [h.zero] at hneg
    have h1 : infOn y 0 s < 0 := lt_of_le_of_lt (csInf_le (nice_bdd h.nice s) ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩) hneg
    by_contra hno
    push Not at hno
    have : IsEmpty {r // r ∈ drops y ∧ r ≤ s} := ⟨fun ⟨r, hr, hrs⟩ => by
      have h2 := hno r hr (by rw [zero_tsub]; exact hr.1)
      rw [zero_add] at h2
      exact absurd ((h2.trans hrs).trans hs) (not_le.2 (half_lt_self hε))⟩
    have := (h.sum s).unique hasSum_empty
    linarith
  · have hlt : t - ε < t := tsub_lt_self ht0 hε
    have : ∃ u ∈ Ioo (t - ε) t, u ∉ infSet y := by
      by_contra hno
      push Not at hno
      exact leb_Ioo hlt (measure_mono_null hno h.null)
    obtain ⟨u, hu, huF⟩ := this
    obtain ⟨a, b, hg, -, hub, hbt⟩ := nice_exists_gap h.nice huF ht hu.2.le
    exact ⟨b, h.drop_of_gap hg, hu.1.trans hub, hbt.trans_lt (lt_add_of_pos_right t hε)⟩

/-- **The path facts of 32.L1 for one path.** -/
theorem Pre.ladder (h : Pre y) : LadderPath y where
  null := h.null
  start t ht := h.oldMin_lt (by unfold jump at ht; linarith)
  gap _ _ hg := h.gap hg
  drop b := ⟨h.gap_of_drop, fun ⟨_, hg⟩ => h.drop_of_gap hg⟩
  sum := h.sum
  dense _ ht _ hε := h.dense ht hε

end MoT.S32L1B
