import MoT.S32L4A
import MoT.Sk31Def
import MoT.S32L1AA

/-!
# 32.L4, part B: one path

`supOn y s` is the running supremum. `cut y a` is `a - y` as long as the running supremum is below `a`, then zero: for all levels `a` but
countably many it is `untilZero (a - y)`. `backAt y t` is written with infima on intervals only (`backAt_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

/-- The nonnegative rationals are dense. -/
theorem exists_nnrat_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h0 : 0 ≤ q := by exact_mod_cast (a.2.trans h1.le : (0 : ℝ) ≤ q)
  lift q to ℚ≥0 using h0
  exact ⟨q, NNReal.coe_lt_coe.1 (by exact_mod_cast h1), NNReal.coe_lt_coe.1 (by exact_mod_cast h2)⟩

/-- The running supremum. -/
def supOn (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := sSup (y '' Icc 0 s)

/-- `a - y` until the running supremum reaches `a`, then zero. -/
def cut (y : ℝ≥0 → ℝ) (a : ℝ) (s : ℝ≥0) : ℝ := if supOn y s < a then a - y s else 0

/-- A path as almost every path of `Y`. -/
structure Good (y : ℝ≥0 → ℝ) : Prop where
  cad : IsCadlag y
  nice : Nice y
  zero : y 0 = 0
  unb : ∀ c, ∃ t, c < y t

variable {y : ℝ≥0 → ℝ}

theorem bddA (h : IsCadlag y) (s t : ℝ≥0) : BddAbove (y '' Icc s t) :=
  (isBounded_image_of_isCadlag_of_isCompact h isCompact_Icc).bddAbove

theorem bddB (h : IsCadlag y) (s t : ℝ≥0) : BddBelow (y '' Icc s t) :=
  (isBounded_image_of_isCadlag_of_isCompact h isCompact_Icc).bddBelow

theorem le_supOn (h : IsCadlag y) {u s : ℝ≥0} (hu : u ≤ s) : y u ≤ supOn y s := le_csSup (bddA h 0 s) ⟨u, ⟨zero_le, hu⟩, rfl⟩

theorem supOn_le {s : ℝ≥0} {c : ℝ} (hc : ∀ u ≤ s, y u ≤ c) : supOn y s ≤ c := by
  refine csSup_le ⟨y 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hc u hu.2

theorem lt_supOn (h : IsCadlag y) {s : ℝ≥0} {c : ℝ} : c < supOn y s ↔ ∃ u ≤ s, c < y u := by
  constructor
  · intro hc
    by_contra hne
    push Not at hne
    exact absurd (supOn_le hne) (not_le.2 hc)
  · rintro ⟨u, hu, hc⟩
    exact hc.trans_le (le_supOn h hu)

theorem supOn_mono (h : IsCadlag y) : Monotone (supOn y) := fun _ _ hst => supOn_le fun _ hu => le_supOn h (hu.trans hst)

theorem infOn_le (h : IsCadlag y) {s t u : ℝ≥0} (hu : u ∈ Icc s t) : infOn y s t ≤ y u := csInf_le (bddB h s t) ⟨u, hu, rfl⟩

theorem le_infOn {s t : ℝ≥0} (hst : s ≤ t) {c : ℝ} (hc : ∀ u ∈ Icc s t, c ≤ y u) : c ≤ infOn y s t := by
  refine le_csInf ⟨y s, s, ⟨le_rfl, hst⟩, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hc u hu

/-! ## The path read back -/

theorem lastInf_spec (hy : IsCadlag y) (h : Nice y) (t : ℝ≥0) :
    lastInf y t ≤ t ∧ y (lastInf y t) = infOn y 0 t ∧ ∀ u ∈ infSet y, u ≤ t → u ≤ lastInf y t := by
  have hb : BddAbove (infSet y ∩ Iic t) := ⟨t, fun u hu => hu.2⟩
  have hm : lastInf y t ∈ infSet y ∩ Iic t :=
    (h.isClosed.inter isClosed_Iic).csSup_mem ⟨0, h.zero_mem, mem_Iic.2 zero_le⟩ hb
  refine ⟨hm.2, le_antisymm ?_ (infOn_le hy ⟨zero_le, hm.2⟩), fun u hu hut => le_csSup hb ⟨hu, hut⟩⟩
  obtain ⟨u, hu, hmin⟩ := h.attains (zero_le : 0 ≤ t)
  have hu' : u ∈ infSet y := h.mem_iff.2 fun r hr => hmin r ⟨zero_le, hr.trans hu.2⟩
  exact (h.mem_iff.1 hm.1 u (le_csSup hb ⟨hu', hu.2⟩)).trans (le_infOn zero_le hmin)

/-- The path read back, with infima on intervals. -/
theorem backAt_eq (hy : IsCadlag y) (h : Nice y) (t s : ℝ≥0) :
    backAt y t s = if infOn y 0 t < infOn y (t - s) t then Function.leftLim y (t - s) - infOn y 0 t else 0 := by
  obtain ⟨h1, h2, h3⟩ := lastInf_spec hy h t
  rw [backAt, h2]
  refine if_congr ?_ rfl rfl
  constructor
  · intro hs
    have hg : lastInf y t < t - s := lt_tsub_comm.1 hs
    obtain ⟨v, hv, hmin⟩ := h.attains (tsub_le_self : t - s ≤ t)
    refine lt_of_lt_of_le (not_le.1 fun hle => ?_) (le_infOn tsub_le_self hmin)
    have hv' : v ∈ infSet y := h.mem_iff.2 fun r hr => hle.trans (infOn_le hy ⟨zero_le, hr.trans hv.2⟩)
    exact absurd (h3 v hv' hv.2) (not_le.2 (hg.trans_le hv.1))
  · intro hlt
    by_contra hs
    have hg : t - s ≤ lastInf y t := tsub_le_iff_tsub_le.1 (not_lt.1 hs)
    exact absurd (h2 ▸ infOn_le hy ⟨hg, h1⟩) (not_le.2 hlt)

theorem cad_shift (hy : IsCadlag y) (T : ℝ≥0) : IsCadlag fun t => y (T + t) - y T := by
  have h1 : ∀ t : ℝ≥0, Tendsto (fun u => T + u) (𝓝 t) (𝓝 (T + t)) := fun t => (by fun_prop : Continuous fun u => T + u).tendsto t
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h2 : Tendsto (fun u => T + u) (𝓝[>] t) (𝓝[>] (T + t)) := tendsto_nhdsWithin_iff.2
      ⟨(h1 t).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u hu => add_lt_add_right (mem_Ioi.1 hu) T⟩
    exact ((hy.isRightContinuous (T + t)).tendsto.comp h2).sub_const _
  · have h2 : Tendsto (fun u => T + u) (𝓝[<] t) (𝓝[<] (T + t)) := tendsto_nhdsWithin_iff.2
      ⟨(h1 t).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u hu => add_lt_add_right (mem_Iio.1 hu) T⟩
    obtain ⟨l, hl⟩ := hy.tendsto_nhdsLT (T + t)
    exact ⟨l - y T, (hl.comp h2).sub_const _⟩

theorem leftLim_shift (hy : IsCadlag y) (T : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (fun t => y (T + t) - y T) t = Function.leftLim y (T + t) - y T := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have h2 : Tendsto (fun u => T + u) (𝓝[<] t) (𝓝[<] (T + t)) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun u => T + u).tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu => add_lt_add_right (mem_Iio.1 hu) T⟩
  exact leftLim_eq_of_tendsto (((hy.tendsto_nhdsLT_leftLim (T + t)).comp h2).sub_const _)

theorem infOn_shift (T a b : ℝ≥0) (hab : a ≤ b) (hy : IsCadlag y) :
    infOn (fun t => y (T + t) - y T) a b = infOn y (T + a) (T + b) - y T := by
  refine le_antisymm (le_sub_iff_add_le.2 (le_infOn (add_le_add_right hab T) fun u hu => ?_)) (le_infOn hab fun u hu => ?_)
  · have h1 : T ≤ u := le_self_add.trans hu.1
    have h2 := infOn_le (cad_shift hy T) (u := u - T) (s := a) (t := b)
      ⟨le_tsub_of_add_le_left hu.1, tsub_le_iff_left.2 hu.2⟩
    simp only [add_tsub_cancel_of_le h1] at h2
    linarith
  · have := infOn_le hy (u := T + u) (s := T + a) (t := T + b) ⟨add_le_add_right hu.1 T, add_le_add_right hu.2 T⟩
    linarith

/-- After a zero `T` the running infimum is that of the increments. -/
theorem infOn_restart (hy : IsCadlag y) (h : Nice y) {T : ℝ≥0} (hT : T ∈ infSet y) (r : ℝ≥0) :
    infOn y 0 (T + r) = infOn (fun t => y (T + t) - y T) 0 r + y T := by
  rw [infOn_shift T 0 r zero_le hy, sub_add_cancel, add_zero]
  refine le_antisymm (le_infOn le_self_add fun u hu => infOn_le hy ⟨zero_le, hu.2⟩) (le_infOn zero_le fun u hu => ?_)
  rcases le_total T u with h1 | h1
  · exact infOn_le hy ⟨h1, hu.2⟩
  · exact (infOn_le hy ⟨le_rfl, le_self_add⟩).trans (h.mem_iff.1 hT u h1)

theorem aboveInf_restart (hy : IsCadlag y) (h : Nice y) {T : ℝ≥0} (hT : T ∈ infSet y) (r : ℝ≥0) :
    aboveInf y (T + r) = aboveInf (fun t => y (T + t) - y T) r := by
  rw [aboveInf, aboveInf, infOn_restart hy h hT]
  ring

theorem backAt_restart (hy : IsCadlag y) (h : Nice y) {T : ℝ≥0} (hT : T ∈ infSet y) (r : ℝ≥0) :
    backAt y (T + r) = backAt (fun t => y (T + t) - y T) r := by
  funext s
  rw [backAt_eq hy h, backAt_eq (cad_shift hy T) (h.shift T), infOn_restart hy h hT]
  rcases lt_or_ge s r with hs | hs
  · have h1 : T + r - s = T + (r - s) := add_tsub_assoc_of_le hs.le T
    rw [h1, infOn_shift T (r - s) r tsub_le_self hy, leftLim_shift hy T (tsub_pos_of_lt hs)]
    refine if_congr ⟨fun h => by linarith, fun h => by linarith⟩ (by ring) rfl
  · rw [ite_eq_right, ite_eq_right]
    · rw [tsub_eq_zero_of_le hs]
      exact lt_irrefl _
    · have h1 : T + r - s ≤ T := tsub_le_iff_right.2 (add_le_add_right hs T)
      have h2 : infOn y (T + r - s) (T + r) ≤ infOn y T (T + r) :=
        le_infOn le_self_add fun u hu => infOn_le hy ⟨h1.trans hu.1, hu.2⟩
      rw [infOn_shift T 0 r zero_le hy, add_zero]
      linarith

/-! ## The path up to a level -/

/-- For all levels but countably many, `untilZero (a - y)` is `cut y a`. -/
theorem untilZero_eq (h : Good y) {a : ℝ} (ha : ∀ q : ℚ≥0, supOn y (q : ℝ≥0) ≠ a) : (untilZero fun t => a - y t) = cut y a := by
  funext s
  rw [untilZero, cut]
  refine if_congr ?_ rfl rfl
  have hne : {t | a - y t ≤ 0}.Nonempty := (h.unb a).imp fun t ht => by simp only [mem_ofPred_eq]; linarith
  constructor
  · intro hs
    obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn hs
    refine lt_of_le_of_lt (supOn_mono h.cad hq1.le) (lt_of_le_of_ne (supOn_le fun u hu => ?_) (ha q))
    by_contra hc
    exact absurd (csInf_le (OrderBot.bddBelow _) (show u ∈ {t | a - y t ≤ 0} by simp only [mem_ofPred_eq]; linarith)) (not_le.2 (hu.trans_lt hq2))
  · intro hs
    have h1 : y s < a := (le_supOn h.cad le_rfl).trans_lt hs
    have h2 : ∀ᶠ u in 𝓝[≥] s, y u < a := (h.nice.right s).tendsto.eventually (gt_mem_nhds h1)
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 h2
    refine lt_of_lt_of_le hb (le_csInf hne fun u hu => not_lt.1 fun hub => ?_)
    have h3 : y u < a := by
      rcases le_total s u with h4 | h4
      · exact hb' ⟨h4, hub⟩
      · exact (le_supOn h.cad h4).trans_lt hs
    simp only [mem_ofPred_eq] at hu
    linarith

/-- The discount at the passage of the level `a`, as the mass of the times at which the running supremum is above `a`. -/
theorem rho_passage (h : Good y) {q : ℝ} (hq : 0 < q) (a : ℝ) :
    rho q {t | a < supOn y t} = ENNReal.ofReal (Real.exp (-q * (lineTime (fun t => -y t) a : ℝ≥0))) := by
  have hne : {t | -y t < -a}.Nonempty := (h.unb a).imp fun t ht => by simp only [mem_ofPred_eq]; linarith
  refine rho_between hq (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hne ht
    exact (lt_supOn h.cad).2 ⟨u, hut.le, by simp only [mem_ofPred_eq] at hu; linarith⟩
  · obtain ⟨u, hu, hau⟩ := (lt_supOn h.cad).1 ht
    exact (csInf_le (OrderBot.bddBelow _) (show u ∈ {t | -y t < -a} by simp only [mem_ofPred_eq]; linarith)).trans hu

/-- The Markov property of the passage, for one path. -/
theorem rho_passage_shift (h : IsCadlag y) {q : ℝ} (hq : 0 < q) {a : ℝ} {s : ℝ≥0} (hs : supOn y s ≤ a)
    (hm : MeasurableSet {t | a < supOn y t}) :
    rho q {t | a < supOn y t} =
      ENNReal.ofReal (Real.exp (-q * s)) * rho q {r | a - y s < supOn (fun t => y (s + t) - y s) r} := by
  have h1 : {t | a < supOn y t} = {t | a < supOn y t} ∩ Ici s := by
    refine (inter_eq_left.2 fun t ht => ?_).symm
    by_contra hc
    exact absurd ((supOn_mono h (not_le.1 hc).le).trans hs) (not_le.2 ht)
  have h2 : (fun r => s + r) ⁻¹' {t | a < supOn y t} = {r | a - y s < supOn (fun t => y (s + t) - y s) r} := by
    ext r
    simp only [mem_preimage, mem_ofPred_eq]
    rw [lt_supOn h, lt_supOn (cad_shift h s)]
    constructor
    · rintro ⟨u, hu, hau⟩
      have hsu : s ≤ u := by
        by_contra hc
        exact absurd ((le_supOn h (not_le.1 hc).le).trans hs) (not_le.2 hau)
      exact ⟨u - s, tsub_le_iff_left.2 hu, by rw [add_tsub_cancel_of_le hsu]; linarith⟩
    · rintro ⟨u, hu, hau⟩
      exact ⟨s + u, add_le_add_right hu s, by linarith⟩
  conv_lhs => rw [h1]
  rw [← Measure.restrict_apply hm, rho_shift hq, Measure.smul_apply, Measure.map_apply (by fun_prop) hm, h2, smul_eq_mul]

end MoT.S32L4
