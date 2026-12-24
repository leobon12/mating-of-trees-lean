import MoT.Sk33Def
import MoT.S33J1A
import MoT.Pf.S27_F1a

/-!
# 33.M1, part A: separation on one good path (deterministic)

`x` is a good path, `m = inf_[r,t] x`.
* `Off q f z`: said with countably many values of the path, the level `z` keeps a distance from all values `inf_[s,q] x`, `s ≤ q`.
* `ae_off`: almost every level `z` has this property (this is (vertical): the intervals of the circles in progress at `q` fill `[inf_[0,q] x, x_q]`).
* `core_of_off`: such a level below `x_q` is below `inf_[0,q] x` or in the interval of exactly one circle in progress.
* `core`: the same for every time `r` in place of the rational time `q`, for the levels `m < x_{r-}`.
* `sep_of_core`: then exactly one piece separates `r` and `t`.
* `const_before`: before a jump `t` the running infimum from `r` is constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology MoT.Lev MoT.Sk33 MoT.S33J1
open scoped NNReal ENNReal Real

namespace MoT.S33M1

variable {x : ℝ≥0 → ℝ} {r t q a : ℝ≥0} {z m : ℝ}

/-- The level `z` has a positive distance from all `inf_[s,q] f`, `s ≤ q`; only rational times are used. -/
def Off (q : ℚ≥0) (f : ℚ≥0 → ℝ) (z : ℝ) : Prop :=
  ∃ n : ℕ, ∀ s : ℚ≥0, s ≤ q → (∀ t : ℚ≥0, s ≤ t → t ≤ q → z + 1 / ((n : ℝ) + 1) ≤ f t) ∨
    ∃ t : ℚ≥0, s ≤ t ∧ t ≤ q ∧ f t ≤ z - 1 / ((n : ℝ) + 1)

/-- The level `m` is below the line coordinate of `r`, or inside the interval of a circle in progress at `r`. -/
def Core (x : ℝ≥0 → ℝ) (r : ℝ≥0) (m : ℝ) : Prop :=
  m < infOn x 0 r ∨ ∃ a ∈ jumps x, a < r ∧ Function.leftLim x a < m ∧ m < infOn x a r

theorem le_infOn {s : ℝ≥0} (h : s ≤ t) (hm : ∀ u ∈ Icc s t, m ≤ x u) : m ≤ infOn x s t :=
  le_csInf ⟨_, s, ⟨le_rfl, h⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hm u hu)

theorem infOn_split (hx : IsCadlag x) (h1 : r ≤ q) (h2 : q ≤ t) : infOn x r t = min (infOn x r q) (infOn x q t) := by
  refine le_antisymm (le_min (inf_anti hx h1 h2) (le_infOn h2 fun u hu => inf_le hx ⟨h1.trans hu.1, hu.2⟩)) ?_
  refine le_infOn (h1.trans h2) fun u hu => ?_
  rcases le_total u q with h | h
  · exact (min_le_left _ _).trans (inf_le hx ⟨hu.1, h⟩)
  · exact (min_le_right _ _).trans (inf_le hx ⟨h, hu.2⟩)

theorem left_le (hx : IsGoodPath x) (r : ℝ≥0) : Function.leftLim x r ≤ x r := by
  have := hx.up r
  rw [jump] at this
  linarith

theorem exists_rat {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < q ∧ (q : ℝ≥0) < b := by
  obtain ⟨c, h1, h2⟩ := NNReal.lt_iff_exists_rat_btwn a b |>.1 h
  refine ⟨⟨c, h1⟩, ?_, ?_⟩
  · refine h2.1.trans_eq ?_
    ext
    rw [Real.coe_toNNReal _ (by exact_mod_cast h1)]
    rfl
  · refine lt_of_eq_of_lt ?_ h2.2
    ext
    rw [Real.coe_toNNReal _ (by exact_mod_cast h1)]
    rfl

theorem right_near (hx : IsCadlag x) (r : ℝ≥0) {c : ℝ} (hc : c < x r) : ∃ b, r < b ∧ ∀ s, r ≤ s → s < b → c < x s := by
  have h : Tendsto x (𝓝[≥] r) (𝓝 (x r)) := continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous r)
  have h2 := h.eventually (lt_mem_nhds hc)
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 h2
  exact ⟨b, hb, fun s h1 h2 => hb' ⟨h1, h2⟩⟩

theorem right_near' (hx : IsCadlag x) (r : ℝ≥0) {c : ℝ} (hc : x r < c) : ∃ b, r < b ∧ ∀ s, r ≤ s → s < b → x s < c := by
  have h : Tendsto x (𝓝[≥] r) (𝓝 (x r)) := continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous r)
  have h2 := h.eventually (gt_mem_nhds hc)
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 h2
  exact ⟨b, hb, fun s h1 h2 => hb' ⟨h1, h2⟩⟩

theorem countable_jumps (hx : IsCadlag x) : (jumps x).Countable := by
  have h : jumps x ⊆ ⋃ n : ℕ, {r : ℝ≥0 | r ≤ (n : ℝ≥0) ∧ 1 / ((n : ℝ) + 1) < |jump x r|} := by
    intro r hr
    have hr' : 0 < jump x r := hr
    obtain ⟨n1, h1⟩ := exists_nat_ge r
    obtain ⟨n2, h2⟩ := exists_nat_one_div_lt hr'
    refine mem_iUnion.2 ⟨max n1 n2, h1.trans (by exact_mod_cast le_max_left _ _), ?_⟩
    rw [abs_of_pos hr']
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) h2
    have : (n2 : ℝ) ≤ ((max n1 n2 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  refine (countable_iUnion fun n => ?_).mono h
  exact (finite_jumps' hx n).countable
where
  finite_jumps' {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (n : ℕ) : {r : ℝ≥0 | r ≤ (n : ℝ≥0) ∧ 1 / ((n : ℝ) + 1) < |jump x r|}.Finite :=
    MoT.Pf.S27_F1.finite_jumps hx (by positivity) _

/-! ## Almost every level is off -/

/-- The interval of the circle `a` at the time `q`. -/
def ivl (x : ℝ≥0 → ℝ) (q a : ℝ≥0) : Set ℝ := if a ≤ q then Ioo (Function.leftLim x a) (infOn x a q) else ∅

theorem volume_ivl (q a : ℝ≥0) : volume (ivl x q a) = ENNReal.ofReal (height x a q) := by
  unfold ivl height
  split_ifs with h1 h2 h2
  · exact absurd h1 (not_le.2 h2)
  · rw [Real.volume_Ioo, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  · simp
  · exact absurd (not_lt.1 h2) h1

theorem inf_le_left (hx : IsCadlag x) (ha : a ∈ jumps x) (haq : a ≤ q) : infOn x 0 q ≤ Function.leftLim x a :=
  le_left hx (jump_pos ha) fun _ hs => inf_le hx ⟨hs.1, hs.2.le.trans haq⟩

theorem ivl_lt (hx : IsCadlag x) {b : ℝ≥0} (hab : a < b) (hb : b ≤ q) : infOn x a q ≤ Function.leftLim x b :=
  le_left hx hab fun _ hs => inf_le hx ⟨hs.1, hs.2.le.trans hb⟩

theorem null_rest (hx : IsGoodPath x) (q : ℝ≥0) : volume (Icc (infOn x 0 q) (x q) \ ⋃ a : jumps x, ivl x q a) = 0 := by
  have hc := hx.cadlag
  have : Countable (jumps x) := (countable_jumps hc).to_subtype
  have hm : ∀ a : jumps x, MeasurableSet (ivl x q a) := fun a => by
    unfold ivl; split_ifs
    exacts [measurableSet_Ioo, MeasurableSet.empty]
  have hd : Pairwise (Function.onFun Disjoint fun a : jumps x => ivl x q a) := by
    have key : ∀ a b : ℝ≥0, a < b → Disjoint (ivl x q a) (ivl x q b) := fun a b hab => by
      unfold ivl
      split_ifs with h1 h2
      · rw [Ioo_disjoint_Ioo]
        exact (min_le_left _ _).trans ((ivl_lt hc hab h2).trans (le_max_right _ _))
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact disjoint_empty _
    intro a b hab
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hab) with h | h
    · exact key _ _ h
    · exact (key _ _ h).symm
  have hs : (⋃ a : jumps x, ivl x q a) ⊆ Icc (infOn x 0 q) (x q) := by
    refine iUnion_subset fun a => ?_
    unfold ivl
    split_ifs with h
    · exact fun y hy => ⟨(inf_le_left hc a.2 h).trans hy.1.le, hy.2.le.trans (inf_le hc ⟨h, le_rfl⟩)⟩
    · exact empty_subset _
  have hU : volume (⋃ a : jumps x, ivl x q a) = ENNReal.ofReal (x q - infOn x 0 q) := by
    rw [measure_iUnion hd hm, ← (hx.vertical q).tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ (hx.vertical q).summable]
    · exact tsum_congr fun a => volume_ivl q a
    · intro a
      unfold height
      split_ifs
      exacts [le_rfl, le_max_right _ _]
  rw [measure_sdiff hs (MeasurableSet.iUnion hm).nullMeasurableSet (by rw [hU]; exact ENNReal.ofReal_ne_top), hU, Real.volume_Icc,
    tsub_self]

theorem exists_eps {d : ℝ} (hd : 0 < d) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < d := exists_nat_one_div_lt hd

theorem off_of (hx : IsGoodPath x) (q : ℚ≥0) (h : z ∉ Icc (infOn x 0 q) (x q) \ ⋃ a : jumps x, ivl x q a) :
    Off q (fun s => x s) z := by
  have hc := hx.cadlag
  by_cases h1 : z < infOn x 0 q
  · obtain ⟨n, hn⟩ := exists_eps (sub_pos.2 h1)
    refine ⟨n, fun s _ => Or.inl fun t _ ht => ?_⟩
    have : infOn x 0 q ≤ x t := inf_le hc ⟨zero_le, by exact_mod_cast ht⟩
    linarith
  by_cases h2 : x q < z
  · obtain ⟨n, hn⟩ := exists_eps (sub_pos.2 h2)
    exact ⟨n, fun s hs => Or.inr ⟨q, hs, le_rfl, by linarith⟩⟩
  have h3 : z ∈ ⋃ a : jumps x, ivl x q a := by
    by_contra h4
    exact h ⟨⟨not_lt.1 h1, not_lt.1 h2⟩, h4⟩
  obtain ⟨a, ha⟩ := mem_iUnion.1 h3
  unfold ivl at ha
  split_ifs at ha with haq
  swap
  · exact ha.elim
  obtain ⟨n, hn⟩ := exists_eps (lt_min (sub_pos.2 ha.1) (sub_pos.2 ha.2))
  have hn1 := hn.trans_le (min_le_left _ _)
  have hn2 := hn.trans_le (min_le_right _ _)
  refine ⟨n, fun s hs => ?_⟩
  rcases le_or_gt (a : ℝ≥0) (s : ℝ≥0) with hsa | hsa
  · refine Or.inl fun t hst ht => ?_
    have : infOn x a q ≤ x t := inf_le hc ⟨hsa.trans (by exact_mod_cast hst), by exact_mod_cast ht⟩
    linarith
  · right
    have h5 := (hc.tendsto_nhdsLT_leftLim (a : ℝ≥0)).eventually (gt_mem_nhds (show Function.leftLim x a < z - 1 / ((n : ℝ) + 1) by linarith))
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hsa).1 h5
    obtain ⟨t, ht1, ht2⟩ := exists_rat (max_lt hsa hb)
    have hst : (s : ℝ≥0) < t := (le_max_left _ _).trans_lt ht1
    have htq : (t : ℝ≥0) < q := ht2.trans_le haq
    exact ⟨t, by exact_mod_cast hst.le, by exact_mod_cast htq.le, le_of_lt (hb' ⟨(le_max_right _ _).trans_lt ht1, ht2⟩)⟩

theorem ae_off (hx : IsGoodPath x) (q : ℚ≥0) : ∀ᵐ z : ℝ, Off q (fun s => x s) z := by
  have h := null_rest hx (q : ℝ≥0)
  filter_upwards [compl_mem_ae_iff.2 h] with z hz using off_of hx q hz

/-! ## A level which is off has its place -/

theorem core_of_off (hx : IsGoodPath x) (q : ℚ≥0) (h : Off q (fun s => x s) z) (hz : z < x q) :
    z < infOn x 0 q ∨ ∃ a ∈ jumps x, a ≤ q ∧ Function.leftLim x a < z ∧ z < infOn x a q := by
  have hc := hx.cadlag
  obtain ⟨n, hn⟩ := h
  set e : ℝ := 1 / ((n : ℝ) + 1) with he
  have he0 : 0 < e := by positivity
  -- from rational to all times
  have ext : ∀ s : ℝ≥0, s ≤ q → (∀ t : ℚ≥0, s ≤ t → t ≤ q → z + e ≤ x t) → ∀ t ∈ Icc s (q : ℝ≥0), z + e ≤ x t := by
    intro s _ h1 t ht
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2]; exact h1 q (ht.1.trans ht.2) le_rfl
    by_contra h3
    obtain ⟨b, hb, hb'⟩ := right_near' hc t (not_le.1 h3)
    obtain ⟨t', h4, h5⟩ := exists_rat (lt_min hb h2)
    have h6 : (t' : ℝ≥0) < q := h5.trans_le (min_le_right _ _)
    exact absurd (h1 t' (ht.1.trans h4.le) (by exact_mod_cast h6.le)) (not_le.2 (hb' _ h4.le (h5.trans_le (min_le_left _ _))))
  set S : Set ℝ≥0 := {s | s ≤ q ∧ ∀ t ∈ Icc s (q : ℝ≥0), z + e ≤ x t} with hS
  have hqS : (q : ℝ≥0) ∈ S := by
    refine ⟨le_rfl, fun t ht => ?_⟩
    rw [le_antisymm ht.2 ht.1]
    rcases hn q le_rfl with h1 | ⟨t, h1, h2, h3⟩
    · exact h1 q le_rfl le_rfl
    · rw [le_antisymm h2 h1] at h3
      linarith
  set a := sInf S with ha
  have haq : a ≤ q := csInf_le (OrderBot.bddBelow _) hqS
  have haS : ∀ t ∈ Icc a (q : ℝ≥0), z + e ≤ x t := by
    have h1 : ∀ t ∈ Ioc a (q : ℝ≥0), z + e ≤ x t := fun t ht => by
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨_, hqS⟩ ht.1
      exact hs.2 t ⟨hst.le, ht.2⟩
    intro t ht
    rcases ht.1.eq_or_lt with h2 | h2
    swap
    · exact h1 t ⟨h2, ht.2⟩
    rcases ht.2.eq_or_lt with h3 | h3
    · rw [h3]; exact hqS.2 q ⟨le_rfl, le_rfl⟩
    by_contra h4
    obtain ⟨b, hb, hb'⟩ := right_near' hc t (not_le.1 h4)
    obtain ⟨t', h5, h6⟩ := exists_rat (lt_min hb h3)
    exact absurd (h1 t' ⟨h2.trans_lt h5, (h6.trans_le (min_le_right _ _)).le⟩)
      (not_le.2 (hb' _ h5.le (h6.trans_le (min_le_left _ _))))
  have hinf : z < infOn x a q := lt_of_lt_of_le (by linarith) (le_infOn haq haS)
  rcases eq_or_ne a 0 with h0 | h0
  · left; rwa [h0] at hinf
  have h0' : 0 < a := pos_iff_ne_zero.2 h0
  have hJ : Function.leftLim x a ≤ z - e := by
    by_contra h1
    have h2 := (hc.tendsto_nhdsLT_leftLim a).eventually (lt_mem_nhds (not_le.1 h1))
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0').1 h2
    obtain ⟨s, h3, h4⟩ := exists_rat hb
    have h5 : (s : ℝ≥0) ≤ q := h4.le.trans haq
    rcases hn s (by exact_mod_cast h5) with h6 | ⟨t, h6, h7, h8⟩
    · have h7 : (s : ℝ≥0) ∈ S := ⟨h5, ext s h5 fun t h8 h9 => h6 t (by exact_mod_cast h8) h9⟩
      exact absurd (csInf_le (OrderBot.bddBelow _) h7) (not_le.2 h4)
    · have h6' : (s : ℝ≥0) ≤ t := by exact_mod_cast h6
      rcases lt_or_ge (t : ℝ≥0) a with h9 | h9
      · have h10 : z - e < x t := hb' ⟨h3.trans_le h6', h9⟩
        exact absurd h8 (not_le.2 h10)
      · have := haS t ⟨h9, by exact_mod_cast h7⟩
        have h8' : x t ≤ z - e := h8
        linarith
  refine Or.inr ⟨a, ?_, haq, by linarith, hinf⟩
  have h1 := haS a ⟨le_rfl, haq⟩
  show 0 < x a - Function.leftLim x a
  linarith

/-- For every time `r`: if the infimum `m` over `[r,t]` is below `x_{r-}` and `t` is good for all rational times, `m` has its place at `r`. -/
theorem core (hx : IsGoodPath x) (hrt : r < t) (hm : infOn x r t < Function.leftLim x r)
    (h : ∀ q : ℚ≥0, (q : ℝ≥0) < t → Off q (fun s => x s) (infOn x q t)) : Core x r (infOn x r t) := by
  have hc := hx.cadlag
  obtain ⟨c, hc1, hc2⟩ := exists_between hm
  obtain ⟨b, hb, hb'⟩ := right_near hc r (hc2.trans_le (left_le hx r))
  obtain ⟨q, h1, h2⟩ := exists_rat (lt_min hrt hb)
  have hqt := h2.trans_le (min_le_left _ _)
  have hqb := h2.trans_le (min_le_right _ _)
  have h3 : c ≤ infOn x r q := le_infOn h1.le fun u hu => (hb' u hu.1 (hu.2.trans_lt hqb)).le
  have h4 : infOn x r t = infOn x q t := by
    have := infOn_split hc h1.le hqt.le
    rcases min_choice (infOn x r q) (infOn x q t) with h5 | h5
    · rw [h5] at this; linarith
    · rw [this, h5]
  have h5 : infOn x q t < x q := by rw [← h4]; exact hc1.trans (hb' q h1.le hqb)
  rcases core_of_off hx q (h q hqt) h5 with h6 | ⟨a, ha, haq, h6, h7⟩
  · left
    rw [h4]
    exact h6.trans_le (inf_anti hc zero_le h1.le)
  · right
    rw [← h4] at h6 h7
    have har : a < r := by
      by_contra h8
      rcases (not_lt.1 h8).eq_or_lt with h9 | h9
      · rw [← h9] at h6; linarith
      · have : c ≤ Function.leftLim x a := le_left hc h9 fun u hu => (hb' u hu.1 ((hu.2.trans_le haq).trans hqb)).le
        linarith
    exact ⟨a, ha, har, h6, h7.trans_le (inf_anti hc har.le h1.le)⟩

/-! ## Separation -/

theorem height_eq (har : a ≤ r) : height x a r = max (infOn x a r - Function.leftLim x a) 0 := by
  rw [height, ite_eq_right (not_lt.2 har)]

theorem sep_of_core (hx : IsGoodPath x) (hrt : r < t) (hm : infOn x r t < Function.leftLim x r) (h : Core x r (infOn x r t)) :
    Separated x r t := by
  have hc := hx.cadlag
  set m := infOn x r t with hmdef
  have hs : ∀ a, a ≤ r → infOn x a t = min (infOn x a r) m := fun a ha => infOn_split hc ha hrt.le
  have hlater : ∀ b, r < b → height x b r = 0 := fun b hb => by rw [height, ite_eq_left hb]
  have hself : height x r t = 0 := by
    rw [height_eq hrt.le]
    exact max_eq_right (by linarith)
  rcases h with h | ⟨a, ha, har, h1, h2⟩
  · left
    refine ⟨?_, fun b hb => ?_⟩
    · rw [lineCoord, lineCoord, hs 0 zero_le, min_eq_right h.le]
      linarith
    · rcases lt_or_ge r b with hrb | hrb
      · exact Or.inl (hlater b hrb)
      · right
        rw [height_eq (hrb.trans hrt.le)]
        refine max_eq_right ?_
        have := inf_le_left hc hb hrb
        have h3 : infOn x b t ≤ m := by rw [hs b hrb]; exact min_le_right _ _
        linarith
  · right
    have hat : height x a t = m - Function.leftLim x a := by
      rw [height_eq (har.trans hrt).le, hs a har.le, min_eq_right h2.le]
      exact max_eq_left (by linarith)
    have har' : height x a r = infOn x a r - Function.leftLim x a := by
      rw [height_eq har.le]
      exact max_eq_left (by linarith)
    have hother : ∀ b ∈ jumps x, b ≠ a → 0 < height x b r → 0 < height x b t → height x b r = height x b t := by
      intro b hb hba h3 h4
      rcases lt_or_ge r b with hrb | hrb
      · rw [hlater b hrb] at h3; exact absurd h3 (lt_irrefl _)
      rcases hrb.eq_or_lt with hrb' | hrb'
      · rw [hrb', hself] at h4; exact absurd h4 (lt_irrefl _)
      rw [height_eq hrb, height_eq (hrb.trans hrt.le), hs b hrb]
      rcases lt_or_gt_of_ne hba with h5 | h5
      · have := ivl_lt hc h5 har.le
        rw [min_eq_left (by linarith)]
      · have := ivl_lt hc h5 hrb
        rw [height_eq (hrb.trans hrt.le), hs b hrb, max_eq_right] at h4
        · exact absurd h4 (lt_irrefl _)
        · have := min_le_right (infOn x b r) m
          linarith
    have hline : lineCoord x r = lineCoord x t := by
      rw [lineCoord, lineCoord, hs 0 zero_le, min_eq_left ((inf_le_left hc ha har.le).trans h1.le)]
    have hfall : infOn x a r < x a := by
      have := hx.fall a ha (r - a) (tsub_pos_of_lt har)
      rwa [add_tsub_cancel_of_le har.le] at this
    refine ⟨a, ⟨ha, har, by rw [hat]; linarith, by rw [hat, har']; linarith, ?_, hline, hother⟩, ?_⟩
    · rw [har', jump]; linarith
    · rintro b ⟨hb, hbr, h3, h4, -, -, -⟩
      by_contra hba
      exact h4.ne (hother b hb hba (h3.trans h4) h3).symm

/-! ## The two special ends -/

theorem const_before (hx : IsGoodPath x) (ht : t ∈ jumps x) (hrt : r < t) :
    ∃ b, r ≤ b ∧ b < t ∧ ∀ s ∈ Ioo b t, infOn x r s = infOn x r t := by
  have hc := hx.cadlag
  obtain ⟨_, ⟨u, hu, rfl⟩, h1⟩ := exists_lt_of_csInf_lt ((nonempty_Ico.2 hrt).image x) (hx.strict t ht r hrt)
  obtain ⟨c, h2, h3⟩ := exists_between h1
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hrt).1 ((hc.tendsto_nhdsLT_leftLim t).eventually (lt_mem_nhds h3))
  refine ⟨max u b, hu.1.trans (le_max_left _ _), max_lt hu.2 hb, fun s hs => ?_⟩
  have hus := (le_max_left u b).trans_lt hs.1
  have h4 : c ≤ infOn x s t := le_infOn hs.2.le fun v hv => by
    rcases hv.2.eq_or_lt with h5 | h5
    · rw [h5]; exact h3.le.trans (left_le hx t)
    · exact le_of_lt (hb' ⟨((le_max_right u b).trans_lt hs.1).trans_le hv.1, h5⟩)
  rw [infOn_split hc (hu.1.trans hus.le) hs.2.le, min_eq_left]
  exact (inf_le hc ⟨hu.1, hus.le⟩).trans (h2.le.trans h4)

/-- After the descent of the jump `r` the path has been below `x_{r-}`. -/
theorem below_of_descent (hx : IsGoodPath x) (h : circleTime x r 0 < t) :
    r < t ∧ infOn x r t < Function.leftLim x r := by
  have hc := hx.cadlag
  have hne : {s | r ≤ s ∧ x s < Function.leftLim x r + 0}.Nonempty := by
    by_contra h1
    refine hx.unbdd ⟨min (infOn x 0 r) (Function.leftLim x r), ?_⟩
    rintro _ ⟨s, rfl⟩
    rcases le_total s r with h2 | h2
    · exact (min_le_left _ _).trans (inf_le hc ⟨zero_le, h2⟩)
    · refine (min_le_right _ _).trans (not_lt.1 fun h3 => h1 ⟨s, h2, by simpa using h3⟩)
  obtain ⟨s, ⟨hs1, hs2⟩, hst⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨hs1.trans_lt hst, (inf_le hc ⟨hs1, hst.le⟩).trans_lt (by simpa using hs2)⟩

end MoT.S33M1
