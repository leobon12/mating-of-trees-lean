import MoT.Num.N14_EB
import MoT.S33P1Def
import IGBlueprint.Lib.PathMeasurable

/-! # The counts of the gaps of the contacts are measurable: the excursions are listed through rational times -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Anc8 MoT.S08A

variable {a : Stage}

theorem measurable_stage_eta (t : ℝ≥0) : Measurable fun a : Stage => a.η t :=
  IGBlueprint.Lib.PathMeasurable.measurable_eta_at t

/-- A listing of the rational times. -/
def rt (n : ℕ) : ℝ≥0 := (((exists_surjective_nat ℚ≥0).choose n : ℚ≥0) : ℝ≥0)

theorem rt_of (q : ℚ≥0) : ∃ n, rt n = (q : ℝ≥0) := by
  obtain ⟨n, hn⟩ := (exists_surjective_nat ℚ≥0).choose_spec q
  exact ⟨n, by rw [rt, hn]⟩

theorem exists_rt_btwn {x y : ℝ≥0} (h : x < y) : ∃ n, x < rt n ∧ rt n < y := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h0 : (0 : ℚ) ≤ q := by
    have : (0 : ℝ) ≤ q := x.coe_nonneg.trans h1.le
    exact_mod_cast this
  lift q to ℚ≥0 using h0
  obtain ⟨n, hn⟩ := rt_of q
  have e : ((rt n : ℝ≥0) : ℝ) = ((q : ℚ) : ℝ) := by rw [hn]; norm_cast
  exact ⟨n, NNReal.coe_lt_coe.1 (e ▸ h1), NNReal.coe_lt_coe.1 (e ▸ h2)⟩

/-- There is a contact between the times `s` and `u`, read on the rational times. -/
def hit (a : Stage) (s u : ℝ≥0) : Prop :=
  (⨅ (n : ℕ) (_ : rt n ∈ Icc s u), ENNReal.ofReal |(a.η (rt n)).im|) = 0

theorem measurableSet_hit (s u : ℝ≥0) : MeasurableSet {a : Stage | hit a s u} := by
  have : Measurable fun a : Stage => ⨅ (n : ℕ) (_ : rt n ∈ Icc s u), ENNReal.ofReal |(a.η (rt n)).im| :=
    Measurable.iInf fun n => Measurable.iInf fun _ =>
      (continuous_abs.measurable.comp (Complex.measurable_im.comp (measurable_stage_eta _))).ennreal_ofReal
  exact this (measurableSet_singleton 0)

theorem hit_iff (h : Chord a) {s u : ℝ≥0} (hsu : s < u) : hit a s u ↔ ∃ t ∈ Icc s u, t ∈ zeros a := by
  have hc : Continuous fun t => |(a.η t).im| := continuous_abs.comp (Complex.continuous_im.comp h.cont)
  constructor
  · intro hh
    obtain ⟨t, ht, hm⟩ := (isCompact_Icc (a := s) (b := u)).exists_isMinOn ⟨s, le_rfl, hsu.le⟩ hc.continuousOn
    refine ⟨t, ht, (mem_zeros h).2 ?_⟩
    have : ENNReal.ofReal |(a.η t).im| ≤ 0 := by
      rw [← hh]
      exact le_iInf₂ fun n hn => ENNReal.ofReal_le_ofReal (hm hn)
    exact abs_nonpos_iff.1 (ENNReal.ofReal_eq_zero.1 (le_zero_iff.1 this))
  · rintro ⟨t, ht, hz⟩
    have h0 : (a.η t).im = 0 := (mem_zeros h).1 hz
    refine le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun e he => ?_)
    have ho : IsOpen {v : ℝ≥0 | ENNReal.ofReal |(a.η v).im| < e} :=
      isOpen_lt (ENNReal.continuous_ofReal.comp hc) continuous_const
    have htm : t ∈ {v : ℝ≥0 | ENNReal.ofReal |(a.η v).im| < e} := by simpa [h0] using he
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ho t htm
    -- a rational time of `(s, u)` near `t`
    obtain ⟨x, y, hxy, hsub⟩ : ∃ x y : ℝ≥0, x < y ∧ Ioo x y ⊆ Icc s u ∩ Metric.ball t d := by
      have : t ∈ closure (Ioo s u) := by rw [closure_Ioo hsu.ne]; exact ht
      obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 this _ Metric.isOpen_ball (Metric.mem_ball_self hd)
      obtain ⟨y, hy, hsub⟩ := exists_Ico_subset_of_mem_nhds
        ((isOpen_Ioo.inter Metric.isOpen_ball).mem_nhds (show v ∈ Ioo s u ∩ Metric.ball t d from ⟨hv2, hv1⟩))
        ⟨v + 1, lt_add_one v⟩
      exact ⟨v, y, hy, (Ioo_subset_Ico_self.trans hsub).trans (inter_subset_inter_left _ Ioo_subset_Icc_self)⟩
    obtain ⟨n, h1, h2⟩ := exists_rt_btwn hxy
    have hn := hsub ⟨h1, h2⟩
    exact (iInf₂_le n hn.1).trans (le_of_lt (hball hn.2))

/-- The end of the excursion around the time `s`. -/
def gapEnd (a : Stage) (s : ℝ≥0) : ℝ≥0 := (⨅ (n : ℕ) (_ : s < rt n ∧ hit a s (rt n)), (rt n : ℝ≥0∞)).toNNReal

/-- The beginning of the excursion around the time `s`. -/
def gapStart (a : Stage) (s : ℝ≥0) : ℝ≥0 := (⨆ (n : ℕ) (_ : rt n < s ∧ hit a (rt n) s), (rt n : ℝ≥0∞)).toNNReal

theorem measurable_gapEnd (s : ℝ≥0) : Measurable fun a : Stage => gapEnd a s := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun n => ?_)
  by_cases hn : s < rt n
  · have e : (fun a : Stage => ⨅ (_ : s < rt n ∧ hit a s (rt n)), (rt n : ℝ≥0∞)) =
        fun a => if a ∈ {a : Stage | hit a s (rt n)} then (rt n : ℝ≥0∞) else ⊤ := by
      funext a
      by_cases ha : hit a s (rt n) <;> simp [hn, ha]
    rw [e]
    exact Measurable.ite (measurableSet_hit _ _) measurable_const measurable_const
  · simp [hn]

theorem measurable_gapStart (s : ℝ≥0) : Measurable fun a : Stage => gapStart a s := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iSup fun n => ?_)
  by_cases hn : rt n < s
  · have e : (fun a : Stage => ⨆ (_ : rt n < s ∧ hit a (rt n) s), (rt n : ℝ≥0∞)) =
        fun a => if a ∈ {a : Stage | hit a (rt n) s} then (rt n : ℝ≥0∞) else 0 := by
      funext a
      by_cases ha : hit a (rt n) s <;> simp [hn, ha]
    rw [e]
    exact Measurable.ite (measurableSet_hit _ _) measurable_const measurable_const
  · simp [hn]

section

variable {T s : ℝ≥0} (h : Chord a) {g : ArcGap a T} (hs : s ∈ Ioo g.1.1 g.1.2)
include h hs

theorem gapEnd_eq : gapEnd a s = g.1.2 := by
  have key : (⨅ (n : ℕ) (_ : s < rt n ∧ hit a s (rt n)), (rt n : ℝ≥0∞)) = (g.1.2 : ℝ≥0∞) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun e he => ?_) (le_iInf₂ fun n hn => ?_)
    · obtain ⟨y, hy1, hy2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
      obtain ⟨n, h1, h2⟩ := exists_rt_btwn (ENNReal.coe_lt_coe.1 hy1)
      have hsn : s < rt n := hs.2.trans h1
      refine (iInf₂_le n ⟨hsn, (hit_iff h hsn).2 ⟨g.1.2, ⟨hs.2.le, h1.le⟩, g.2.1.right⟩⟩).trans ?_
      exact (ENNReal.coe_le_coe.2 h2.le).trans hy2.le
    · obtain ⟨t, ht, hz⟩ := (hit_iff h hn.1).1 hn.2
      refine ENNReal.coe_le_coe.2 (le_trans (not_lt.1 fun hlt => ?_) ht.2)
      exact g.2.1.empty t ⟨hs.1.trans_le ht.1, hlt⟩ hz
  rw [gapEnd, key, ENNReal.toNNReal_coe]

theorem gapStart_eq : gapStart a s = g.1.1 := by
  have key : (⨆ (n : ℕ) (_ : rt n < s ∧ hit a (rt n) s), (rt n : ℝ≥0∞)) = (g.1.1 : ℝ≥0∞) := by
    refine le_antisymm (iSup₂_le fun n hn => ?_) (le_of_forall_lt_imp_le_of_dense fun e he => ?_)
    · obtain ⟨t, ht, hz⟩ := (hit_iff h hn.1).1 hn.2
      refine ENNReal.coe_le_coe.2 (le_trans ht.1 (not_lt.1 fun hlt => ?_))
      exact g.2.1.empty t ⟨hlt, ht.2.trans_lt hs.2⟩ hz
    · obtain ⟨y, hy1, hy2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
      have hyg := ENNReal.coe_lt_coe.1 hy2
      obtain ⟨n, h1, h2⟩ := exists_rt_btwn hyg
      have hns : rt n < s := h2.trans hs.1
      refine le_trans ?_ (le_iSup₂ n ⟨hns, (hit_iff h hns).2 ⟨g.1.1, ⟨h2.le, hs.1.le⟩, g.2.1.left⟩⟩)
      exact hy1.le.trans (ENNReal.coe_le_coe.2 h1.le)
  rw [gapStart, key, ENNReal.toNNReal_coe]

end

/-- The position at a time which depends on the chord, as a limit along dyadic times. -/
def posAt (a : Stage) (t : ℝ≥0) : ℝ := limUnder atTop fun k : ℕ => pos a ((⌈t * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k)

theorem measurable_posAt {t : Stage → ℝ≥0} (ht : Measurable t) : Measurable fun a => posAt a (t a) := by
  refine (StronglyMeasurable.limUnder fun k => Measurable.stronglyMeasurable ?_).measurable
  have h1 : Measurable fun p : ℕ × Stage => pos p.2 ((p.1 : ℝ≥0) / 2 ^ k) :=
    measurable_from_prod_countable_right fun m => by
      exact Complex.measurable_re.comp (measurable_stage_eta ((m : ℝ≥0) / 2 ^ k))
  have h2 : Measurable fun a => ⌈t a * 2 ^ k⌉₊ := Nat.measurable_ceil.comp (ht.mul_const _)
  exact h1.comp (h2.prodMk measurable_id)

theorem posAt_eq (h : Chord a) (t : ℝ≥0) : posAt a t = pos a t := by
  refine Tendsto.limUnder_eq ?_
  have hlim : Tendsto (fun k : ℕ => (⌈t * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k) atTop (𝓝 t) := by
    refine NNReal.tendsto_coe.1 ?_
    have := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) t.coe_nonneg).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    exact this.congr fun k => by simp only [Function.comp_apply]; push_cast; rfl
  exact ((Complex.continuous_re.comp h.cont).tendsto t).comp hlim

/-- The `n`-th rational time is the first one listed in its excursion. -/
def Rep (a : Stage) (n : ℕ) : Prop :=
  (a.η (rt n)).im ≠ 0 ∧ (∃ m, rt n < rt m ∧ hit a (rt n) (rt m)) ∧
    ∀ k < n, rt k ∉ Ioo (gapStart a (rt n)) (gapEnd a (rt n))

theorem measurableSet_Rep (n : ℕ) : MeasurableSet {a : Stage | Rep a n} := by
  have h1 : MeasurableSet {a : Stage | (a.η (rt n)).im ≠ 0} :=
    ((Complex.measurable_im.comp (measurable_stage_eta _)) (measurableSet_singleton 0)).compl
  have h2 : MeasurableSet {a : Stage | ∃ m, rt n < rt m ∧ hit a (rt n) (rt m)} := by
    have e : {a : Stage | ∃ m, rt n < rt m ∧ hit a (rt n) (rt m)} = ⋃ (m) (_ : rt n < rt m), {a | hit a (rt n) (rt m)} := by
      ext; simp
    rw [e]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => measurableSet_hit _ _
  have h3 : MeasurableSet {a : Stage | ∀ k < n, rt k ∉ Ioo (gapStart a (rt n)) (gapEnd a (rt n))} := by
    have e : {a : Stage | ∀ k < n, rt k ∉ Ioo (gapStart a (rt n)) (gapEnd a (rt n))} =
        ⋂ (k) (_ : k < n), ({a | gapStart a (rt n) < rt k} ∩ {a | rt k < gapEnd a (rt n)})ᶜ := by
      ext a
      simp only [mem_setOf_eq, mem_iInter, mem_compl_iff, mem_inter_iff, mem_Ioo]
    rw [e]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      ((measurableSet_lt (measurable_gapStart _) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_gapEnd _))).compl
  exact h1.inter (h2.inter h3)

/-- A listed excursion is an excursion. -/
theorem Rep.gap (h : Chord a) {n : ℕ} (hn : Rep a n) :
    ∃ (T : ℝ≥0) (g : ArcGap a T), rt n ∈ Ioo g.1.1 g.1.2 ∧ gapStart a (rt n) = g.1.1 ∧ gapEnd a (rt n) = g.1.2 := by
  obtain ⟨h1, ⟨m, hm, hh⟩, -⟩ := hn
  obtain ⟨T, hT, hz⟩ := (hit_iff h hm).1 hh
  have hs : rt n ∉ zeros a := fun hz' => h1 ((mem_zeros h).1 hz')
  obtain ⟨g, hg⟩ := exists_gap_of_not_mem h hz hT.1 hs
  exact ⟨T, g, hg, gapStart_eq h hg, gapEnd_eq h hg⟩

/-- Every gap of the contacts is listed. -/
theorem exists_rep (h : Chord a) {l r : ℝ} (hg : RealGap (contacts a) l r) :
    ∃ n, Rep a n ∧ posAt a (gapStart a (rt n)) = l ∧ posAt a (gapEnd a (rt n)) = r := by
  obtain ⟨T, hT, -, eT⟩ := exists_of_mem_contacts h hg.2.2.2.1
  obtain ⟨g, gp, gq⟩ := exists_arcGap h hT hg (le_of_eq eT.symm)
  have hex : ∃ n, rt n ∈ Ioo g.1.1 g.1.2 := exists_rt_btwn g.2.1.lt
  set n := Nat.find hex with hn
  have hns : rt n ∈ Ioo g.1.1 g.1.2 := Nat.find_spec hex
  have e0 := gapStart_eq h hns
  have e1 := gapEnd_eq h hns
  refine ⟨n, ⟨fun h0 => g.2.1.empty _ hns ((mem_zeros h).2 h0), ?_, fun k hk => ?_⟩, ?_, ?_⟩
  · obtain ⟨m, hm1, -⟩ := exists_rt_btwn (lt_add_one g.1.2)
    have hsm : rt n < rt m := hns.2.trans hm1
    exact ⟨m, hsm, (hit_iff h hsm).2 ⟨g.1.2, ⟨hns.2.le, hm1.le⟩, g.2.1.right⟩⟩
  · rw [e0, e1]; exact Nat.find_min hex hk
  · rw [posAt_eq h, e0]; exact gp
  · rw [posAt_eq h, e1]; exact gq

/-- The length of an open interval with variable end points, as a supremum over rational intervals. -/
theorem measure_Ioo_eq_iSup (ν : Measure ℝ) (l r : ℝ) :
    ν (Ioo l r) = ⨆ p : ℚ × ℚ, if l < p.1 ∧ (p.2 : ℝ) < r then ν (Ioo (p.1 : ℝ) p.2) else 0 := by
  set I : ℚ × ℚ → Set ℝ := fun p => if l < p.1 ∧ (p.2 : ℝ) < r then Ioo (p.1 : ℝ) p.2 else ∅ with hI
  have e : Ioo l r = ⋃ p, I p := by
    ext x
    simp only [mem_iUnion, hI]
    constructor
    · intro hx
      obtain ⟨p, p1, p2⟩ := exists_rat_btwn hx.1
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn hx.2
      exact ⟨(p, q), by rw [if_pos ⟨p1, q2⟩]; exact ⟨p2, q1⟩⟩
    · rintro ⟨p, hp⟩
      split_ifs at hp with hc
      · exact ⟨hc.1.trans hp.1, hp.2.trans hc.2⟩
      · exact hp.elim
  have hdir : Directed (· ⊆ ·) I := by
    intro p q
    by_cases hp : l < p.1 ∧ (p.2 : ℝ) < r
    · by_cases hq : l < q.1 ∧ (q.2 : ℝ) < r
      · have hm : l < ((min p.1 q.1 : ℚ) : ℝ) ∧ ((max p.2 q.2 : ℚ) : ℝ) < r := by
          push_cast
          exact ⟨lt_min hp.1 hq.1, max_lt hp.2 hq.2⟩
        refine ⟨(min p.1 q.1, max p.2 q.2), ?_, ?_⟩
        · simp only [hI, if_pos hp, if_pos hm]
          exact Ioo_subset_Ioo (by push_cast; exact min_le_left _ _) (by push_cast; exact le_max_left _ _)
        · simp only [hI, if_pos hq, if_pos hm]
          exact Ioo_subset_Ioo (by push_cast; exact min_le_right _ _) (by push_cast; exact le_max_right _ _)
      · exact ⟨p, Subset.rfl, by simp only [hI, if_neg hq]; exact empty_subset _⟩
    · exact ⟨q, by simp only [hI, if_neg hp]; exact empty_subset _, Subset.rfl⟩
  rw [e, hdir.measure_iUnion]
  refine iSup_congr fun p => ?_
  simp only [hI]
  split_ifs
  · rfl
  · exact measure_empty

theorem measurable_qLen_Ioo (γ : ℝ) {α : Type*} [MeasurableSpace α] {H : α → HField} {l r : α → ℝ} (hH : Measurable H)
    (hl : Measurable l) (hr : Measurable r) : Measurable fun x => qLen γ (H x) (Ioo (l x) (r x)) := by
  have e : (fun x => qLen γ (H x) (Ioo (l x) (r x))) = fun x => ⨆ p : ℚ × ℚ,
      if l x < p.1 ∧ (p.2 : ℝ) < r x then qLen γ (H x) (Ioo (p.1 : ℝ) p.2) else 0 :=
    funext fun x => measure_Ioo_eq_iSup _ _ _
  rw [e]
  refine Measurable.iSup fun p => Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt hl measurable_const).inter (measurableSet_lt measurable_const hr)
  · exact (Measure.measurable_coe measurableSet_Ioo).comp ((S33P1.measurable_qLen γ).comp hH)

/-- The count through the listed excursions; it is measurable in the chord and the field. -/
def countList (γ w : ℝ) (ε : ℝ) (p : Stage × HField) : Measure ℝ :=
  ENNReal.ofReal (ε ^ aExp γ w / bankK γ w) •
    Measure.sum fun n : ℕ =>
      if Rep p.1 n ∧ ENNReal.ofReal ε < qLen γ p.2 (Ioo (posAt p.1 (gapStart p.1 (rt n))) (posAt p.1 (gapEnd p.1 (rt n))))
      then Measure.dirac (posAt p.1 (gapStart p.1 (rt n))) else 0

theorem measurable_countList (γ w ε : ℝ) : Measurable (countList γ w ε) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hl : ∀ n, Measurable fun p : Stage × HField => posAt p.1 (gapStart p.1 (rt n)) := fun n =>
    (measurable_posAt (measurable_gapStart _)).comp measurable_fst
  have hr : ∀ n, Measurable fun p : Stage × HField => posAt p.1 (gapEnd p.1 (rt n)) := fun n =>
    (measurable_posAt (measurable_gapEnd _)).comp measurable_fst
  simp only [countList, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hB]
  refine Measurable.const_mul (Measurable.ennreal_tsum fun n => ?_) _
  have hS : MeasurableSet {p : Stage × HField | Rep p.1 n ∧ ENNReal.ofReal ε <
      qLen γ p.2 (Ioo (posAt p.1 (gapStart p.1 (rt n))) (posAt p.1 (gapEnd p.1 (rt n))))} :=
    (measurable_fst (measurableSet_Rep n)).inter
      (measurableSet_lt measurable_const (measurable_qLen_Ioo γ measurable_snd (hl n) (hr n)))
  have e : (fun p : Stage × HField => (if Rep p.1 n ∧ ENNReal.ofReal ε < qLen γ p.2
        (Ioo (posAt p.1 (gapStart p.1 (rt n))) (posAt p.1 (gapEnd p.1 (rt n))))
      then Measure.dirac (posAt p.1 (gapStart p.1 (rt n))) else 0) B) =
      fun p => if Rep p.1 n ∧ ENNReal.ofReal ε < qLen γ p.2
        (Ioo (posAt p.1 (gapStart p.1 (rt n))) (posAt p.1 (gapEnd p.1 (rt n))))
      then B.indicator 1 (posAt p.1 (gapStart p.1 (rt n))) else 0 := by
    funext p
    split_ifs
    · rw [Measure.dirac_apply' _ hB]
    · rfl
  rw [e]
  exact Measurable.ite hS ((measurable_one.indicator hB).comp (hl n)) measurable_const

/-- On the chord the two counts agree. -/
theorem countMeas_eq_countList (h : Chord a) (γ w ε : ℝ) (f : HField) :
    countMeas γ w (contacts a) f ε = countList γ w ε (a, f) := by
  unfold countMeas countList
  congr 1
  set S : Set ℕ := {n | Rep a n ∧ ENNReal.ofReal ε <
    qLen γ f (Ioo (posAt a (gapStart a (rt n))) (posAt a (gapEnd a (rt n))))} with hS
  have hmem : ∀ n : S, RealGap (contacts a) (posAt a (gapStart a (rt n))) (posAt a (gapEnd a (rt n))) := by
    intro n
    obtain ⟨T, g, -, e0, e1⟩ := Rep.gap h n.2.1
    rw [posAt_eq h, posAt_eq h, e0, e1]
    exact realGap_of_arcGap h g
  let F : S → {g : ℝ × ℝ // RealGap (contacts a) g.1 g.2 ∧ ENNReal.ofReal ε < qLen γ f (Ioo g.1 g.2)} :=
    fun n => ⟨(posAt a (gapStart a (rt n)), posAt a (gapEnd a (rt n))), hmem n, n.2.2⟩
  have hinj : Function.Injective F := by
    intro m n e
    have e' : posAt a (gapStart a (rt m)) = posAt a (gapStart a (rt n)) := congrArg (fun x => x.1.1) e
    obtain ⟨T, g, hg, e0, e1⟩ := Rep.gap h m.2.1
    obtain ⟨T', g', hg', e0', e1'⟩ := Rep.gap h n.2.1
    rw [posAt_eq h, posAt_eq h, e0, e0'] at e'
    have h00 : g.1.1 = g'.1.1 :=
      le_antisymm (le_of_pos_le h g.2.1.left g'.2.1.left e'.le) (le_of_pos_le h g'.2.1.left g.2.1.left e'.ge)
    have h11 : g.1.2 = g'.1.2 := by
      refine le_antisymm (not_lt.1 fun hc => ?_) (not_lt.1 fun hc => ?_)
      · exact g.2.1.empty g'.1.2 ⟨h00 ▸ g'.2.1.lt, hc⟩ g'.2.1.right
      · exact g'.2.1.empty g.1.2 ⟨h00 ▸ g.2.1.lt, hc⟩ g.2.1.right
    have hmn : rt m ∈ Ioo (gapStart a (rt n)) (gapEnd a (rt n)) := by rw [e0', e1', ← h00, ← h11]; exact hg
    have hnm : rt n ∈ Ioo (gapStart a (rt m)) (gapEnd a (rt m)) := by rw [e0, e1, h00, h11]; exact hg'
    refine Subtype.ext (le_antisymm (not_lt.1 fun hc => ?_) (not_lt.1 fun hc => ?_))
    · exact m.2.1.2.2 _ hc hnm
    · exact n.2.1.2.2 _ hc hmn
  have hsurj : Function.Surjective F := by
    rintro ⟨⟨l, r⟩, hg, hν⟩
    obtain ⟨n, hn, e0, e1⟩ := exists_rep h hg
    have hnS : n ∈ S := ⟨hn, by rw [e0, e1]; exact hν⟩
    exact ⟨⟨n, hnS⟩, Subtype.ext (Prod.ext e0 e1)⟩
  refine Measure.ext fun B hB => ?_
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  rw [← (Equiv.ofBijective F ⟨hinj, hsurj⟩).tsum_eq]
  have e : ∀ n : ℕ, (if Rep a n ∧ ENNReal.ofReal ε <
        qLen γ f (Ioo (posAt a (gapStart a (rt n))) (posAt a (gapEnd a (rt n))))
      then Measure.dirac (posAt a (gapStart a (rt n))) else 0) B =
      S.indicator (fun n => Measure.dirac (posAt a (gapStart a (rt n))) B) n := by
    intro n
    by_cases hn : n ∈ S
    · rw [indicator_of_mem hn, if_pos (show _ ∧ _ from hn)]
    · rw [indicator_of_notMem hn, if_neg (show ¬(_ ∧ _) from hn)]; rfl
  simp_rw [e]
  rw [← tsum_subtype S fun n => Measure.dirac (posAt a (gapStart a (rt n))) B]
  rfl

end MoT.N14
