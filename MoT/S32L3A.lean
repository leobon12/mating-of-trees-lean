import MoT.S32L6CJ

/-!
# 32.L3, part A: the excursion before a time, from the path strictly before that time

`tr t c` is a sequence of values at the dense times `q n`, cut off at the time `t`. The left limit, the old minimum, and "the last zero is
before `t - s`" are read from the cut sequences of the path and of the local time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L3

open MoT.Lev MoT.Sk31 MoT.S32L6C

/-- The values strictly before `t`. -/
def tr {E : Type*} [Zero E] (t : ℝ≥0) (c : ℕ → E) (n : ℕ) : E := if q n < t then c n else 0

/-- `q n` is within `1/(m+1)` before `u` (every `n` is allowed for `u = 0`). -/
def Near (m : ℕ) (u : ℝ≥0) (n : ℕ) : Prop := u = 0 ∨ (u < q n + 1 / ((m : ℝ≥0) + 1) ∧ q n < u)

theorem exists_near (m : ℕ) (u : ℝ≥0) : ∃ n, Near m u n := by
  rcases eq_or_ne u 0 with h | h
  · exact ⟨0, .inl h⟩
  · obtain ⟨n, h1, h2⟩ := exists_q (tsub_lt_self (pos_iff_ne_zero.2 h) (by positivity : (0 : ℝ≥0) < 1 / ((m : ℝ≥0) + 1)))
    exact ⟨n, .inr ⟨lt_add_of_tsub_lt_right h1, h2⟩⟩

/-- The left limit at `u`, from the values. -/
def lc (x : ℝ≥0 × (ℕ → ℝ)) : ℝ := limsup (fun m => x.2 (Nat.find (exists_near m x.1))) atTop

/-- The infimum over the times before `t`, from the values. -/
def old (x : ℝ≥0 × (ℕ → ℝ)) : ℝ := (⨅ n, if q n < x.1 then (x.2 n : EReal) else ⊤).toReal

/-- "The local time does not increase between a time before `t - s` and `t`." -/
def Ok (s : ℝ≥0) (x : ℝ≥0 × (ℕ → ℝ≥0)) : Prop := ∃ n, q n + s < x.1 ∧ ∀ m, q m < x.1 → x.2 m ≤ x.2 n

/-- The current excursion read back from `t`, from the values before `t`. -/
def bk (x : ℝ≥0 × (ℕ → ℝ) × (ℕ → ℝ≥0)) (s : ℝ≥0) : ℝ := if Ok s (x.1, x.2.2) then lc (x.1 - s, x.2.1) - old (x.1, x.2.1) else 0

/-! ## Measurability -/

theorem measurable_lc : Measurable lc := by
  refine Measurable.limsup fun m => ?_
  have h1 : Measurable fun u : ℝ≥0 => Nat.find (exists_near m u) := by
    refine measurable_find (exists_near m) fun n => ?_
    have : {u : ℝ≥0 | Near m u n} = {0} ∪ (Iio (q n + 1 / ((m : ℝ≥0) + 1)) ∩ Ioi (q n)) := by
      ext u; simp [Near]
    rw [this]
    exact (measurableSet_singleton _).union (measurableSet_Iio.inter measurableSet_Ioi)
  have h2 : Measurable fun z : ℕ × (ℕ → ℝ) => z.2 z.1 := measurable_from_prod_countable_right fun k => measurable_pi_apply k
  exact h2.comp ((h1.comp measurable_fst).prodMk measurable_snd)

theorem measurable_old : Measurable old := by
  refine measurable_ereal_toReal.comp (Measurable.iInf fun n => ?_)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_coe_real_ereal.comp ((measurable_pi_apply n).comp measurable_snd)) measurable_const

theorem measurableSet_ok (s : ℝ≥0) : MeasurableSet {x | Ok s x} := by
  have : {x | Ok s x} = ⋃ n, ({x : ℝ≥0 × (ℕ → ℝ≥0) | q n + s < x.1} ∩ ⋂ m, ({x : ℝ≥0 × (ℕ → ℝ≥0) | q m < x.1}ᶜ ∪ {x | x.2 m ≤ x.2 n})) := by
    ext x
    simp only [Ok, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [this]
  refine .iUnion fun n => (measurableSet_lt measurable_const measurable_fst).inter (.iInter fun m =>
    (measurableSet_lt measurable_const measurable_fst).compl.union (measurableSet_le ?_ ?_))
  · exact (measurable_pi_apply m).comp measurable_snd
  · exact (measurable_pi_apply n).comp measurable_snd

theorem measurable_bk : Measurable bk := by
  refine measurable_pi_iff.2 fun s => Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) (measurableSet_ok s)
  · exact (measurable_lc.comp ((measurable_fst.sub_const s).prodMk (measurable_fst.comp measurable_snd))).sub
      (measurable_old.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem measurable_tr (c : ℕ → ℝ) : Measurable fun t : ℝ≥0 => tr t c :=
  measurable_pi_iff.2 fun _ => Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem measurable_tr' (c : ℕ → ℝ≥0) : Measurable fun t : ℝ≥0 => tr t c :=
  measurable_pi_iff.2 fun _ => Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-! ## The values on one path -/

variable {y : ℝ≥0 → ℝ} {ℓ : ℝ≥0 → ℝ≥0}

theorem lc_eq (hy : IsCadlag y) {u t : ℝ≥0} (hu : 0 < u) (hut : u ≤ t) : lc (u, tr t (code y)) = Function.leftLim y u := by
  have hn : ∀ m, u < q (Nat.find (exists_near m u)) + 1 / ((m : ℝ≥0) + 1) ∧ q (Nat.find (exists_near m u)) < u := fun m =>
    (Nat.find_spec (exists_near m u)).resolve_left hu.ne'
  have h1 : Tendsto (fun m => q (Nat.find (exists_near m u))) atTop (𝓝[<] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun m => (hn m).2⟩
    have h0 : Tendsto (fun m : ℕ => u - 1 / ((m : ℝ≥0) + 1)) atTop (𝓝 (u - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rw [tsub_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun m => tsub_le_iff_right.2 (hn m).1.le) fun m => (hn m).2.le
  have h2 := (hy.tendsto_nhdsLT_leftLim u).comp h1
  refine Tendsto.limsup_eq (h2.congr fun m => ?_)
  show y _ = tr t (code y) _
  rw [tr, ite_eq_left ((hn m).2.trans_le hut)]; rfl

theorem bdd (hy : IsCadlag y) (t : ℝ≥0) : BddBelow (y '' Icc 0 t) :=
  (isBounded_image_of_isCadlag_of_isCompact hy isCompact_Icc).bddBelow

theorem old_eq (hy : IsCadlag y) {t : ℝ≥0} (ht : 0 < t) : old (t, tr t (code y)) = oldMin y t := by
  have hb : BddBelow (y '' Ico 0 t) := (bdd hy t).mono (image_mono Ico_subset_Icc_self)
  have hne : (y '' Ico 0 t).Nonempty := ⟨_, 0, ⟨le_rfl, ht⟩, rfl⟩
  have e : (⨅ n, if q n < t then ((tr t (code y) n : ℝ) : EReal) else ⊤) = (oldMin y t : EReal) := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => ?_)
    · obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      obtain ⟨_, ⟨u, hu, rfl⟩, hur⟩ := exists_lt_of_csInf_lt hne (EReal.coe_lt_coe_iff.1 hr1)
      have h1 : ∀ᶠ w in 𝓝[>] u, y w < r := (hy.1 u).tendsto (Iio_mem_nhds hur)
      obtain ⟨b, hb', h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hu.2).1 h1
      obtain ⟨n, hn1, hn2⟩ := exists_q (lt_min hb' hu.2)
      refine (iInf_le _ n).trans_lt ?_
      have hnt : q n < t := hn2.trans_le (min_le_right _ _)
      rw [ite_eq_left hnt, tr, ite_eq_left hnt]
      exact (EReal.coe_lt_coe_iff.2 (h2 ⟨hn1, hn2.trans_le (min_le_left _ _)⟩)).trans hr2
    · split_ifs with h
      · rw [tr, ite_eq_left h]
        exact EReal.coe_le_coe_iff.2 (csInf_le hb ⟨q n, ⟨zero_le, h⟩, rfl⟩)
      · exact le_top
  rw [old]
  show (⨅ n, if q n < t then ((tr t (code y) n : ℝ) : EReal) else ⊤).toReal = _
  rw [e, EReal.toReal_coe]

/-- What is used of one path. -/
structure Path1 (y : ℝ≥0 → ℝ) (ℓ : ℝ≥0 → ℝ≥0) : Prop where
  cad : IsCadlag y
  lad : LadderPath y
  clock : IsClock (infSet y) ℓ
  closed : IsClosed (infSet y)

theorem zero_mem (y : ℝ≥0 → ℝ) : (0 : ℝ≥0) ∈ infSet y := by simp [infSet, infOn]

variable {a b t : ℝ≥0}

/-- The local time around a gap. -/
theorem ell_gap (h : Path1 y ℓ) (hg : IsGap (infSet y) a b) (u : ℝ≥0) (hu : u ≤ b) : ℓ u = ℓ b ↔ a ≤ u := by
  obtain ⟨-, h2, -⟩ := (MoT.SGAP.isGap_iff h.clock (zero_mem y) a b).1 hg
  have hc : IsClosed {t | ℓ b ≤ ℓ t} := isClosed_le continuous_const h.clock.cont
  constructor
  · intro e
    rw [h2]
    exact csInf_le (OrderBot.bddBelow {t | ℓ b ≤ ℓ t}) e.ge
  · intro hau
    refine le_antisymm (h.clock.mono hu) (le_trans ?_ (h.clock.mono hau))
    have : a ∈ {t | ℓ b ≤ ℓ t} := by
      rw [h2]
      exact hc.csInf_mem ⟨b, le_refl (ℓ b)⟩ (OrderBot.bddBelow _)
    exact this

theorem oldMin_gap (h : Path1 y ℓ) (hg : IsGap (infSet y) a b) (ht : t ∈ Ioc a b) : oldMin y t = y a := by
  obtain ⟨-, -, -, h4⟩ := h.lad.gap a b hg
  have hb : ∀ u, BddBelow (y '' Ico 0 u) := fun u => (bdd h.cad u).mono (image_mono Ico_subset_Icc_self)
  refine le_antisymm (csInf_le (hb t) ⟨a, ⟨zero_le, ht.1⟩, rfl⟩) ?_
  rw [h4]
  exact csInf_le_csInf (hb b) ⟨_, a, ⟨zero_le, ht.1⟩, rfl⟩ (image_mono (Ico_subset_Ico_right ht.2))

theorem ok_gap (h : Path1 y ℓ) (hg : IsGap (infSet y) a b) (ht : t ∈ Ioc a b) (s : ℝ≥0) :
    Ok s (t, tr t fun n => ℓ (q n)) ↔ s < t - a := by
  have hv : ∀ n, q n < t → tr t (fun n => ℓ (q n)) n = ℓ (q n) := fun n hn => ite_eq_left hn
  constructor
  · rintro ⟨n, h1, h2⟩
    have hnt : q n < t := le_self_add.trans_lt h1
    obtain ⟨m, hm1, hm2⟩ := exists_q ht.1
    have h3 := h2 m hm2
    simp only [hv m hm2, hv n hnt] at h3
    have h4 := (ell_gap h hg (q m) (hm2.le.trans ht.2)).2 hm1.le
    have h5 : a ≤ q n := (ell_gap h hg (q n) (hnt.le.trans ht.2)).1
      (le_antisymm (h.clock.mono (hnt.le.trans ht.2)) (h4 ▸ h3))
    rw [lt_tsub_iff_left]
    exact (add_le_add_left h5 s).trans_lt h1
  · intro hs
    obtain ⟨n, hn1, hn2⟩ := exists_q (lt_tsub_comm.1 hs)
    have h1 : q n + s < t := lt_tsub_iff_right.1 hn2
    have hnt : q n < t := le_self_add.trans_lt h1
    refine ⟨n, h1, fun m hm => ?_⟩
    rw [show ((t, tr t fun n => ℓ (q n)) : ℝ≥0 × (ℕ → ℝ≥0)).2 = tr t fun n => ℓ (q n) from rfl, hv m hm, hv n hnt,
      (ell_gap h hg (q n) (hnt.le.trans ht.2)).2 hn1.le]
    exact h.clock.mono ((show q m < t from hm).le.trans ht.2)

/-- The data before `t`, for a time `t` in a gap or at its end. -/
def st (y : ℝ≥0 → ℝ) (ℓ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 × (ℕ → ℝ) × (ℕ → ℝ≥0) := (t, tr t (code y), tr t fun n => ℓ (q n))

/-- The height before `t`. -/
def ht (x : ℝ≥0 × (ℕ → ℝ) × (ℕ → ℝ≥0)) : ℝ := lc (x.1, x.2.1) - old (x.1, x.2.1)

theorem ht_eq (hy : IsCadlag y) (h0 : 0 < t) : ht (st y ℓ t) = Function.leftLim y t - oldMin y t := by
  rw [← lc_eq hy h0 le_rfl, ← old_eq hy h0]; rfl

theorem bk_gap (h : Path1 y ℓ) (hg : IsGap (infSet y) a b) (ht : t ∈ Ioc a b) :
    bk (st y ℓ t) = fun s => if s < t - a then Function.leftLim y (t - s) - y a else 0 := by
  funext s
  have h0 : 0 < t := pos_of_gt ht.1
  by_cases hs : s < t - a
  · have h1 := (ok_gap h hg ht s).2 hs
    have h2 : 0 < t - s := pos_of_gt (lt_tsub_comm.1 hs)
    rw [ite_eq_left hs, ← lc_eq h.cad h2 (tsub_le_self : t - s ≤ t), ← oldMin_gap h hg ht, ← old_eq h.cad h0]
    exact ite_eq_left h1
  · rw [ite_eq_right hs]
    exact ite_eq_right (mt (ok_gap h hg ht s).1 hs)

/-! ## Times off the zero set -/

/-- A time off the zero set lies in the gap which begins at the last zero. -/
theorem gap_at (h : Path1 y ℓ) (ht : t ∉ infSet y) (hu : ¬ BddAbove (infSet y)) :
    ∃ b, IsGap (infSet y) (lastInf y t) b ∧ t ∈ Ioo (lastInf y t) b := by
  have h1 : lastInf y t ∈ infSet y ∩ Iic t := (h.closed.inter isClosed_Iic).csSup_mem ⟨0, zero_mem y, (zero_le : 0 ≤ t)⟩ ⟨t, fun _ h => h.2⟩
  obtain ⟨w, hw, htw⟩ := not_bddAbove_iff.1 hu t
  have h2 : sInf (infSet y ∩ Ici t) ∈ infSet y ∩ Ici t := (h.closed.inter isClosed_Ici).csInf_mem ⟨w, hw, htw.le⟩ (OrderBot.bddBelow _)
  have h3 : lastInf y t < t := lt_of_le_of_ne h1.2 fun e => ht (e ▸ h1.1)
  have h4 : t < sInf (infSet y ∩ Ici t) := lt_of_le_of_ne h2.2 fun e => ht (e ▸ h2.1)
  refine ⟨_, ⟨h3.trans h4, h1.1, h2.1, fun u hu hu' => ?_⟩, h3, h4⟩
  rcases le_total u t with hut | hut
  · exact absurd (le_csSup ⟨t, fun _ h => h.2⟩ (show u ∈ infSet y ∩ Iic t from ⟨hu', hut⟩)) (not_le.2 hu.1)
  · exact absurd (csInf_le (OrderBot.bddBelow _) (show u ∈ infSet y ∩ Ici t from ⟨hu', hut⟩)) (not_le.2 hu.2)

theorem unbdd (h : Path1 y ℓ) (hF : infSet y = closure (range (invR ℓ))) : ¬ BddAbove (infSet y) := by
  rintro ⟨M, hM⟩
  have h1 : invR ℓ (ℓ M + 1) ≤ M := hM (hF ▸ subset_closure ⟨_, rfl⟩)
  have h2 := h.clock.mono h1
  rw [clock_inv h.clock] at h2
  exact absurd h2 (not_le.2 (lt_add_one _))

/-- At a time off the zero set where the path does not jump, the data before `t` give the excursion read back and the height. -/
theorem generic (h : Path1 y ℓ) (hu : ¬ BddAbove (infSet y)) (ht : t ∉ infSet y) (hj : jump y t = 0) :
    bk (st y ℓ t) = backAt y t ∧ S32L3.ht (st y ℓ t) = aboveInf y t ∧ 0 < aboveInf y t ∧ 0 < t := by
  obtain ⟨b, hg, ht'⟩ := gap_at h ht hu
  have ht2 : t ∈ Ioc (lastInf y t) b := ⟨ht'.1, ht'.2.le⟩
  have h0 : 0 < t := pos_of_gt ht'.1
  obtain ⟨h1, -, -, h4⟩ := h.lad.gap _ _ hg
  have e : infOn y 0 t = y (lastInf y t) := by
    refine le_antisymm (csInf_le (bdd h.cad t) ⟨_, ⟨zero_le, ht'.1.le⟩, rfl⟩) ?_
    rw [h4]
    exact csInf_le_csInf ((bdd h.cad b).mono (image_mono Ico_subset_Icc_self)) ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
      (image_mono fun u hu => ⟨hu.1, hu.2.trans_lt ht'.2⟩)
  have e2 : Function.leftLim y t = y t := (sub_eq_zero.1 hj).symm
  refine ⟨bk_gap h hg ht2, ?_, ?_, h0⟩
  · rw [ht_eq h.cad h0, oldMin_gap h hg ht2, e2, aboveInf, e]
  · rw [aboveInf, e]; exact sub_pos.2 (h1 t ht')

end MoT.S32L3
