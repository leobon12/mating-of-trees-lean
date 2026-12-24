import MoT.Pf.S21_H2b

/-!
# 21.H2, part c: the levels filled by one block

In the chart of the block `V`, with the side of colour `i`, the point at `r` of the real line is the point of the walk at
the level `q r`, the total bank length of the earlier blocks plus the bank length from `0` to `r`. The levels of `V` are the
open interval of length the total bank length; the intervals of different blocks are disjoint and in the order of the blocks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_H2

open MoT MoT.Sfc MoT.Sec21H MoT.Pf.S21_H1

/-- The total bank length of the blocks before `V`, on the side of colour `i`. -/
abbrev Pb (γ : ℝ) (h : PlaneField) (η : Contour) (a : ℝ) (e : Side) (F : Region → SphereMap) (i : Side)
    (V : Region) : ℝ := (bankBefore γ h η a e F (chartSide e i) V).toReal

/-- The level of the point at `r` of the bank of colour `i` of `V`. -/
abbrev qv (γ : ℝ) (h : PlaneField) (η : Contour) (a : ℝ) (e : Side) (F : Region → SphereMap) (i : Side)
    (V : Region) (r : ℝ) : ℝ := Pb γ h η a e F i V + (len γ h F (chartSide e i) V r).toReal

variable {γ : ℝ} {h : PlaneField} {η : Contour} {a : ℝ} {e : Side} {F : Region → SphereMap}

namespace Setting

variable (H : Setting γ h η a e F)
include H

/-! ### The order of the blocks -/

lemma earlier_of_pos {V V' : Region} (hV : Blk η a e V) (hV' : Blk η a e V') (hne : V ≠ V')
    (h1 : ∀ u v : ℝ, 0 < u → pt (η.η (a + e.sign * u)) ∈ V' → 0 < v → pt (η.η (a + e.sign * v)) ∈ V → u < v) :
    Earlier η a e V' V := by
  intro u hu v hv
  rcases hu.1.lt_or_eq with hu0 | hu0
  · rcases hv.1.lt_or_eq with hv0 | hv0
    · exact h1 u v hu0 hu.2 hv0 hv.2
    · obtain ⟨s, hs0, hs1, hsV⟩ := H.near_times hV hv hu0
      rw [← hv0, zero_add] at hs1
      exact absurd (h1 u s hu0 hu.2 hs0 hsV) (not_lt.2 hs1.le)
  · rcases hv.1.lt_or_eq with hv0 | hv0
    · exact hu0 ▸ hv0
    · have h3 := hu.2
      have h4 := hv.2
      rw [← hu0] at h3
      rw [← hv0] at h4
      exact (disjoint_left.1 (disj hV hV' hne) h4 h3).elim

lemma earlier_total {V V' : Region} (hV : Blk η a e V) (hV' : Blk η a e V') (hne : V ≠ V') :
    Earlier η a e V' V ∨ Earlier η a e V V' := by
  rcases H.pos_total hV hV' hne with h1 | h1
  · exact Or.inl (H.earlier_of_pos hV hV' hne h1)
  · exact Or.inr (H.earlier_of_pos hV' hV hne.symm h1)

omit H in
lemma earlier_ne {V' V : Region} (hV : Blk η a e V) (h1 : Earlier η a e V' V) : V' ≠ V := by
  rintro rfl
  obtain ⟨u, hu⟩ := times_nonempty hV
  exact lt_irrefl u (h1 u hu u hu)

lemma before_add (i : Side) {V' V : Region} (hV' : Blk η a e V') (hV : Blk η a e V) (h1 : Earlier η a e V' V) :
    bankBefore γ h η a e F (chartSide e i) V' + tot γ h F (chartSide e i) V' ≤
      bankBefore γ h η a e F (chartSide e i) V := by
  have _ := H.conts
  set f := fun U : Region => tot γ h F (chartSide e i) U with hf
  set A := fun W : Region => {U : Region | Blk η a e U ∧ U ≠ W ∧ Earlier η a e U W} with hA
  have h2 : A V' ∪ {V'} ⊆ A V := by
    rintro U (⟨hU, -, hUV'⟩ | rfl)
    · have h3 : Earlier η a e U V := fun u hu v hv => by
        obtain ⟨w, hw⟩ := times_nonempty hV'
        exact (hUV' u hu w hw).trans (h1 w hw v hv)
      exact ⟨hU, earlier_ne hV h3, h3⟩
    · exact ⟨hV', earlier_ne hV h1, h1⟩
  have h4 : Disjoint (A V') {V'} := disjoint_singleton_right.2 fun hm => hm.2.1 rfl
  have h5 : ∑' U : (A V' ∪ {V'} : Set Region), f U.1 = ∑' U : A V', f U.1 + f V' := by
    rw [Summable.tsum_union_disjoint (f := f) h4 ENNReal.summable ENNReal.summable, tsum_singleton V' f]
  calc bankBefore γ h η a e F (chartSide e i) V' + tot γ h F (chartSide e i) V'
      = ∑' U : (A V' ∪ {V'} : Set Region), f U.1 := h5.symm
    _ ≤ ∑' U : A V, f U.1 := ENNReal.tsum_mono_subtype f h2
    _ = _ := rfl

lemma block_le (i : Side) {V' V : Region} (hV' : Blk η a e V') (hV : Blk η a e V) (h1 : Earlier η a e V' V) :
    tot γ h F (chartSide e i) V' < ⊤ ∧
      Pb γ h η a e F i V' + (tot γ h F (chartSide e i) V').toReal ≤ Pb γ h η a e F i V := by
  have h2 := H.before_add i hV' hV h1
  have h3 := (H.bank i V hV).before
  have h4 : tot γ h F (chartSide e i) V' < ⊤ := (le_add_self.trans h2).trans_lt h3
  refine ⟨h4, ?_⟩
  unfold Pb
  rw [← ENNReal.toReal_add (H.bank i V' hV').before.ne h4.ne]
  exact ENNReal.toReal_mono h3.ne h2

lemma countable_blk : {V : Region | Blk η a e V}.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen
    (s := fun V => {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V}) (fun V hV V' hV' hne => ?_)
    (fun V hV => H.isOpen_pos hV) (fun V hV => H.pos_nonempty hV)
  exact disjoint_left.2 fun s hs hs' => disjoint_left.1 (disj hV hV' hne) hs.2 hs'.2

/-! ### One block: the levels -/

omit H in
lemma len_zero (σ : Side) (V : Region) : len γ h F σ V 0 = 0 := by
  unfold len
  rw [Ioc_self, measure_empty]

omit H in
lemma len_le_tot (σ : Side) (V : Region) (r : ℝ) : len γ h F σ V r ≤ tot γ h F σ V := measure_mono (subset_univ _)

omit H in
lemma tendsto_len (σ : Side) (V : Region) : Tendsto (len γ h F σ V) atTop (𝓝 (tot γ h F σ V)) := by
  have h1 : Monotone fun r : ℝ => Ioc (0 : ℝ) r := fun _ _ h => Ioc_subset_Ioc_right h
  have h2 : (⋃ r : ℝ, Ioc (0 : ℝ) r) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨x, h, le_rfl⟩⟩
  have h3 := tendsto_measure_iUnion_atTop (μ := bankLen γ (chg γ hWin (localCoord (F V)) h) σ) h1
  rw [h2] at h3
  have h4 : bankLen γ (chg γ hWin (localCoord (F V)) h) σ (Ioi 0) = tot γ h F σ V := by
    unfold tot bankTotal bankLen
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Measure.restrict_apply_univ]
  rwa [h4] at h3

variable (i : Side) {V : Region} (hV : Blk η a e V)
include hV

lemma len_fin (r : ℝ) : len γ h F (chartSide e i) V r < ⊤ := (H.bank i V hV).fin r

lemma len_strict : StrictMonoOn (len γ h F (chartSide e i) V) (Ici 0) := (H.bank i V hV).mono

lemma qv_strict : StrictMonoOn (qv γ h η a e F i V) (Ici 0) := fun r hr s hs hrs => by
  have h1 := ENNReal.toReal_strict_mono (H.len_fin i hV s).ne (H.len_strict i hV hr hs hrs)
  unfold qv
  linarith

lemma qv_cont : ContinuousOn (qv γ h η a e F i V) (Ici 0) :=
  continuousOn_const.add
    (ENNReal.continuousOn_toReal.comp (H.bank i V hV).cont fun r _ => (H.len_fin i hV r).ne)

omit H hV in
lemma qv_zero : qv γ h η a e F i V 0 = Pb γ h η a e F i V := by
  unfold qv
  rw [len_zero, ENNReal.toReal_zero, add_zero]

omit H hV in
lemma qv_nonneg (r : ℝ) : 0 ≤ qv γ h η a e F i V r := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma walk_eq {r : ℝ} (hr : 0 ≤ r) :
    F V (realPt ((chartSide e i).sign * r)) = pt (wk γ h η a i (qv γ h η a e F i V r)) := by
  have h1 := (H.bank i V hV).walk r hr
  rw [ENNReal.toReal_add (H.bank i V hV).before.ne (H.len_fin i hV r).ne] at h1
  exact h1

lemma tot_pos : 0 < tot γ h F (chartSide e i) V := by
  have h1 := H.len_strict i hV (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici) (show (1 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.2 zero_le_one)
    one_pos
  rw [len_zero] at h1
  exact h1.trans_le (len_le_tot _ _ _)

lemma len_lt_tot {r : ℝ} (hr : 0 ≤ r) : len γ h F (chartSide e i) V r < tot γ h F (chartSide e i) V :=
  (H.len_strict i hV hr (show r + 1 ∈ Ici (0 : ℝ) from add_nonneg hr zero_le_one) (lt_add_one r)).trans_le
    (len_le_tot _ _ _)

lemma qv_lt_top {r : ℝ} (hr : 0 ≤ r) (ht : tot γ h F (chartSide e i) V < ⊤) :
    qv γ h η a e F i V r < Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal := by
  have h1 := ENNReal.toReal_strict_mono ht.ne (H.len_lt_tot i hV hr)
  unfold qv
  linarith

/-- The levels of `V`. -/
lemma mem_levels {l : ℝ} (h1 : Pb γ h η a e F i V < l)
    (h2 : ENNReal.ofReal (l - Pb γ h η a e F i V) < tot γ h F (chartSide e i) V) :
    ∃ r > 0, qv γ h η a e F i V r = l := by
  obtain ⟨R, hR, hR0⟩ := (((tendsto_len (γ := γ) (h := h) (F := F) (chartSide e i) V).eventually_const_lt h2).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have h3 : l < qv γ h η a e F i V R := by
    have := (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.2 h1.le) (H.len_fin i hV R).ne).1 hR
    unfold qv
    linarith
  obtain ⟨r, hr, hrl⟩ := intermediate_value_Icc hR0 ((H.qv_cont i hV).mono Icc_subset_Ici_self)
    (show l ∈ Icc (qv γ h η a e F i V 0) (qv γ h η a e F i V R) from ⟨by rw [qv_zero]; exact h1.le, h3.le⟩)
  refine ⟨r, hr.1.lt_of_ne fun e0 => ?_, hrl⟩
  rw [← e0, qv_zero] at hrl
  exact h1.ne hrl

lemma levels_mem {r : ℝ} (hr : 0 < r) :
    Pb γ h η a e F i V < qv γ h η a e F i V r ∧
      ENNReal.ofReal (qv γ h η a e F i V r - Pb γ h η a e F i V) < tot γ h F (chartSide e i) V := by
  constructor
  · rw [← qv_zero (γ := γ) (h := h) (η := η) (a := a) (e := e) (F := F) i (V := V)]
    exact H.qv_strict i hV self_mem_Ici hr.le hr
  · unfold qv
    rw [add_sub_cancel_left, ENNReal.ofReal_toReal (H.len_fin i hV r).ne]
    exact H.len_lt_tot i hV hr.le

/-- The point at the end of the closed half-plane. -/
lemma pole_cases :
    (tot γ h F (chartSide e i) V = ⊤ ∧ F V pole = pole) ∨
      (tot γ h F (chartSide e i) V < ⊤ ∧
        F V pole = pt (wk γ h η a i (Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal))) := by
  have h1 : Tendsto (fun r => F V (realPt ((chartSide e i).sign * r))) atTop (𝓝 (F V pole)) :=
    ((H.chart V hV).2 pole pole_mem_closure_half).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_realPt_pole _, Eventually.of_forall fun _ => realPt_mem_closure_half _⟩)
  have h2 : Tendsto (fun r => pt (wk γ h η a i (qv γ h η a e F i V r))) atTop (𝓝 (F V pole)) :=
    h1.congr' ((eventually_ge_atTop 0).mono fun r hr => H.walk_eq i hV hr)
  have h3 := tendsto_len (γ := γ) (h := h) (F := F) (chartSide e i) V
  rcases eq_or_ne (tot γ h F (chartSide e i) V) ⊤ with ht | ht
  · refine Or.inl ⟨ht, ?_⟩
    have h4 : Tendsto (qv γ h η a e F i V) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      rw [ht] at h3
      filter_upwards [h3.eventually_const_lt (ENNReal.ofReal_lt_top (r := M))] with r hr
      have h5 : M ≤ (len γ h F (chartSide e i) V r).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal (H.len_fin i hV r).ne).1 hr.le
      exact h5.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
    exact tendsto_nhds_unique h2 (tendsto_pt_pole ((H.walktop i).comp h4))
  · refine Or.inr ⟨ht.lt_top, ?_⟩
    have h4 : Tendsto (qv γ h η a e F i V) atTop
        (𝓝[Ici 0] (Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.add ((ENNReal.tendsto_toReal ht).comp h3),
        Eventually.of_forall fun r => qv_nonneg i r⟩
    have h5 := (H.walkc i _ (show Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal ∈ Ici (0 : ℝ) from
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).tendsto.comp h4
    exact tendsto_nhds_unique h2 ((OnePoint.continuous_coe.tendsto _).comp h5)

/-- A finite point of the frontier of a block is a point of one of the walks, at a level of the closure of the block. -/
lemma frontier_level {y : ℂ} (h1 : pt y ∈ closure V) (h2 : pt y ∉ V) :
    ∃ (j : Side) (l : ℝ), 0 ≤ l ∧ wk γ h η a j l = y ∧ Pb γ h η a e F j V ≤ l ∧
      ENNReal.ofReal (l - Pb γ h η a e F j V) ≤ tot γ h F (chartSide e j) V := by
  rw [← image_closure_half (H.chart V hV)] at h1
  obtain ⟨w, hw, hwy⟩ := h1
  rcases closure_half_cases hw with hw' | rfl | ⟨x, rfl⟩
  · exact (h2 (hwy ▸ (H.chart V hV).1.2.2.1.mapsTo hw')).elim
  · rcases H.pole_cases .right hV with ⟨-, h3⟩ | ⟨ht, h3⟩
    · exact absurd (hwy.symm.trans h3) (OnePoint.coe_ne_infty y)
    · refine ⟨.right, _, add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        OnePoint.coe_injective (h3.symm.trans hwy), le_add_of_nonneg_right ENNReal.toReal_nonneg, ?_⟩
      unfold Pb
      rw [add_sub_cancel_left, ENNReal.ofReal_toReal ht.ne]
  · obtain ⟨σ, r, hr, rfl⟩ := exists_side_abs x
    obtain ⟨j, rfl⟩ := exists_chartSide e σ
    refine ⟨j, qv γ h η a e F j V r, qv_nonneg j r,
      OnePoint.coe_injective ((H.walk_eq j hV hr).symm.trans hwy), le_add_of_nonneg_right ENNReal.toReal_nonneg, ?_⟩
    unfold qv
    rw [add_sub_cancel_left, ENNReal.ofReal_toReal (H.len_fin j hV r).ne]
    exact len_le_tot _ _ _

/-- The closed levels of another block do not meet the levels of `V`. -/
lemma levels_disj {U : Region} (hU : Blk η a e U) (hne : U ≠ V) {l : ℝ} (h1 : Pb γ h η a e F i U ≤ l)
    (h2 : ENNReal.ofReal (l - Pb γ h η a e F i U) ≤ tot γ h F (chartSide e i) U)
    (h3 : Pb γ h η a e F i V < l)
    (h4 : ENNReal.ofReal (l - Pb γ h η a e F i V) < tot γ h F (chartSide e i) V) : False := by
  rcases H.earlier_total hV hU hne.symm with h5 | h5
  · obtain ⟨ht, h6⟩ := H.block_le i hU hV h5
    have h7 := ENNReal.toReal_mono ht.ne h2
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 h1)] at h7
    linarith
  · obtain ⟨ht, h6⟩ := H.block_le i hV hU h5
    have h7 := ENNReal.toReal_strict_mono ht.ne h4
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 h3.le)] at h7
    linarith

end Setting

end MoT.Pf.S21_H2
