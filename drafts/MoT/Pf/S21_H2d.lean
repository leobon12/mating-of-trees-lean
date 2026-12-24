import MoT.Pf.S21_H2c
import MoT.Pf.S21_H2r

/-!
# 21.H2, part d: where a record is

A level passed once (part a) has all its records on the bank: they are in the closure of the times of the block of the level,
and the walk identifies the point. Every other level follows by limits from the two sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_H2

open MoT MoT.Sfc MoT.Sec21H MoT.Pf.S21_H1

/-- The level `l` is passed once. -/
def Good (γ : ℝ) (h : PlaneField) (η : Contour) (a : ℝ) (i : Side) (l : ℝ) : Prop :=
  ∀ (j : Side) (l' : ℝ), 0 ≤ l' → wk γ h η a j l' = wk γ h η a i l → j = i ∧ l' = l

/-- The coordinate of colour `i` read outwards from the cut. -/
def yo (γ : ℝ) (h : PlaneField) (η : Contour) (a : ℝ) (e i : Side) : ℝ → ℝ :=
  fun s => zc γ h η i (a + e.sign * s) - zc γ h η i a

variable {γ : ℝ} {h : PlaneField} {η : Contour} {a : ℝ} {e : Side} {F : Region → SphereMap}

lemma cross {U : Set Sph} (hU : IsOpen U) {x p : ℂ} (hx : pt x ∈ U) (hp : pt p ∉ U) :
    ∃ y ∈ segment ℝ x p, pt y ∈ closure U ∧ pt y ∉ U := by
  by_contra H
  push Not at H
  have hC : IsPreconnected (pt '' segment ℝ x p) :=
    (convex_segment x p).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have h1 : pt '' segment ℝ x p ⊆ U := by
    refine hC.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) ?_ ⟨pt x, ⟨x, left_mem_segment ℝ x p, rfl⟩, hx⟩
    rintro _ ⟨y, hy, rfl⟩
    by_cases h2 : pt y ∈ closure U
    · exact Or.inl (H y hy h2)
    · exact Or.inr h2
  exact hp (h1 ⟨p, right_mem_segment ℝ x p, rfl⟩)

namespace Setting

variable (H : Setting γ h η a e F)
include H

lemma yo_cont (i : Side) : Continuous (yo γ h η a e i) :=
  ((H.zcont i).comp (by fun_prop)).sub continuous_const

omit H in
lemma yo_zero (i : Side) : yo γ h η a e i 0 = 0 := by
  unfold yo
  rw [mul_zero, add_zero, sub_self]

lemma yo_unb (i : Side) (M T : ℝ) : ∃ s, T < s ∧ yo γ h η a e i s < M := by
  unfold yo
  cases e
  · obtain ⟨t, ht, h1⟩ := (H.unb i (M + zc γ h η i a) (a - T)).2
    refine ⟨a - t, by linarith, ?_⟩
    have : a + Side.left.sign * (a - t) = t := by simp only [Side.sign]; ring
    rw [this]
    linarith
  · obtain ⟨t, ht, h1⟩ := (H.unb i (M + zc γ h η i a) (a + T)).1
    refine ⟨t - a, by linarith, ?_⟩
    have : a + Side.right.sign * (t - a) = t := by simp only [Side.sign]; ring
    rw [this]
    linarith

/-- At a record of level `l` the curve is at the point of the walk at length `l`. -/
lemma rec_eta (i : Side) {l τ : ℝ} (hl : 0 ≤ l) (hr : Rec (yo γ h η a e i) l τ) :
    η.η (a + e.sign * τ) = wk γ h η a i l := by
  obtain ⟨h1, h2, h3⟩ := lastTime_spec (H.zcont i) (fun M T => (H.unb i M T).2) a hl
  have h4 : zc γ h η i (a + e.sign * τ) = zc γ h η i a - l := by
    have := hr.2.2
    unfold yo at this
    linarith
  refine (H.glue i _ _ ?_).symm
  refine ⟨h2.trans h4.symm, fun u hu => ?_⟩
  change zc γ h η i (lastTime (zc γ h η i) a l) ≤ zc γ h η i u
  rw [h2]
  rcases uIcc_subset_uIcc_union_uIcc (a := lastTime (zc γ h η i) a l) (b := a) (c := a + e.sign * τ) hu with hu | hu
  · rw [uIcc_of_le h1] at hu
    rcases hu.1.lt_or_eq with h5 | h5
    · exact (h3 u ⟨h5, hu.2⟩).le
    · rw [← h5, h2]
  · have h5 : e.sign * (u - a) ∈ Icc 0 τ := by
      have h6 := hr.1
      cases e
      · simp only [Side.sign] at hu ⊢
        rw [uIcc_of_ge (by linarith)] at hu
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      · simp only [Side.sign] at hu ⊢
        rw [uIcc_of_le (by linarith)] at hu
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h7 := hr.2.1 _ h5
    unfold yo at h7
    rw [sign_mul_sign, add_sub_cancel] at h7
    linarith

/-! ### Landing -/

lemma land_sub {V : Region} (hV : Blk η a e V) {w : Sph} {u : ℝ} (hwu : (w, u) ∈ landing η a e (F V)) :
    w ∈ closure half ∧ 0 ≤ u ∧ F V w = pt (η.η (a + e.sign * u)) ∧ u ∈ closure (timesIn η a e V) := by
  set G : Set (Sph × ℝ) := {q | 0 ≤ q.2 ∧ q.1 ∈ half ∧ F V q.1 = pt (η.η (a + e.sign * q.2))} with hG
  have h1 : (w, u) ∈ closure G := hwu
  have h2 : G ⊆ closure half ×ˢ Ici (0 : ℝ) := fun q hq => ⟨subset_closure hq.2.1, hq.1⟩
  have h3 : (w, u) ∈ closure half ×ˢ Ici (0 : ℝ) := closure_minimal h2 (isClosed_closure.prod isClosed_Ici) h1
  refine ⟨h3.1, h3.2, ?_, ?_⟩
  · have : (𝓝[G] (w, u)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
    have h4 : Tendsto (fun q : Sph × ℝ => F V q.1) (𝓝[G] (w, u)) (𝓝 (F V w)) :=
      ((H.chart V hV).2 w h3.1).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(continuous_fst.tendsto (w, u)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun q hq => (h2 hq).1⟩)
    have h5 : Tendsto (fun q : Sph × ℝ => pt (η.η (a + e.sign * q.2))) (𝓝[G] (w, u))
        (𝓝 (pt (η.η (a + e.sign * u)))) :=
      ((H.cont_time.comp continuous_snd).tendsto (w, u)).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h4 (h5.congr' (eventually_nhdsWithin_of_forall fun q hq => hq.2.2.symm))
  · exact map_mem_closure continuous_snd h1 fun q hq => ⟨hq.1, hq.2.2 ▸ (H.chart V hV).1.2.2.1.mapsTo hq.2.1⟩

lemma land_exists {V : Region} (hV : Blk η a e V) {u : ℝ} (hu : u ∈ closure (timesIn η a e V)) :
    ∃ w, (w, u) ∈ landing η a e (F V) := by
  have h1 : IsClosed (Prod.snd '' landing η a e (F V)) := isClosedMap_snd_of_compactSpace _ isClosed_closure
  have h2 : timesIn η a e V ⊆ Prod.snd '' landing η a e (F V) := fun s hs => by
    obtain ⟨w, hw, h3⟩ := (H.chart V hV).1.2.2.1.surjOn hs.2
    exact ⟨(w, s), subset_closure ⟨hs.1, hw, h3⟩, rfl⟩
  obtain ⟨q, hq, rfl⟩ := closure_minimal h2 h1 hu
  exact ⟨q.1, hq⟩

/-- A record of a level passed once lands on the bank at the point of that level. -/
lemma on_level (i : Side) {V : Region} (hV : Blk η a e V) {r : ℝ} (hr : 0 < r)
    (hg : Good γ h η a i (qv γ h η a e F i V r)) {τ : ℝ} (hτ : Rec (yo γ h η a e i) (qv γ h η a e F i V r) τ) :
    (realPt ((chartSide e i).sign * r), τ) ∈ landing η a e (F V) := by
  set l := qv γ h η a e F i V r with hl
  set p := wk γ h η a i l with hp
  have hl0 : 0 ≤ l := qv_nonneg i r
  have hτp : η.η (a + e.sign * τ) = p := H.rec_eta i hl0 hτ
  have hw : F V (realPt ((chartSide e i).sign * r)) = pt p := H.walk_eq i hV hr.le
  have hpV : pt p ∈ closure V := by
    rw [← image_closure_half (H.chart V hV), ← hw]
    exact mem_image_of_mem _ (realPt_mem_closure_half _)
  have hpn : pt p ∉ V := by
    rw [← hw]
    refine IGBlueprint.Lib.N14_2Fin.boundary_notMem (pole_not_mem hV) (H.chart V hV) ?_
    rw [hw]
    exact OnePoint.coe_ne_infty p
  have hJ := H.levels_mem i hV hr
  rw [← hl] at hJ
  have hτS : τ ∈ closure (timesIn η a e V) := by
    by_contra hcon
    obtain ⟨ε, hε, hfar⟩ : ∃ ε > 0, ∀ s ∈ timesIn η a e V, ε ≤ dist τ s := by
      rw [Metric.mem_closure_iff] at hcon
      push Not at hcon
      exact hcon
    have hpick : ∀ n : ℕ, ∃ s U, τ < s ∧ s < τ + 1 / (n + 1) ∧ Blk η a e U ∧ U ≠ V ∧
        pt (η.η (a + e.sign * s)) ∈ U := by
      intro n
      have h1 : τ < τ + min ε (1 / (n + 1)) := lt_add_of_pos_right _ (lt_min hε (by positivity))
      obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Ioo τ (τ + min ε (1 / (n + 1))),
          ¬(0 < s ∧ ∀ U, Blk η a e U → pt (η.η (a + e.sign * s)) ∉ U) := by
        by_contra h2
        push Not at h2
        have h3 := measure_mono_null (μ := volume) (s := Ioo τ (τ + min ε (1 / (n + 1))))
          (fun s hs => h2 s hs) H.dense
        rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
        linarith
      have hs0 : 0 < s := hτ.1.trans_lt hs.1
      push Not at hs'
      obtain ⟨U, hU, hsU⟩ := hs' hs0
      refine ⟨s, U, hs.1, hs.2.trans_le (add_le_add_right (min_le_right _ _) τ), hU, fun hUV => ?_, hsU⟩
      have h4 := hfar s ⟨hs0.le, hUV ▸ hsU⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hs.1)] at h4
      linarith [hs.2, min_le_left ε (1 / (n + 1))]
    choose s U hsτ hsn hU hUV hsU using hpick
    have hstep : ∀ n, ∃ y ∈ segment ℝ (η.η (a + e.sign * s n)) p, ∃ (j : Side) (m : ℝ), 0 ≤ m ∧
        wk γ h η a j m = y ∧ Pb γ h η a e F j (U n) ≤ m ∧
        ENNReal.ofReal (m - Pb γ h η a e F j (U n)) ≤ tot γ h F (chartSide e j) (U n) := by
      intro n
      have h1 : pt p ∉ U n := fun h1 =>
        disjoint_left.1 ((disj (hU n) hV (hUV n)).closure_right (isOpen_blk (hU n))) h1 hpV
      obtain ⟨y, hy, hy1, hy2⟩ := cross (isOpen_blk (hU n)) (hsU n) h1
      exact ⟨y, hy, H.frontier_level (hU n) hy1 hy2⟩
    choose y hy j m hm0 hwm hP hT using hstep
    have hsT : Tendsto s atTop (𝓝 τ) := by
      have h1 : Tendsto (fun n : ℕ => τ + 1 / ((n : ℝ) + 1)) atTop (𝓝 τ) := by
        simpa using (tendsto_const_nhds (x := τ)).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => (hsτ n).le)
        fun n => (hsn n).le
    have hyT : Tendsto y atTop (𝓝 p) := by
      have h1 : Tendsto (fun n => η.η (a + e.sign * s n)) atTop (𝓝 p) := by
        rw [← hτp]
        exact ((H.conts.comp (show Continuous fun u : ℝ => a + e.sign * u by fun_prop)).tendsto τ).comp hsT
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.1 h1))
      have h2 := hy n
      rw [segment_symm] at h2
      exact norm_sub_le_of_mem_segment h2
    obtain ⟨k, hk⟩ : ∃ k : Side, ∃ᶠ n in atTop, j n = k := by
      by_contra h1
      push Not at h1
      obtain ⟨n, h2, h3⟩ := ((h1 .left).and (h1 .right)).exists
      cases h4 : j n
      · exact h2 h4
      · exact h3 h4
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ n in atTop, j n = k → m n ≤ M := by
      obtain ⟨M, hM⟩ := eventually_atTop.1 ((H.walktop k).eventually_gt_atTop (‖p‖ + 1))
      refine ⟨M, (hyT.norm.eventually_lt_const (lt_add_one ‖p‖)).mono fun n hn hjn => le_of_lt ?_⟩
      refine lt_of_not_ge fun h2 => ?_
      have h3 := hM (m n) h2
      rw [← hjn, hwm n] at h3
      linarith
    have : (atTop ⊓ 𝓟 {n | j n = k ∧ m n ∈ Icc 0 M}).NeBot := by
      refine frequently_mem_iff_neBot.1 ((hk.and_eventually hM).mono fun n hn => ?_)
      exact ⟨hn.1, hm0 n, hn.2 hn.1⟩
    set 𝒰 := Ultrafilter.of (atTop ⊓ 𝓟 {n | j n = k ∧ m n ∈ Icc 0 M}) with h𝒰
    have h𝒰1 : (𝒰 : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
    have h𝒰2 : ∀ᶠ n in (𝒰 : Filter ℕ), j n = k ∧ m n ∈ Icc 0 M :=
      (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self _)
    obtain ⟨l', hl', hlim⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map m)
      (le_principal_iff.2 (h𝒰2.mono fun n hn => hn.2))
    have hmT : Tendsto m 𝒰 (𝓝 l') := hlim
    have h5 : Tendsto (fun n => wk γ h η a k (m n)) 𝒰 (𝓝 (wk γ h η a k l')) :=
      (H.walkc k l' hl'.1).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hmT, Eventually.of_forall fun n => hm0 n⟩)
    have h6 : wk γ h η a k l' = p := by
      refine tendsto_nhds_unique h5 ((hyT.mono_left h𝒰1).congr' ?_)
      refine h𝒰2.mono fun n hn => ?_
      change y n = wk γ h η a k (m n)
      rw [← hn.1]
      exact (hwm n).symm
    obtain ⟨hki, hll⟩ := hg k l' hl'.1 h6
    rw [hll] at hmT
    have h7 := hmT.eventually (eventually_gt_nhds hJ.1)
    have h8 : ∀ᶠ n in (𝒰 : Filter ℕ),
        ENNReal.ofReal (m n - Pb γ h η a e F i V) < tot γ h F (chartSide e i) V :=
      ((ENNReal.continuous_ofReal.tendsto _).comp (hmT.sub_const _)).eventually_lt_const hJ.2
    obtain ⟨n, hn1, hn2, hn3⟩ := (h7.and (h8.and h𝒰2)).exists
    have hjn : j n = i := hn3.1.trans hki
    have h9 := hP n
    have h10 := hT n
    rw [hjn] at h9 h10
    exact H.levels_disj i hV (hU n) (hUV n) h9 h10 hn1 hn2
  obtain ⟨w, hwτ⟩ := H.land_exists hV hτS
  obtain ⟨hwc, -, hFw, -⟩ := H.land_sub hV hwτ
  rw [hτp] at hFw
  suffices w = realPt ((chartSide e i).sign * r) from this ▸ hwτ
  rcases closure_half_cases hwc with hw' | rfl | ⟨x, rfl⟩
  · exact (hpn (hFw ▸ (H.chart V hV).1.2.2.1.mapsTo hw')).elim
  · rcases H.pole_cases i hV with ⟨-, h1⟩ | ⟨ht, h1⟩
    · exact absurd (hFw.symm.trans h1) (OnePoint.coe_ne_infty p)
    · have h2 := hg i _ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (OnePoint.coe_injective (h1.symm.trans hFw))
      exact absurd h2.2 (H.qv_lt_top i hV hr.le ht).ne'
  · obtain ⟨σ, r', hr', rfl⟩ := exists_side_abs x
    obtain ⟨j, rfl⟩ := exists_chartSide e σ
    have h1 := hg j _ (qv_nonneg j r') (OnePoint.coe_injective ((H.walk_eq j hV hr').symm.trans hFw))
    obtain ⟨rfl, h2⟩ := h1
    rw [(H.qv_strict j hV).injOn hr' hr.le h2]

/-! ### All levels, by limits -/

lemma exists_good (i : Side) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    ∃ l ∈ Ioo c d, Good γ h η a i l ∧ ∃ U, Blk η a e U ∧ ∃ r > 0, qv γ h η a e F i U r = l := by
  have h1 : ∀ᵐ l : ℝ, 0 < l → Good γ h η a i l ∧ ∃ U, Blk η a e U ∧ ∃ r > 0, qv γ h η a e F i U r = l := by
    filter_upwards [H.pass i, H.fill i] with l h2 h3 hl
    refine ⟨h2 hl, ?_⟩
    obtain ⟨U, hU, r, hr, h4⟩ := h3 hl
    refine ⟨U, hU, r, hr, ?_⟩
    have h5 := congrArg ENNReal.toReal h4
    rw [ENNReal.toReal_ofReal hl.le, ENNReal.toReal_add (H.bank i U hU).before.ne (H.len_fin i hU r).ne] at h5
    exact h5.symm
  by_contra h2
  have h3 : volume (Ioo c d) = 0 := by
    refine measure_mono_null (fun l hl => ?_) (ae_iff.1 h1)
    intro h4
    obtain ⟨h5, h6⟩ := h4 (hc.trans_lt hl.1)
    exact h2 ⟨l, hl, h5, h6⟩
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  linarith

lemma dense_good (i : Side) {V : Region} (hV : Blk η a e V) {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ < r₂) :
    ∃ r ∈ Ioo r₁ r₂, Good γ h η a i (qv γ h η a e F i V r) := by
  have h2 := H.qv_strict i hV h1 (h1.trans h12.le) h12
  obtain ⟨l, hl, hg, -⟩ := H.exists_good i (qv_nonneg i r₁) h2
  obtain ⟨r, hr, hrl⟩ := intermediate_value_Icc h12.le
    ((H.qv_cont i hV).mono fun s hs => h1.trans hs.1) (Ioo_subset_Icc_self hl)
  refine ⟨r, ⟨hr.1.lt_of_ne fun e0 => ?_, hr.2.lt_of_ne fun e0 => ?_⟩, hrl ▸ hg⟩
  · rw [← e0] at hrl
    exact hl.1.ne hrl
  · rw [e0] at hrl
    exact hl.2.ne' hrl

lemma land_first (i : Side) {V : Region} (hV : Blk η a e V) {r : ℝ} (hr : 0 < r) :
    (realPt ((chartSide e i).sign * r), first (yo γ h η a e i) (qv γ h η a e F i V r)) ∈ landing η a e (F V) := by
  set G := {s : ℝ | 0 < s ∧ Good γ h η a i (qv γ h η a e F i V s)} with hG
  have h1 : (𝓝[G ∩ Iio r] r).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨s, hs, hg⟩ := H.dense_good i hV (le_max_right (r - ε) 0) (max_lt (by linarith) hr)
    have h2 : 0 < s := (le_max_right _ _).trans_lt hs.1
    have h3 : r - ε < s := (le_max_left _ _).trans_lt hs.1
    refine ⟨s, ⟨⟨h2, hg⟩, hs.2⟩, ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.2)]
    linarith
  have hql : 0 < qv γ h η a e F i V r :=
    (show (0 : ℝ) ≤ Pb γ h η a e F i V from ENNReal.toReal_nonneg).trans_lt (H.levels_mem i hV hr).1
  have h2 : Tendsto (qv γ h η a e F i V) (𝓝[G ∩ Iio r] r) (𝓝[<] (qv γ h η a e F i V r)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(H.qv_cont i hV r hr.le).tendsto.mono_left
      (nhdsWithin_mono _ fun s hs => hs.1.1.le), eventually_nhdsWithin_of_forall fun s hs => ?_⟩
    exact H.qv_strict i hV hs.1.1.le hr.le hs.2
  have h3 := (tendsto_first_left (H.yo_cont i) (yo_zero i) (H.yo_unb i) hql).comp h2
  have h4 : Tendsto (fun s => realPt ((chartSide e i).sign * s)) (𝓝[G ∩ Iio r] r)
      (𝓝 (realPt ((chartSide e i).sign * r))) :=
    ((continuous_realPt.comp (continuous_const_mul _)).tendsto r).mono_left nhdsWithin_le_nhds
  refine isClosed_closure.mem_of_tendsto (h4.prodMk_nhds h3)
    (eventually_nhdsWithin_of_forall fun s hs => ?_)
  exact H.on_level i hV hs.1.1 hs.1.2
    (rec_first (H.yo_cont i) (yo_zero i) (H.yo_unb i) (qv_nonneg i s))

lemma land_last (i : Side) {V : Region} (hV : Blk η a e V) {r : ℝ} (hr : 0 ≤ r) :
    (realPt ((chartSide e i).sign * r), lastR (yo γ h η a e i) (qv γ h η a e F i V r)) ∈ landing η a e (F V) := by
  set G := {s : ℝ | 0 < s ∧ Good γ h η a i (qv γ h η a e F i V s)} with hG
  have h1 : (𝓝[G ∩ Ioi r] r).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨s, hs, hg⟩ := H.dense_good i hV hr (lt_add_of_pos_right r hε)
    refine ⟨s, ⟨⟨hr.trans_lt hs.1, hg⟩, hs.1⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hs.1)]
    linarith [hs.2]
  have h2 : Tendsto (qv γ h η a e F i V) (𝓝[G ∩ Ioi r] r) (𝓝[>] (qv γ h η a e F i V r)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(H.qv_cont i hV r hr).tendsto.mono_left
      (nhdsWithin_mono _ fun s hs => hs.1.1.le), eventually_nhdsWithin_of_forall fun s hs => ?_⟩
    exact H.qv_strict i hV hr hs.1.1.le hs.2
  have h3 := (tendsto_first_right (H.yo_cont i) (H.yo_unb i) _).comp h2
  have h4 : Tendsto (fun s => realPt ((chartSide e i).sign * s)) (𝓝[G ∩ Ioi r] r)
      (𝓝 (realPt ((chartSide e i).sign * r))) :=
    ((continuous_realPt.comp (continuous_const_mul _)).tendsto r).mono_left nhdsWithin_le_nhds
  refine isClosed_closure.mem_of_tendsto (h4.prodMk_nhds h3)
    (eventually_nhdsWithin_of_forall fun s hs => ?_)
  exact H.on_level i hV hs.1.1 hs.1.2
    (rec_first (H.yo_cont i) (yo_zero i) (H.yo_unb i) (qv_nonneg i s))

lemma land_pole (i : Side) {V : Region} (hV : Blk η a e V) (ht : tot γ h F (chartSide e i) V < ⊤) :
    (pole, first (yo γ h η a e i) (Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal)) ∈
      landing η a e (F V) := by
  set G := {s : ℝ | 0 < s ∧ Good γ h η a i (qv γ h η a e F i V s)} with hG
  set L := Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal with hL
  have h1 : (atTop ⊓ 𝓟 G).NeBot := by
    refine frequently_mem_iff_neBot.1 (frequently_atTop.2 fun N => ?_)
    obtain ⟨s, hs, hg⟩ := H.dense_good i hV (le_max_right N 0) (lt_add_one (max N 0))
    exact ⟨s, (le_max_left _ _).trans hs.1.le, (le_max_right _ _).trans_lt hs.1, hg⟩
  have hL0 : 0 < L := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg
    (ENNReal.toReal_pos (H.tot_pos i hV).ne' ht.ne)
  have h2 : Tendsto (qv γ h η a e F i V) (atTop ⊓ 𝓟 G) (𝓝[<] L) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (tendsto_const_nhds.add ((ENNReal.tendsto_toReal ht.ne).comp
        (tendsto_len (chartSide e i) V))).mono_left inf_le_left
    · exact Eventually.filter_mono inf_le_right
        (eventually_principal.2 fun s hs => H.qv_lt_top i hV hs.1.le ht)
  have h3 := (tendsto_first_left (H.yo_cont i) (yo_zero i) (H.yo_unb i) hL0).comp h2
  have h4 : Tendsto (fun s => realPt ((chartSide e i).sign * s)) (atTop ⊓ 𝓟 G) (𝓝 pole) :=
    (tendsto_realPt_pole _).mono_left inf_le_left
  refine isClosed_closure.mem_of_tendsto (h4.prodMk_nhds h3)
    (Eventually.filter_mono inf_le_right (eventually_principal.2 fun s hs => ?_))
  exact H.on_level i hV hs.1 hs.2 (rec_first (H.yo_cont i) (yo_zero i) (H.yo_unb i) (qv_nonneg i s))

/-! ### A record inside the traversal of a block -/

lemma record_inside (i : Side) {V : Region} (hV : Blk η a e V) {l τ : ℝ} (hl : 0 ≤ l)
    (hτ : Rec (yo γ h η a e i) l τ) {u₁ u₂ : ℝ} (h1 : u₁ ∈ timesIn η a e V) (h1τ : u₁ < τ)
    (h2 : u₂ ∈ timesIn η a e V) (h2τ : τ < u₂) :
    ∃ r : ℝ, 0 ≤ r ∧ qv γ h η a e F i V r = l ∧
      (realPt ((chartSide e i).sign * r), τ) ∈ landing η a e (F V) := by
  have before : ∀ U, Blk η a e U → Earlier η a e U V → ∀ s ∈ closure (timesIn η a e U), s ≤ u₁ :=
    fun U _ hUV s hs => closure_minimal (fun t ht => (hUV t ht u₁ h1).le) isClosed_Iic hs
  have after : ∀ U, Blk η a e U → Earlier η a e V U → ∀ s ∈ closure (timesIn η a e U), u₂ ≤ s :=
    fun U _ hVU s hs => closure_minimal (fun t ht => (hVU u₂ h2 t ht).le) isClosed_Ici hs
  have hPl : Pb γ h η a e F i V ≤ l := by
    refine le_of_not_gt fun hc => ?_
    obtain ⟨l', hl', -, U, hU, r, hr, hq⟩ := H.exists_good i hl hc
    have hne : U ≠ V := by
      rintro rfl
      have := (H.levels_mem i hV hr).1
      linarith [hl'.2]
    have hUV : Earlier η a e U V := by
      refine (H.earlier_total hV hU hne.symm).resolve_right fun h3 => ?_
      obtain ⟨-, h4⟩ := H.block_le i hV hU h3
      have h5 := (H.levels_mem i hU hr).1
      have h6 : (0 : ℝ) ≤ (tot γ h F (chartSide e i) V).toReal := ENNReal.toReal_nonneg
      linarith [hl'.2]
    have h3 := (H.land_sub hU (H.land_first i hU hr)).2.2.2
    rw [hq] at h3
    have h4 := before U hU hUV _ h3
    have h5 := rec_lt hτ (rec_first (H.yo_cont i) (yo_zero i) (H.yo_unb i) (hl.trans hl'.1.le)) hl'.1
    linarith
  have hlT : tot γ h F (chartSide e i) V < ⊤ →
      l ≤ Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal := by
    intro ht
    refine le_of_not_gt fun hc => ?_
    have h0 : 0 ≤ Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal :=
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    obtain ⟨l', hl', -, U, hU, r, hr, hq⟩ := H.exists_good i h0 hc
    have hne : U ≠ V := by
      rintro rfl
      have := H.qv_lt_top i hV hr.le ht
      linarith [hl'.1]
    have hVU : Earlier η a e V U := by
      refine (H.earlier_total hV hU hne.symm).resolve_left fun h3 => ?_
      obtain ⟨htU, h4⟩ := H.block_le i hU hV h3
      have h5 := H.qv_lt_top i hU hr.le htU
      have h6 : (0 : ℝ) ≤ (tot γ h F (chartSide e i) V).toReal := ENNReal.toReal_nonneg
      linarith [hl'.1]
    have h3 := (H.land_sub hU (H.land_first i hU hr)).2.2.2
    rw [hq] at h3
    have h4 := after U hU hVU _ h3
    have h5 := rec_lt (rec_first (H.yo_cont i) (yo_zero i) (H.yo_unb i) (h0.trans hl'.1.le)) hτ hl'.2
    linarith
  have hlt : ENNReal.ofReal (l - Pb γ h η a e F i V) < tot γ h F (chartSide e i) V := by
    rcases eq_or_ne (tot γ h F (chartSide e i) V) ⊤ with ht | ht
    · rw [ht]
      exact ENNReal.ofReal_lt_top
    refine (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.2 hPl) ht).2 ?_
    refine (sub_le_iff_le_add'.2 (hlT ht.lt_top)).lt_of_ne fun hc => ?_
    have h3 := H.land_pole i hV ht.lt_top
    rw [show Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal = l by linarith] at h3
    have h4 := (H.bank i V hV).last _ h3 u₂ h2
    have h5 := (rec_between (H.yo_unb i) hτ).1
    linarith
  obtain ⟨r, hr, hq⟩ : ∃ r : ℝ, 0 ≤ r ∧ qv γ h η a e F i V r = l := by
    rcases hPl.lt_or_eq with h3 | h3
    · obtain ⟨r, hr, hq⟩ := H.mem_levels i hV h3 hlt
      exact ⟨r, hr.le, hq⟩
    · exact ⟨0, le_rfl, (qv_zero i).trans h3⟩
  refine ⟨r, hr, hq, ?_⟩
  have h3 := H.land_last i hV hr
  rw [hq] at h3
  set θ := lastR (yo γ h η a e i) l with hθ
  have hRθ : Rec (yo γ h η a e i) l θ := rec_last (H.yo_cont i) (yo_zero i) (H.yo_unb i) hl
  have hτθ : τ ≤ θ := (rec_between (H.yo_unb i) hτ).2
  have hrel : (a + e.sign * τ, a + e.sign * θ) ∈ treeRel (zc γ h η i) := by
    have hz : ∀ s, Rec (yo γ h η a e i) l s → zc γ h η i (a + e.sign * s) = zc γ h η i a - l := by
      intro s hs
      have := hs.2.2
      unfold yo at this
      linarith
    refine ⟨(hz τ hτ).trans (hz θ hRθ).symm, fun v hv => ?_⟩
    change zc γ h η i (a + e.sign * τ) ≤ zc γ h η i v
    rw [hz τ hτ]
    have h5 : e.sign * (v - a) ∈ Icc 0 θ := by
      have h6 := hτ.1
      cases e
      · simp only [Side.sign] at hv ⊢
        rw [uIcc_of_ge (by linarith)] at hv
        exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
      · simp only [Side.sign] at hv ⊢
        rw [uIcc_of_le (by linarith)] at hv
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h7 := hRθ.2.1 _ h5
    unfold yo at h7
    rw [sign_mul_sign, add_sub_cancel] at h7
    linarith
  rcases H.same i τ θ hτ.1 hRθ.1 hrel with h4 | ⟨U, f, b, rfl, hU, -, w, hwτ, hwθ⟩
  · rw [h4]
    exact h3
  have hUV : U = V := by
    by_contra hne
    have h5 := (H.land_sub hU hwτ).2.2.2
    rcases H.earlier_total hV hU (Ne.symm hne) with h6 | h6
    · linarith [before U hU h6 _ h5]
    · linarith [after U hU h6 _ h5]
  subst hUV
  rw [(H.bank i U hU).single θ _ _ hwθ h3] at hwτ
  exact hwτ

/-! ### A record at a pinch -/

lemma record_pinch (i : Side) {l τ : ℝ} (hl : 0 ≤ l) (hτ : Rec (yo γ h η a e i) l τ)
    (hpinch : ∀ V, Blk η a e V → (∀ u ∈ timesIn η a e V, u ≤ τ) ∨ (∀ u ∈ timesIn η a e V, τ ≤ u)) :
    ENNReal.ofReal l = ∑' V : {V : Region // Blk η a e V ∧ ∀ u ∈ timesIn η a e V, u ≤ τ},
      tot γ h F (chartSide e i) V.1 := by
  have le_block : ∀ V, Blk η a e V → (∀ u ∈ timesIn η a e V, u ≤ τ) → tot γ h F (chartSide e i) V < ⊤ ∧
      Pb γ h η a e F i V + (tot γ h F (chartSide e i) V).toReal ≤ l := by
    intro V hV hVτ
    have key : ∀ r > 0, qv γ h η a e F i V r ≤ l := by
      intro r hr
      refine le_of_not_gt fun hc => ?_
      obtain ⟨r₁, hr1, hr1r, hr1l⟩ : ∃ r₁, 0 ≤ r₁ ∧ r₁ < r ∧ l ≤ qv γ h η a e F i V r₁ := by
        rcases le_or_gt l (qv γ h η a e F i V 0) with h1 | h1
        · exact ⟨0, le_rfl, hr, h1⟩
        obtain ⟨s, hs, hsl⟩ := intermediate_value_Icc hr.le ((H.qv_cont i hV).mono Icc_subset_Ici_self)
          (show l ∈ Icc (qv γ h η a e F i V 0) (qv γ h η a e F i V r) from ⟨h1.le, hc.le⟩)
        refine ⟨s, hs.1, hs.2.lt_of_ne fun e0 => ?_, hsl.ge⟩
        rw [e0] at hsl
        exact hc.ne' hsl
      obtain ⟨s, hs, -⟩ := H.dense_good i hV hr1 hr1r
      have hs0 : 0 < s := hr1.trans_lt hs.1
      have h2 : l < qv γ h η a e F i V s := hr1l.trans_lt (H.qv_strict i hV hr1 hs0.le hs.1)
      have h3 := (H.land_sub hV (H.land_first i hV hs0)).2.2.2
      have h4 := closure_minimal (fun t ht => hVτ t ht) isClosed_Iic h3
      have h5 := rec_lt hτ (rec_first (H.yo_cont i) (yo_zero i) (H.yo_unb i) (qv_nonneg i s)) h2
      exact absurd h4 (not_le.2 h5)
    have hPl : Pb γ h η a e F i V ≤ l := by
      refine ((qv_zero i).ge.trans ?_).trans (key 1 one_pos)
      exact (H.qv_strict i hV self_mem_Ici (mem_Ici.2 zero_le_one) one_pos).le
    have h1 : tot γ h F (chartSide e i) V ≤ ENNReal.ofReal (l - Pb γ h η a e F i V) := by
      refine le_of_tendsto (tendsto_len (chartSide e i) V) ((eventually_gt_atTop 0).mono fun r hr => ?_)
      refine (ENNReal.le_ofReal_iff_toReal_le (H.len_fin i hV r).ne (sub_nonneg.2 hPl)).2 ?_
      have h2 := key r hr
      unfold qv at h2
      linarith
    have ht := h1.trans_lt ENNReal.ofReal_lt_top
    refine ⟨ht, ?_⟩
    have := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hPl) h1
    linarith
  have ge_block : ∀ V, Blk η a e V → (∀ u ∈ timesIn η a e V, τ ≤ u) → l ≤ Pb γ h η a e F i V := by
    intro V hV hVτ
    refine le_of_not_gt fun hc => ?_
    obtain ⟨c, hc0, hcl⟩ : ∃ c > 0, qv γ h η a e F i V c < l := by
      have h1 : Tendsto (qv γ h η a e F i V) (𝓝[>] 0) (𝓝 (qv γ h η a e F i V 0)) :=
        (H.qv_cont i hV 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ fun s (hs : 0 < s) => hs.le)
      rw [qv_zero] at h1
      obtain ⟨c, h2, h3⟩ := ((h1.eventually_lt_const hc).and self_mem_nhdsWithin).exists
      exact ⟨c, h3, h2⟩
    obtain ⟨s, hs, -⟩ := H.dense_good i hV le_rfl hc0
    have h2 : qv γ h η a e F i V s < l := (H.qv_strict i hV hs.1.le hc0.le hs.2).trans hcl
    have h3 := (H.land_sub hV (H.land_first i hV hs.1)).2.2.2
    have h4 := closure_minimal (fun t ht => hVτ t ht) isClosed_Ici h3
    have h5 := rec_lt (rec_first (H.yo_cont i) (yo_zero i) (H.yo_unb i) (qv_nonneg i s)) hτ h2
    exact absurd h4 (not_le.2 h5)
  set A := {V : Region | Blk η a e V ∧ ∀ u ∈ timesIn η a e V, u ≤ τ} with hA
  set J := fun V : A => Ioo (Pb γ h η a e F i V.1)
    (Pb γ h η a e F i V.1 + (tot γ h F (chartSide e i) V.1).toReal) with hJ
  have : Countable A := (H.countable_blk.mono fun V hV => hV.1).to_subtype
  have hsub : (⋃ V : A, J V) ⊆ Ioo 0 l := by
    refine iUnion_subset fun V s hs => ⟨?_, ?_⟩
    · exact (show (0 : ℝ) ≤ Pb γ h η a e F i V.1 from ENNReal.toReal_nonneg).trans_lt hs.1
    · exact hs.2.trans_le (le_block V.1 V.2.1 V.2.2).2
  have hcov : volume (Ioo 0 l \ ⋃ V : A, J V) = 0 := by
    have h1 : ∀ᵐ s : ℝ, 0 < s → ∃ U, Blk η a e U ∧ ∃ r > 0, qv γ h η a e F i U r = s := by
      filter_upwards [H.fill i] with s h3 hs
      obtain ⟨U, hU, r, hr, h4⟩ := h3 hs
      refine ⟨U, hU, r, hr, ?_⟩
      have h5 := congrArg ENNReal.toReal h4
      rw [ENNReal.toReal_ofReal hs.le, ENNReal.toReal_add (H.bank i U hU).before.ne (H.len_fin i hU r).ne] at h5
      exact h5.symm
    refine measure_mono_null (fun s hs => ?_) (ae_iff.1 h1)
    intro h2
    obtain ⟨U, hU, r, hr, h3⟩ := h2 hs.1.1
    have hUA : U ∈ A := by
      refine ⟨hU, (hpinch U hU).resolve_right fun h4 => ?_⟩
      have h5 := ge_block U hU h4
      have h6 := (H.levels_mem i hU hr).1
      linarith [hs.1.2]
    refine hs.2 (mem_iUnion.2 ⟨⟨U, hUA⟩, ?_, ?_⟩)
    · exact h3 ▸ (H.levels_mem i hU hr).1
    · exact h3 ▸ H.qv_lt_top i hU hr.le (le_block U hU hUA.2).1
  have hdisj : Pairwise (Function.onFun Disjoint J) := by
    intro V V' hne
    have h1 : V.1 ≠ V'.1 := fun h => hne (Subtype.ext h)
    refine disjoint_left.2 fun s hs hs' => ?_
    rcases H.earlier_total V.2.1 V'.2.1 h1 with h2 | h2
    · have h3 := (H.block_le i V'.2.1 V.2.1 h2).2
      linarith [hs.1, hs'.2]
    · have h3 := (H.block_le i V.2.1 V'.2.1 h2).2
      linarith [hs.2, hs'.1]
  have h1 : volume (⋃ V : A, J V) = ENNReal.ofReal l := by
    rw [show ENNReal.ofReal l = volume (Ioo 0 l) by rw [Real.volume_Ioo, sub_zero]]
    refine le_antisymm (measure_mono hsub) ?_
    calc volume (Ioo 0 l) ≤ volume ((⋃ V : A, J V) ∪ (Ioo 0 l \ ⋃ V : A, J V)) :=
          measure_mono (fun s hs => by
            by_cases h : s ∈ ⋃ V : A, J V
            · exact Or.inl h
            · exact Or.inr ⟨hs, h⟩)
      _ ≤ volume (⋃ V : A, J V) + volume (Ioo 0 l \ ⋃ V : A, J V) := measure_union_le _ _
      _ = volume (⋃ V : A, J V) := by rw [hcov, add_zero]
  rw [← h1, measure_iUnion hdisj fun _ => measurableSet_Ioo]
  refine tsum_congr fun V => ?_
  show volume (J V) = tot γ h F (chartSide e i) V.1
  rw [hJ]
  change volume (Ioo _ _) = _
  rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_toReal (le_block V.1 V.2.1 V.2.2).1.ne]

end Setting

end MoT.Pf.S21_H2
