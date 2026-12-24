import MoT.Sk31Def
import MoT.Pf.S02_B6b
import MoT.Pf.S02_B3a

/-!
# 32.L5, part A: the gaps of one path, the sum of the lifetimes and the sum of the drops (task S32L5)

Deterministic. `gap_iff` is the statement `Lev.isGap_iff`, proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L5

open MoT.Lev MoT.Sk31 MoT.Pf.S02_B6b

variable {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} {y : ℝ≥0 → ℝ}

theorem invR_mem (h : IsClock F l) (v : ℝ≥0) : invR l v ∈ F := by
  refine (h.supp _).2 fun ε hε => ?_
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt (h.top.eventually_gt_atTop v).exists
    (show sInf {t | v < l t} < invR l v + ε from lt_add_of_pos_right _ hε)
  calc l (invR l v - ε) ≤ l (invR l v) := h.mono tsub_le_self
    _ = v := l_invR h v
    _ < l t := ht
    _ ≤ _ := h.mono hlt.le

theorem invL_mem (h : IsClock F l) (h0 : (0 : ℝ≥0) ∈ F) (v : ℝ≥0) : invL l v ∈ F := by
  rcases eq_or_ne (invL l v) 0 with e | e
  · rw [e]; exact h0
  refine (h.supp _).2 fun ε hε => ?_
  have h1 : l (invL l v - ε) < v := by
    by_contra hc
    exact absurd ((invL_le_iff h _ _).2 (not_lt.1 hc)) (not_le.2 (tsub_lt_self (pos_iff_ne_zero.2 e) hε))
  exact h1.trans_le ((l_invL h v).ge.trans (h.mono le_self_add))

/-- Inside the interval of the label `v` the clock is `v`. -/
theorem l_mid (h : IsClock F l) {v t : ℝ≥0} (ht : t ∈ Ioo (invL l v) (invR l v)) : l t = v :=
  le_antisymm (le_of_lt_invR' ht.2) ((invL_le_iff h _ _).1 ht.1.le)

theorem gap_of_label (h : IsClock F l) (h0 : (0 : ℝ≥0) ∈ F) {v : ℝ≥0} (hv : v ∈ gapLabels l) :
    IsGap F (invL l v) (invR l v) := by
  refine ⟨hv, invL_mem h h0 v, invR_mem h v, fun t ht hF => ?_⟩
  obtain ⟨a, ha, ha'⟩ := exists_between ht.1
  obtain ⟨b, hb, hb'⟩ := exists_between ht.2
  have hε : 0 < min (t - a) (b - t) := lt_min (tsub_pos_of_lt ha') (tsub_pos_of_lt hb)
  have h1 := (h.supp t).1 hF _ hε
  have h2 : a ≤ t - min (t - a) (b - t) := le_tsub_of_add_le_left (by
    calc min (t - a) (b - t) + a ≤ (t - a) + a := by gcongr; exact min_le_left _ _
      _ = t := tsub_add_cancel_of_le ha'.le)
  have h3 : t + min (t - a) (b - t) ≤ b := by
    calc t + min (t - a) (b - t) ≤ t + (b - t) := by gcongr; exact min_le_right _ _
      _ = b := add_tsub_cancel_of_le hb.le
  have h4 : v ≤ l (t - min (t - a) (b - t)) := (l_mid h ⟨ha, ha'.trans ht.2⟩).ge.trans (h.mono h2)
  have h5 : l (t + min (t - a) (b - t)) ≤ v := (h.mono h3).trans (l_mid h ⟨ht.1.trans hb, hb'⟩).le
  exact absurd h1 (not_lt.2 (h5.trans h4))

/-- The gaps are the intervals `(T_{v-}, T_v)`. -/
theorem gap_iff (h : IsClock F l) (h0 : (0 : ℝ≥0) ∈ F) (a b : ℝ≥0) :
    IsGap F a b ↔ l b ∈ gapLabels l ∧ a = invL l (l b) ∧ b = invR l (l b) := by
  constructor
  · intro g
    have hab : l a = l b := by
      refine le_antisymm (h.mono g.lt.le) (not_lt.1 fun hlt => ?_)
      obtain ⟨w, hw1, hw2⟩ := exists_between hlt
      refine g.empty (invR l w) ⟨?_, ?_⟩ (invR_mem h w)
      · exact h.mono.reflect_lt (by rwa [l_invR h])
      · exact h.mono.reflect_lt (by rwa [l_invR h])
    have ha : a = invL l (l b) := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) ((invL_le_iff h _ _).2 hab.ge)
      have hε : 0 < min (a - invL l (l b)) (b - a) := lt_min (tsub_pos_of_lt hlt) (tsub_pos_of_lt g.lt)
      have h1 := (h.supp a).1 g.left _ hε
      have h2 : invL l (l b) ≤ a - min (a - invL l (l b)) (b - a) := le_tsub_of_add_le_left (by
        calc min (a - invL l (l b)) (b - a) + invL l (l b) ≤ (a - invL l (l b)) + invL l (l b) := by gcongr; exact min_le_left _ _
          _ = a := tsub_add_cancel_of_le hlt.le)
      have h3 : a + min (a - invL l (l b)) (b - a) ≤ b := by
        calc a + min (a - invL l (l b)) (b - a) ≤ a + (b - a) := by gcongr; exact min_le_right _ _
          _ = b := add_tsub_cancel_of_le g.lt.le
      exact absurd h1 (not_lt.2 ((h.mono h3).trans ((l_invL h (l b)).ge.trans (h.mono h2))))
    have hb : b = invR l (l b) := by
      refine le_antisymm (le_csInf (h.top.eventually_gt_atTop _).exists fun t ht => (h.mono.reflect_lt ht).le) ?_
      refine not_lt.1 fun hlt => ?_
      have hε : 0 < min (b - a) (invR l (l b) - b) := lt_min (tsub_pos_of_lt g.lt) (tsub_pos_of_lt hlt)
      have h1 := (h.supp b).1 g.right _ hε
      have h2 : a ≤ b - min (b - a) (invR l (l b) - b) := le_tsub_of_add_le_left (by
        calc min (b - a) (invR l (l b) - b) + a ≤ (b - a) + a := by gcongr; exact min_le_left _ _
          _ = b := tsub_add_cancel_of_le g.lt.le)
      have h3 : b + min (b - a) (invR l (l b) - b) ≤ invR l (l b) := by
        calc b + min (b - a) (invR l (l b) - b) ≤ b + (invR l (l b) - b) := by gcongr; exact min_le_right _ _
          _ = _ := add_tsub_cancel_of_le hlt.le
      exact absurd h1 (not_lt.2 ((h.mono h3).trans ((l_invR h (l b)).le.trans (hab.ge.trans (h.mono h2)))))
    refine ⟨?_, ha, hb⟩
    show invL l (l b) < invR l (l b)
    rw [← ha, ← hb]; exact g.lt
  · rintro ⟨h1, h2, h3⟩
    have := gap_of_label h h0 h1
    rwa [← h2, ← h3] at this

theorem disj (h : IsClock F l) : Pairwise (Function.onFun Disjoint fun v : ℝ≥0 => Ioo (invL l v) (invR l v)) :=
  fun _ _ hvw => disjoint_left.2 fun _ h1 h2 => hvw ((l_mid h h1).symm.trans (l_mid h h2))

theorem countable_labels (h : IsClock F l) : (gapLabels l).Countable :=
  Set.PairwiseDisjoint.countable_of_isOpen (s := fun v : ℝ≥0 => Ioo (invL l v) (invR l v)) (fun _ _ _ _ hvw => disj h hvw)
    (fun _ _ => isOpen_Ioo) fun _ hv => nonempty_Ioo.2 hv

theorem leb_Ioo (a b : ℝ≥0) : leb (Ioo a b) = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  have : NullSingletonClass leb := ⟨Pf.S02_B3.leb_singleton⟩
  rw [measure_congr Ioo_ae_eq_Ioc, Pf.S02_B3.leb_Ioc]

/-- **`T_v` is the sum of the lifetimes**, for a null set `F`. -/
theorem sum_life (h : IsClock F l) (h0 : (0 : ℝ≥0) ∈ F) (hF : leb F = 0) (v : ℝ≥0) :
    HasSum (fun w : {w // w ∈ gapLabels l ∧ w ≤ v} => ((invR l w - invL l w : ℝ≥0) : ℝ)) (invR l v) := by
  have hc : Countable {w // w ∈ gapLabels l ∧ w ≤ v} := ((countable_labels h).mono fun _ hw => hw.1).to_subtype
  let U : Set ℝ≥0 := ⋃ w : {w // w ∈ gapLabels l ∧ w ≤ v}, Ioo (invL l w) (invR l w)
  have h1 : leb U = ∑' w : {w // w ∈ gapLabels l ∧ w ≤ v}, ((invR l w - invL l w : ℝ≥0) : ℝ≥0∞) := by
    have hd : Pairwise (Function.onFun Disjoint fun w : {w // w ∈ gapLabels l ∧ w ≤ v} => Ioo (invL l w) (invR l w)) :=
      fun a b hab => disj h fun e => hab (Subtype.ext e)
    rw [measure_iUnion hd fun _ => measurableSet_Ioo]
    exact tsum_congr fun w => leb_Ioo _ _
  have h2 : U ⊆ Iic (invR l v) := iUnion_subset fun w t ht => ht.2.le.trans ((strictMono_invR h).monotone w.2.2)
  have h3 : Iic (invR l v) ⊆ U ∪ F := fun t ht => by
    by_cases htF : t ∈ F
    · exact Or.inr htF
    have a1 : invL l (l t) ≤ t := (invL_le_iff h _ _).2 le_rfl
    have a2 : t ≤ invR l (l t) :=
      le_csInf (h.top.eventually_gt_atTop _).exists fun s hs => (h.mono.reflect_lt hs).le
    have b1 : invL l (l t) < t := lt_of_le_of_ne a1 fun e => htF (e ▸ invL_mem h h0 (l t))
    have b2 : t < invR l (l t) := lt_of_le_of_ne a2 fun e => htF (e ▸ invR_mem h (l t))
    exact Or.inl (mem_iUnion.2 ⟨⟨l t, b1.trans b2, (h.mono ht).trans (l_invR h v).le⟩, b1, b2⟩)
  have h4 : leb U = (invR l v : ℝ≥0∞) := by
    rw [← Pf.S02_B3.leb_Iic]
    refine le_antisymm (measure_mono h2) ((measure_mono h3).trans ((measure_union_le _ _).trans ?_))
    rw [hF, add_zero]
  rw [NNReal.hasSum_coe, ← ENNReal.hasSum_coe, ← h4, h1]
  exact ENNReal.summable.hasSum

/-- **`-I` is the sum of the completed drops.** -/
theorem sum_drop (h : IsClock (infSet y) l) (h0 : (0 : ℝ≥0) ∈ infSet y) (hL : LadderPath y) (t : ℝ≥0) :
    HasSum (fun w : {w // w ∈ gapLabels l ∧ invR l w ≤ t} => undershoot l y w) (-infOn y 0 t) := by
  let e : {w // w ∈ gapLabels l ∧ invR l w ≤ t} → {r // r ∈ drops y ∧ r ≤ t} := fun w =>
    ⟨invR l w, (hL.drop _).2 ⟨_, gap_of_label h h0 w.2.1⟩, w.2.2⟩
  have he : Function.Bijective e := by
    refine ⟨fun w w' hw => Subtype.ext ((strictMono_invR h).injective (congrArg Subtype.val hw)), fun r => ?_⟩
    obtain ⟨a, ha⟩ := (hL.drop _).1 r.2.1
    obtain ⟨h1, -, h3⟩ := (gap_iff h h0 _ _).1 ha
    exact ⟨⟨l r, h1, h3.symm.trans_le r.2.2⟩, Subtype.ext h3.symm⟩
  have hs := (Equiv.ofBijective e he).hasSum_iff.2 (hL.sum t)
  convert hs using 1
  funext w
  obtain ⟨-, -, -, g⟩ := hL.gap _ _ (gap_of_label h h0 w.2.1)
  show undershoot l y w = oldMin y (invR l w) - y (invR l w)
  rw [undershoot, g]

end MoT.S32L5
