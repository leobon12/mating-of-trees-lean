import MoT.Num.N25_3Domain
import MoT.S25FL9
import MoT.S27UBF
import MoT.S27GDBDef
import MoT.Pf.S21_main

/-!
# 25.3, the example: the curve

* `past_visits`: at the start `a` of a gap of the ancestor-free set `F`, all points visited in `(0, a)` are in the closure of `U_a`.
* `example_point`: with the times `s < a < t < b < w` of `N25_3Record`, `η(t) = η(w) = η(s)` is on the boundary of `U_t`, and `t ∉ F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N25_3

open MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sec25Comp MoT.S25LK MoT.Sec25Fl8 MoT.S25FL9 MoT.Pf.S21_H4

variable {γ : ℝ} {h : PlaneField} {c : Contour} {Z : ℝ → ℝ × ℝ}

/-- The start of a gap is a good time: no gap ends there, since `F` has no isolated points. -/
theorem good_left (S : Sample γ h c 0 Z (ancFree (incrZ Z 0))) {a b : ℝ≥0} (hg : IsGap (ancFree (incrZ Z 0)) a b) : IsGood (incrZ Z 0) a := by
  refine ⟨hg.left, (gap_facts S hg).1, fun d hd => ?_⟩
  obtain ⟨g, hg1, hg2⟩ := mem_closure_iff.1 (S.dense hg.left) _ isOpen_Ioo (show a ∈ Ioo d b from ⟨hd.lt, hg.lt⟩)
  rcases lt_trichotomy g a with h2 | h2 | h2
  · exact hd.empty g ⟨hg1.1, h2⟩ hg2.1
  · exact hg2.2.2 d (h2.symm ▸ hd)
  · exact hg.empty g ⟨h2, hg1.2⟩ hg2.1

/-- **All points visited before the start of a gap are in the closure of `U`.** -/
theorem past_visits (S : Sample γ h c 0 Z (ancFree (incrZ Z 0))) (hs : ∀ s t, s < t → ∃ w ∈ Ioo s t, c.η ⁻¹' {c.η w} = {w})
    (hP : ∀ r : ℚ, PastRead c Z r) {a b : ℝ≥0} (hg : IsGap (ancFree (incrZ Z 0)) a b) {s : ℝ} (hs0 : 0 < s) (hsa : s < a) :
    c.η s ∈ closure (rootComp c 0 a) := by
  obtain ⟨hl, hU, -⟩ := gap_facts S hg
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hg.lt)
  have hUq : rootComp c 0 q = rootComp c 0 a := (hU q ⟨hq1.le, hq2.le⟩).trans (hU a ⟨le_rfl, NNReal.coe_le_coe.2 hg.lt.le⟩).symm
  have hgood := good_left S hg
  -- the points of single visits
  have key : ∀ w ∈ Ioo 0 (a : ℝ), c.η ⁻¹' {c.η w} = {w} → c.η w ∈ rootComp c 0 a := by
    intro w hw hw1
    obtain ⟨E, hE, h0E, hwE⟩ := same_bead S.cont S.facts (hP q) hw.1.le (hw.2.trans hq1) S.once hw1 (fun p hp hall => by
      refine S.good a hgood ⟨p, hp.1⟩ ⟨NNReal.coe_lt_coe.1 (hp.2.trans_lt hw.2), fun r hr => ?_⟩
      have := hall r ⟨NNReal.coe_le_coe.2 hr.1, (NNReal.coe_le_coe.2 hr.2).trans hq1.le⟩
      simp only [incrZ, zero_add, Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right]
      exact this)
    have hEo : E ⊆ openPast c q := by obtain ⟨y, -, rfl⟩ := hE; exact connectedComponentIn_subset _ _
    have hEc : IsPreconnected E := by obtain ⟨y, -, rfl⟩ := hE; exact isPreconnected_connectedComponentIn
    have hpre : IsPreconnected (pt ⁻¹' E) := by
      refine hEc.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap fun y hy => ?_
      obtain ⟨z, -, e⟩ := hEo hy
      exact ⟨z, e⟩
    rw [← hUq]
    refine hpre.subset_connectedComponentIn h0E (fun z hz => ?_) hwE
    rintro ⟨u, hu, rfl⟩
    exact notMem_openPast S.facts (by have : 0 + (q : ℝ) ≤ u := hu; linarith) (hEo hz)
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  have hN' : c.η ⁻¹' N ∩ Ioo 0 (a : ℝ) ∈ 𝓝 s := inter_mem (S.cont.continuousAt hN) (Ioo_mem_nhds hs0 hsa)
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN'
  obtain ⟨w, hw, hw1⟩ := hs l r (hlr.1.trans hlr.2)
  exact ⟨_, (hsub hw).1, key w (hsub hw).2 hw1⟩

/-- **The point of the example, one sample.** `s ~ w` in the tree of the colour `i`, `t ~ w` in the tree of the colour `j`. -/
theorem example_point (S : Sample γ h c 0 Z (ancFree (incrZ Z 0))) (hs : ∀ s t, s < t → ∃ w ∈ Ioo s t, c.η ⁻¹' {c.η w} = {w})
    (hP : ∀ r : ℚ, PastRead c Z r) {z : C(ℝ, ℝ × ℝ)} (hz : ⇑z = Z) (hlink : ∀ s t : ℝ, c.η s = c.η t ↔ (s, t) ∈ linkRel z univ)
    {a b : ℝ≥0} (hg : IsGap (ancFree (incrZ Z 0)) a b) {i j : Side} {r s t w : ℝ≥0} (hrs : r < s) (hsa : s < a) (hat : a < t) (htb : t < b) (hbw : b < w)
    (h1 : coord i (Z s) = coord i (Z w)) (h1' : ∀ u : ℝ≥0, u ∈ Icc s w → coord i (Z w) ≤ coord i (Z u))
    (h2 : coord j (Z t) = coord j (Z w)) (h2' : ∀ u : ℝ≥0, u ∈ Icc t w → coord j (Z w) ≤ coord j (Z u)) :
    0 < t ∧ c.η t ∈ frontier (rootComp c 0 t) ∧ t ∉ ancFree (incrZ Z 0) := by
  have one : ∀ (k : Side) (p : ℝ≥0), p ≤ w → coord k (Z p) = coord k (Z w) → (∀ u : ℝ≥0, u ∈ Icc p w → coord k (Z w) ≤ coord k (Z u)) →
      c.η p = c.η w := by
    intro k p hp e hmin
    refine (hlink p w).2 (mem_iUnion.2 ⟨1, Or.inr ⟨p, ⟨mem_univ _, rfl⟩, mem_univ _, mem_univ _, k, ?_⟩⟩)
    rw [hz]
    refine ⟨e, fun u hu => ?_⟩
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hp)] at hu
    show coord k (Z p) ≤ coord k (Z u)
    rw [e]
    exact hmin ⟨u, p.2.trans hu.1⟩ ⟨hu.1, hu.2⟩
  have e : c.η t = c.η s := (one j t (htb.trans hbw).le h2 h2').trans (one i s (hsa.trans (hg.lt.trans hbw)).le h1 h1').symm
  obtain ⟨hl, hU, -⟩ := gap_facts S hg
  have ht0 : 0 < t := hl.trans hat
  have hUt : rootComp c 0 t = rootComp c 0 a :=
    (hU t ⟨NNReal.coe_le_coe.2 hat.le, NNReal.coe_le_coe.2 htb.le⟩).trans (hU a ⟨le_rfl, NNReal.coe_le_coe.2 hg.lt.le⟩).symm
  refine ⟨ht0, ?_, hg.empty t ⟨hat, htb⟩⟩
  rw [(isOpen_rootComp S.facts t).frontier_eq]
  refine ⟨?_, fun hm => connectedComponentIn_subset _ _ hm ⟨t, by simp, rfl⟩⟩
  rw [hUt, e]
  exact past_visits S hs hP hg (NNReal.coe_pos.2 (pos_of_gt hrs)) (NNReal.coe_lt_coe.2 hsa)

end MoT.Num.N25_3
