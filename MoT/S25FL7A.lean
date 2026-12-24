import MoT.Sk25Def
import MoT.Pf.S21_H4Def

/-!
# Piece 25.Fl7, part A: the deterministic steps

Text `38-flats.tex` 163-191.

* `exists_return`: after a strict ancestor `s` there is a first time at which one coordinate is back at its value at `s`; the two times are linked.
* `chain_left`: a chain of links which avoids `s` and stays before the return does not pass over `s`.
* `leftOver_eq`: if no point visited both before and after `s` is new, the domain left over is the same at `s` and at the return.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped Real

namespace MoT.S25FL7

open MoT.Sfc MoT.Sk25 MoT.Pf.S21_H4

/-- The next return after a strict ancestor. -/
theorem exists_return {z : ℝ → ℝ × ℝ} (hz : Continuous z) {s t : ℝ} (hst : s < t)
    (hup : ∀ r ∈ Ioc s t, ∀ i, coord i (z s) < coord i (z r)) (hlow : ∃ N ≥ t, (z N).1 < (z s).1) :
    ∃ b > t, (∀ r ∈ Ioo s b, ∀ i, coord i (z s) < coord i (z r)) ∧ ∃ i, (s, b) ∈ treeRel fun u => coord i (z u) := by
  obtain ⟨N, hN, hNs⟩ := hlow
  set f : ℝ → ℝ := fun r => min ((z r).1 - (z s).1) ((z r).2 - (z s).2) with hf
  have hfc : Continuous f := (hz.fst.sub continuous_const).min (hz.snd.sub continuous_const)
  have hpos : ∀ r, 0 < f r ↔ ∀ i, coord i (z s) < coord i (z r) := by
    intro r
    rw [hf, lt_min_iff, sub_pos, sub_pos]
    refine ⟨fun h i => ?_, fun h => ⟨h .left, h .right⟩⟩
    cases i
    · exact h.1
    · exact h.2
  obtain ⟨b, ⟨⟨htb, hbN⟩, hfb⟩, hleast⟩ := (isCompact_Icc.inter_right (isClosed_le hfc continuous_const) :
    IsCompact (Icc t N ∩ {r | f r ≤ 0})).exists_isLeast ⟨N, ⟨hN, le_rfl⟩, (min_le_left _ _).trans (sub_neg.2 hNs).le⟩
  have hft : 0 < f t := (hpos t).2 (hup t ⟨hst, le_rfl⟩)
  have htb' : t < b := lt_of_le_of_ne htb fun h => not_lt.2 hfb (h ▸ hft)
  have hin : ∀ r ∈ Ioo s b, 0 < f r := by
    intro r hr
    rcases le_or_gt r t with h | h
    · exact (hpos r).2 (hup r ⟨hr.1, h⟩)
    · by_contra hn
      exact not_lt.2 (hleast ⟨⟨h.le, hr.2.le.trans hbN⟩, not_lt.1 hn⟩) hr.2
  have hfb0 : 0 ≤ f b := by
    have hmem : b ∈ closure (Ioo s b) := by
      rw [closure_Ioo (hst.trans htb').ne]; exact ⟨(hst.trans htb').le, le_rfl⟩
    exact closure_minimal (fun r hr => (hin r hr).le) (isClosed_le continuous_const hfc) hmem
  have hge : ∀ r ∈ Icc s b, ∀ i, coord i (z s) ≤ coord i (z r) := by
    intro r hr i
    rcases hr.1.eq_or_lt with rfl | h1
    · exact le_rfl
    · rcases hr.2.eq_or_lt with rfl | h2
      · obtain ⟨g1, g2⟩ := le_min_iff.1 hfb0
        cases i
        · exact sub_nonneg.1 g1
        · exact sub_nonneg.1 g2
      · exact ((hpos r).1 (hin r ⟨h1, h2⟩) i).le
  refine ⟨b, htb', fun r hr => (hpos r).1 (hin r hr), ?_⟩
  have key : ∀ i, coord i (z b) = coord i (z s) → (s, b) ∈ treeRel fun u => coord i (z u) := fun i hi =>
    ⟨hi.symm, fun u hu => hge u (by rwa [uIcc_of_le (hst.trans htb').le] at hu) i⟩
  rcases min_choice ((z b).1 - (z s).1) ((z b).2 - (z s).2) with h | h
  · exact ⟨.left, key .left (sub_eq_zero.1 (h.symm.trans (le_antisymm hfb hfb0)))⟩
  · exact ⟨.right, key .right (sub_eq_zero.1 (h.symm.trans (le_antisymm hfb hfb0)))⟩

/-- A chain of links from a time before `s`, all of whose times are before `b` and none of which is `s`, stays before `s`: no link passes over `s`,
because both coordinates are above their values at `s` on `(s, b)`. -/
theorem chain_left {z : C(ℝ, ℝ × ℝ)} {I : Set ℝ} {p s b : ℝ} (hp : p < s)
    (hgood : ∀ w, (p, w) ∈ linkRel z I → w < b ∧ w ≠ s) (hup : ∀ r ∈ Ioo s b, ∀ i, coord i (z s) < coord i (z r)) :
    ∀ n w, (p, w) ∈ chain z I n → w < s := by
  intro n
  induction n with
  | zero => rintro w ⟨-, h⟩; exact lt_of_eq_of_lt (show w = p from h.symm) hp
  | succ n ih =>
    intro w hw
    have hgw := hgood w (mem_iUnion.2 ⟨n + 1, hw⟩)
    rcases hw with hw | ⟨t, ht, -, -, i, hti, hmin⟩
    · exact ih w hw
    · by_contra hn
      have hsw : s < w := lt_of_le_of_ne (not_lt.1 hn) hgw.2.symm
      have h1 := hmin s (by rw [uIcc_of_le ((ih t ht).trans hsw).le]; exact ⟨(ih t ht).le, hsw.le⟩)
      exact absurd (hup w ⟨hsw, hgw.1⟩ i) (not_lt.2 (le_of_eq_of_le (show coord i (z w) = coord i (z t) from hti.symm) h1))

/-- **The domain left over does not change on `[s, T]`** if each point of the open half-plane which is visited both up to `s` and in `[s, T]` is
visited again from `T` on. -/
theorem leftOver_eq {β : ℝ → Sph} {s T e : ℝ} (hsT : s ≤ T) (hc : Continuous β) (hafter : ∀ u, e ≤ u → β u = pt 0)
    (hbefore : ∃ o, ∀ u ≤ o, β u = pole) (hr : half ⊆ range β) (hp : pole ∉ β '' Ici s)
    (hd : ∀ u ≤ s, ∀ v ∈ Icc s T, β u = β v → β u ∈ half → β u ∈ β '' Ici T) : leftOver β s = leftOver β T := by
  have hcl : IsClosed (β '' Ici s) := by
    have : β '' Ici s = β '' Icc s (max s e) := by
      refine Subset.antisymm ?_ (image_mono Icc_subset_Ici_self)
      rintro _ ⟨u, hu, rfl⟩
      rcases le_total u (max s e) with h | h
      · exact ⟨u, ⟨hu, h⟩, rfl⟩
      · exact ⟨max s e, ⟨le_max_left _ _, le_rfl⟩, (hafter _ (le_max_right _ _)).trans (hafter _ ((le_max_right _ _).trans h)).symm⟩
    rw [this]
    exact (isCompact_Icc.image hc).isClosed
  have hcl' : IsClosed (β '' Iic s) := by
    obtain ⟨o, ho⟩ := hbefore
    have : β '' Iic s = β '' Icc (min s o) s := by
      refine Subset.antisymm ?_ (image_mono Icc_subset_Iic_self)
      rintro _ ⟨u, hu, rfl⟩
      rcases le_total (min s o) u with h | h
      · exact ⟨u, ⟨h, hu⟩, rfl⟩
      · exact ⟨min s o, ⟨le_rfl, min_le_left _ _⟩, (ho _ (min_le_right _ _)).trans (ho _ (h.trans (min_le_right _ _))).symm⟩
    rw [this]
    exact (isCompact_Icc.image hc).isClosed
  have hsub : β '' Ici T ⊆ β '' Ici s := image_mono (Ici_subset_Ici.2 hsT)
  have hpT : pole ∉ β '' Ici T := fun h => hp (hsub h)
  unfold leftOver activeRegion
  rw [ite_eq_right hp, ite_eq_right hpT]
  ext z
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun h => h2 (hsub h)⟩, closure_mono (connectedComponentIn_mono z (sdiff_subset_sdiff_right hsub)) h3⟩
  · rintro ⟨hz, h3⟩
    set C := connectedComponentIn (half \ β '' Ici T) z with hC
    have hCs : C ⊆ half \ β '' Ici T := connectedComponentIn_subset _ _
    have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
    have hzC : z ∈ C := mem_connectedComponentIn hz
    have hsT' : IsClosed (β '' Icc s T) := (isCompact_Icc.image hc).isClosed
    have hcover : C ⊆ β '' Iic s ∪ β '' Icc s T := by
      intro y hy
      obtain ⟨u, rfl⟩ := hr (hCs hy).1
      rcases le_total u s with h | h
      · exact Or.inl ⟨u, h, rfl⟩
      · exact Or.inr ⟨u, ⟨h, (not_le.1 fun h' => (hCs hy).2 ⟨u, h', rfl⟩).le⟩, rfl⟩
    have hdis : C ∩ (β '' Iic s ∩ β '' Icc s T) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨hy, ⟨u, hu, rfl⟩, v, hv, huv⟩
      exact (hCs hy).2 (hd u hu v hv huv.symm (hCs hy).1)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ hcl' hsT' hcover hdis with h | h
    · have hCa : C ⊆ half \ β '' Ici s := by
        intro y hy
        refine ⟨(hCs hy).1, ?_⟩
        rintro ⟨v, hv, rfl⟩
        have hvT : v ≤ T := (not_le.1 fun h' => (hCs hy).2 ⟨v, h', rfl⟩).le
        exact eq_empty_iff_forall_notMem.1 hdis (β v) ⟨hy, h hy, v, ⟨hv, hvT⟩, rfl⟩
      exact ⟨hCa hzC, closure_mono (hpre.subset_connectedComponentIn hzC hCa) h3⟩
    · exact absurd (closure_minimal (h.trans (image_mono Icc_subset_Ici_self)) hcl h3) hp

end MoT.S25FL7
