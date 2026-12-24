import MoT.S25LKDef
import MoT.Pf.S25_Fl8
import MoT.S25FL9A
import MoT.Sk25Def

/-!
# Flats in the plane, part A: deterministic steps

* `flat_iff`: if the pairs of times with one value are the pairs in one closed gap, the flats are the closed gaps.
* `rootComp_mono`, `rootComp_const`: `U_t` grows; it does not change while the curve fills an open set `O` which it leaves with its boundary still
  to come.
* `weakAnc_of_const`: if `U` has one value on `[s, t]`, each time between has a weak ancestor.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal Real

namespace MoT.S25LK

open MoT.Sfc MoT.Lev MoT.Sec25Fl8 MoT.S25FL9

/-! ## Flats and gaps -/

/-- `(l, r)` is a gap of `A`, with real ends. -/
def RGap (A : Set ℝ≥0) (l r : ℝ) : Prop := ∃ c d : ℝ≥0, (c : ℝ) = l ∧ (d : ℝ) = r ∧ IsGap A c d

/-- No end of a gap is inside another gap. -/
theorem RGap.not_mem {A : Set ℝ≥0} {l r l' r' : ℝ} (h : RGap A l r) (h' : RGap A l' r') : l ∉ Ioo l' r' ∧ r ∉ Ioo l' r' := by
  obtain ⟨c, d, rfl, rfl, g⟩ := h
  obtain ⟨c', d', rfl, rfl, g'⟩ := h'
  exact ⟨fun hm => g'.empty c ⟨NNReal.coe_lt_coe.1 hm.1, NNReal.coe_lt_coe.1 hm.2⟩ g.left,
    fun hm => g'.empty d ⟨NNReal.coe_lt_coe.1 hm.1, NNReal.coe_lt_coe.1 hm.2⟩ g.right⟩

theorem RGap.lt {A : Set ℝ≥0} {l r : ℝ} (h : RGap A l r) : l < r := by
  obtain ⟨c, d, rfl, rfl, g⟩ := h
  exact NNReal.coe_lt_coe.2 g.lt

/-- **The flats are the closed gaps.** -/
theorem flat_iff {α : Type*} {f : ℝ → α} {S : Set ℝ} {A : Set ℝ≥0}
    (h1 : ∀ s ∈ S, ∀ t ∈ S, s < t → f s = f t → ∃ l r, RGap A l r ∧ l ≤ s ∧ t ≤ r ∧ Icc l r ⊆ S)
    (h2 : ∀ l r, RGap A l r → Icc l r ⊆ S → ∀ s ∈ Icc l r, f s = f r) (J : Set ℝ) :
    IsFlat f S J ↔ ∃ l r, RGap A l r ∧ Icc l r ⊆ S ∧ J = Icc l r := by
  -- a set of constancy which meets a closed gap in two points is in it
  have key : ∀ (K : Set ℝ), K ⊆ S → (∀ s ∈ K, ∀ t ∈ K, f s = f t) → ∀ l r, RGap A l r → ∀ s ∈ K, ∀ t ∈ K, l ≤ s → s < t → t ≤ r →
      K ⊆ Icc l r := by
    intro K hK hc l r hg s hs t ht hls hst htr u hu
    refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
    · obtain ⟨l', r', hg', k1, k2, -⟩ := h1 u (hK hu) t (hK ht) (by linarith) (hc u hu t ht)
      exact (hg.not_mem hg').1 ⟨by linarith, by linarith⟩
    · obtain ⟨l', r', hg', k1, k2, -⟩ := h1 s (hK hs) u (hK hu) (by linarith) (hc s hs u hu)
      exact (hg.not_mem hg').2 ⟨by linarith, by linarith⟩
  constructor
  · intro H
    obtain ⟨s, hs, t, ht, hst⟩ := H.nondeg.exists_lt
    obtain ⟨l, r, hg, k1, k2, k3⟩ := h1 s (H.sub hs) t (H.sub ht) hst (H.const s hs t ht)
    refine ⟨l, r, hg, k3, (H.maximal _ k3 ordConnected_Icc (fun u hu v hv => ?_) (key J H.sub H.const l r hg s hs t ht k1 hst k2)).symm⟩
    rw [h2 l r hg k3 u hu, h2 l r hg k3 v hv]
  · rintro ⟨l, r, hg, k3, rfl⟩
    have hl := left_mem_Icc.2 hg.lt.le
    have hr := right_mem_Icc.2 hg.lt.le
    exact ⟨k3, ordConnected_Icc, ⟨l, hl, r, hr, hg.lt.ne⟩, fun u hu v hv => by rw [h2 l r hg k3 u hu, h2 l r hg k3 v hv],
      fun J' hJ' _ hc hsub => (key J' hJ' hc l r hg l (hsub hl) r (hsub hr) le_rfl hg.lt le_rfl).antisymm hsub⟩

/-! ## The component of the root -/

theorem isClosed_future {c : Contour} (hc : ContourFacts c) (t : ℝ) : IsClosed (future c t) := by
  rw [hc.future_regular t]; exact isClosed_closure

theorem rootComp_mono (c : Contour) (a : ℝ) {s t : ℝ} (hst : s ≤ t) : rootComp c a s ⊆ rootComp c a t :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Ici_subset_Ici.2 (by linarith))))

/-- The root is not visited later. -/
theorem root_mem {c : Contour} {a : ℝ} (h1 : c.η ⁻¹' {c.η a} = {a}) {t : ℝ} (ht : 0 < t) : c.η a ∈ (future c (a + t))ᶜ := by
  rintro ⟨u, hu, he⟩
  have h2 : u ∈ c.η ⁻¹' {c.η a} := he
  rw [h1] at h2
  have h3 : a + t ≤ u := hu
  rw [mem_singleton_iff.1 h2] at h3
  linarith

/-- **`U` is constant while the curve fills `O`**: the curve is in the open set `O` only at the times of `(a + s, a + d)`, on `[a + s, a + d]` it is
in the closure of `O`, and all boundary points of `O` are visited from `a + d` on. -/
theorem rootComp_const {c : Contour} {a s d : ℝ} (h1 : c.η ⁻¹' {c.η a} = {a}) (hs : 0 < s) (hsd : s ≤ d) {O : Set Sph} (hO : IsOpen O)
    (hin : pt (c.η a) ∉ O) (hcl : ∀ u ∈ Icc s d, pt (c.η (a + u)) ∈ closure O)
    (hfr : ∀ y ∈ frontier O, ∃ u, d ≤ u ∧ pt (c.η (a + u)) = y) : rootComp c a s = rootComp c a d := by
  refine (rootComp_mono c a hsd).antisymm ?_
  have hd : c.η a ∈ rootComp c a d := mem_connectedComponentIn (root_mem h1 (hs.trans_le hsd))
  have hsub : rootComp c a d ⊆ (future c (a + d))ᶜ := connectedComponentIn_subset _ _
  have hpre : IsPreconnected (pt '' rootComp c a d) :=
    isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
  have hdis : ∀ y ∈ pt '' rootComp c a d, y ∉ frontier O := by
    rintro _ ⟨z, hz, rfl⟩ hf
    obtain ⟨u, hu, he⟩ := hfr _ hf
    exact hsub hz ⟨a + u, by rw [mem_Ici]; linarith, OnePoint.coe_injective he⟩
  have hout : pt '' rootComp c a d ⊆ (closure O)ᶜ := by
    refine hpre.subset_right_of_subset_union hO isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun z hz => ?_) ⟨_, mem_image_of_mem _ hd, fun hc => hdis _ (mem_image_of_mem _ hd) ?_⟩
    · by_cases hz' : z ∈ O
      · exact Or.inl hz'
      · refine Or.inr fun hzc => hdis z hz ?_
        rw [hO.frontier_eq]; exact ⟨hzc, hz'⟩
    · rw [hO.frontier_eq]; exact ⟨hc, hin⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hd fun z hz => ?_
  rintro ⟨v, hv, rfl⟩
  have hv : a + s ≤ v := hv
  rcases le_or_gt (a + d) v with h | h
  · exact hsub hz ⟨v, h, rfl⟩
  · have := hcl (v - a) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel] at this
    exact hout (mem_image_of_mem _ hz) this

/-! ## No ancestor-free time inside a flat -/

/-- What is used of 22.C1 for the past at `r`, with the first clause on the beads. -/
def PastGap (c : Contour) (Z : ℝ → ℝ × ℝ) (r : ℝ) : Prop :=
  ∀ V, IsComp (openPast c r) V → BddAbove (pastTimes c r V) ∧
    IsGap (simMin (fun u : ℝ≥0 => Z (r + Side.left.sign * u) - Z r)) (sInf (pastTimes c r V)) (sSup (pastTimes c r V))

/-- **If `U` has the same value at `s < t`, each time between them has a weak ancestor.** The component `U_q`, `q` a rational cut a little later, is a
bead of the past at `q`; the last time at which it is visited is before `s`, after the root, and is a simultaneous minimum up to `q`. -/
theorem weakAnc_of_const {c : Contour} (hcont : Continuous c.η) (hc : ContourFacts c) {Z : ℝ → ℝ × ℝ} (H : ∀ r : ℚ, PastGap c Z r) {a : ℝ}
    (h1 : c.η ⁻¹' {c.η a} = {a}) {s t : ℝ} (hs : 0 < s) (hU : rootComp c a s = rootComp c a t) {g : ℝ≥0} (hsg : s < g) (hgt : (g : ℝ) < t) :
    ∃ v, IsWeakAnc (Sk25.incrZ Z a) v g := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a + g < a + t by linarith)
  have hsq : s < q - a := by linarith
  have haq : a < q := by linarith
  obtain ⟨V, hV, haV, hin⟩ := mem_traversal hcont hc haq h1 (fun V hV => (H q V hV).1) (u := ⟨q - a, by linarith⟩) rfl
  obtain ⟨-, hgap⟩ := H q V hV
  set m := sInf (pastTimes c q V) with hm
  have hm1 : (m : ℝ) < q - a := hin.1
  -- the bead is not visited from `s` on
  have hUq : rootComp c a (q - a) = rootComp c a s :=
    ((rootComp_mono c a (by linarith : q - a ≤ t)).trans hU.symm.subset).antisymm (rootComp_mono c a hsq.le)
  have hVo : V ⊆ openPast c q := by obtain ⟨y, -, rfl⟩ := hV; exact connectedComponentIn_subset _ _
  have hVc : IsPreconnected V := by obtain ⟨y, -, rfl⟩ := hV; exact isPreconnected_connectedComponentIn
  have hpre : IsPreconnected (pt ⁻¹' V) := by
    refine hVc.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap fun y hy => ?_
    obtain ⟨z, -, e⟩ := hVo hy
    exact ⟨z, e⟩
  have hVU : pt ⁻¹' V ⊆ rootComp c a s := by
    rw [← hUq]
    refine hpre.subset_connectedComponentIn haV fun z hz => ?_
    rintro ⟨u, hu, rfl⟩
    exact notMem_openPast hc (by have : a + (q - a) ≤ u := hu; linarith) (hVo hz)
  have hm2 : q - a - s ≤ m := by
    have hne : (pastTimes c q V).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := hgap.lt
      simp [h] at this
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨v, hv, hvm⟩ := exists_lt_of_csInf_lt hne (show m < m + ⟨ε, hε.le⟩ from lt_add_of_pos_right _ hε)
    have h2 : c.η (q + Side.left.sign * v) ∈ rootComp c a s := hVU hv
    have h3 : (v : ℝ) < m + ε := hvm
    have h4 : ¬ a + s ≤ q + Side.left.sign * v := fun h5 => connectedComponentIn_subset _ _ h2 ⟨_, h5, rfl⟩
    have h5 : Side.left.sign * (v : ℝ) = -v := by simp [Side.sign]
    rw [h5] at h4
    linarith
  -- the last visit is the weak ancestor
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = q - m - a := ⟨⟨q - m - a, by linarith⟩, rfl⟩
  refine ⟨v, NNReal.coe_lt_coe.1 (by linarith), fun r hr => ?_⟩
  have r1 : (v : ℝ) ≤ r := NNReal.coe_le_coe.2 hr.1
  have r2 : (r : ℝ) ≤ g := NNReal.coe_le_coe.2 hr.2
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ) = q - (a + r) := ⟨⟨q - (a + r), by linarith⟩, rfl⟩
  have := hgap.left w (NNReal.coe_le_coe.1 (by linarith))
  have e1 : (q : ℝ) + Side.left.sign * (m : ℝ) = q - m := by simp [Side.sign, sub_eq_add_neg]
  have e2 : (q : ℝ) + Side.left.sign * (w : ℝ) = a + r := by rw [hw]; simp [Side.sign]
  have e3 : a + (v : ℝ) = q - m := by rw [hv]; ring
  simp only [e1, e2, Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right] at this
  simpa only [Sk25.incrZ, e3, Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right] using this

end MoT.S25LK
