import MoT.S25FL9A
import MoT.SkBDef

/-!
# 27.U1, part A: the bead of the past inside one component (deterministic)

`41-unforest` 106-163. `c` is a curve with the facts of 17.N17.1 whose single visits are dense, and `O` an open set of the sphere which the curve
meets only at times of `(a,b)`, at a dense set of them, and whose boundary points are visited at or after `b` (25.Fl4). Then `O` is the interior of
`c [a,b]` (`region_eq`). If the past at `q < b` is read by its records as in 22.C1 and no time of `[s,t]` is a simultaneous minimum up to `q`,
then one bead `E` of the past contains `[s,t]` in its open traversal interval (`exists_bead`), `E ⊆ O`, and `E` is a component of `O` without
the curve on `[q,b]` (`bead_in`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UA

open MoT.Sfc MoT.Lev MoT.S25FL9

/-- `O` is filled by the curve in the time interval `(a,b)`. -/
structure Filled (c : Contour) (a b : ℝ) (O : Region) : Prop where
  isOpen : IsOpen O
  finite : pole ∉ O
  inside : ∀ t, pt (c.η t) ∈ O → t ∈ Ioo a b
  dense : ∀ t ∈ Icc a b, pt (c.η t) ∈ closure O
  front : ∀ y ∈ frontier O, ∃ r, b ≤ r ∧ pt (c.η r) = y

variable {c : Contour} {a b : ℝ} {O : Region}

/-- The set `O` is the interior of the image of the interval. -/
theorem region_eq (hcont : Continuous c.η) (hsurj : Function.Surjective c.η)
    (hs : ∀ s t, s < t → ∃ w ∈ Ioo s t, c.η ⁻¹' {c.η w} = {w}) (H : Filled c a b O) : onSphere (win (c.interval a b)) = O := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ interior (c.interval a b) := hz
    by_contra hO
    obtain ⟨t, ht, rfl⟩ := interior_subset hz'
    obtain ⟨r, hr, he⟩ := H.front _ (by rw [H.isOpen.frontier_eq]; exact ⟨H.dense t ht, hO⟩)
    have he : c.η r = c.η t := OnePoint.coe_injective he
    have hn : c.η ⁻¹' interior (c.interval a b) ∈ 𝓝 r :=
      (isOpen_interior.preimage hcont).mem_nhds (show c.η r ∈ _ from he ▸ hz')
    obtain ⟨l, hl, hsub⟩ := exists_Ico_subset_of_mem_nhds hn ⟨r + 1, by simp⟩
    obtain ⟨w, hw, hw1⟩ := hs r l hl
    obtain ⟨v, hv, hve⟩ := interior_subset (hsub ⟨hw.1.le, hw.2⟩)
    have : v ∈ c.η ⁻¹' {c.η w} := hve
    rw [hw1, mem_singleton_iff] at this
    linarith [hv.2, hw.1]
  · induction y using OnePoint.rec with
    | infty => exact absurd hy H.finite
    | coe z =>
      refine ⟨z, ?_, rfl⟩
      refine interior_maximal (s := c.interval a b) (t := pt ⁻¹' O) (fun w hw => ?_) (H.isOpen.preimage OnePoint.continuous_coe) hy
      obtain ⟨t, rfl⟩ := hsurj w
      exact ⟨t, Ioo_subset_Icc_self (H.inside t hw), rfl⟩

/-- A point which is not visited from `q` on is in the interior of the past. -/
theorem mem_openPast' (hc : ContourFacts c) {q : ℝ} {z : ℂ} (h : z ∉ future c q) : pt z ∈ openPast c q := by
  have hcl : IsClosed (future c q) := by rw [hc.future_regular q]; exact isClosed_closure
  have hsub : (future c q)ᶜ ⊆ past c q := fun w hw => by
    have : w ∈ past c q ∪ future c q := by rw [hc.cover q]; trivial
    exact this.resolve_right hw
  exact ⟨z, interior_maximal hsub hcl.isOpen_compl h, rfl⟩

/-- **The bead of the past at `q` over `[s,t]`.** -/
theorem exists_bead (hcont : Continuous c.η) (hc : ContourFacts c) (hs : ∀ s t, s < t → ∃ w ∈ Ioo s t, c.η ⁻¹' {c.η w} = {w})
    {Z : ℝ → ℝ × ℝ} {q : ℝ} (H : PastRead c Z q) {s t : ℝ} (hst : s ≤ t) (htq : t < q)
    (hno : ∀ p ∈ Icc s t, ¬ ∀ p' ∈ Icc p q, (Z p).1 ≤ (Z p').1 ∧ (Z p).2 ≤ (Z p').2) :
    ∃ E, IsComp (openPast c q) E ∧ (∀ u ∈ Icc s t, q - u ∈ interior (SkB.beadTimes c q .left E)) ∧
      ∀ u ∈ Icc s t, c.η ⁻¹' {c.η u} = {u} → pt (c.η u) ∈ E := by
  let U : {V : Region // IsComp (openPast c q) V} → Set ℝ≥0 := fun V => Ioo (sInf (pastTimes c q V)) (sSup (pastTimes c q V))
  obtain ⟨u₁, h₁⟩ : ∃ u : ℝ≥0, (u : ℝ) = q - t := ⟨⟨q - t, by linarith⟩, rfl⟩
  obtain ⟨u₂, h₂⟩ : ∃ u : ℝ≥0, (u : ℝ) = q - s := ⟨⟨q - s, by linarith⟩, rfl⟩
  have hle : u₁ ≤ u₂ := by rw [← NNReal.coe_le_coe, h₁, h₂]; linarith
  have hcov : Icc u₁ u₂ ⊆ ⋃ V, U V := by
    intro u hu
    have h1 : q - t ≤ u := h₁ ▸ NNReal.coe_le_coe.2 hu.1
    have h2 : (u : ℝ) ≤ q - s := h₂ ▸ NNReal.coe_le_coe.2 hu.2
    have hn : u ∉ simMin (fun u : ℝ≥0 => Z (q + Side.left.sign * u) - Z q) := by
      intro hm
      refine hno (q - u) ⟨by linarith, by linarith⟩ fun p' hp' => ?_
      obtain ⟨u', hu'⟩ : ∃ u' : ℝ≥0, (u' : ℝ) = q - p' := ⟨⟨q - p', by linarith [hp'.2]⟩, rfl⟩
      have := hm u' (by rw [← NNReal.coe_le_coe, hu']; linarith [hp'.1])
      simpa [Side.sign, ← sub_eq_add_neg, hu'] using this
    rw [H.set, notMem_compl_iff, mem_iUnion₂] at hn
    obtain ⟨V, hV, h⟩ := hn
    exact mem_iUnion.2 ⟨⟨V, hV⟩, h⟩
  obtain ⟨E, hE⟩ := mem_iUnion.1 (hcov (left_mem_Icc.2 hle))
  have hsub : Icc u₁ u₂ ⊆ U E := subset_one (U := U) isPreconnected_Icc (fun _ => isOpen_Ioo)
    (fun i j hij => H.disj i j i.2 j.2 fun h => hij (Subtype.ext h)) hcov (left_mem_Icc.2 hle) hE
  -- a single visit in the open traversal interval is in the bead
  have key : ∀ u : ℝ≥0, u ∈ U E → ∀ w, (u : ℝ) = q - w → w < q → c.η ⁻¹' {c.η w} = {w} → pt (c.η w) ∈ E.1 := by
    intro u hu w huw hwq hw
    obtain ⟨V', hV', hwV', hu'⟩ := mem_traversal hcont hc hwq hw H.bdd huw
    have : E.1 = V' := by
      by_contra hne
      exact disjoint_left.1 (H.disj E.1 V' E.2 hV' hne) hu hu'
    exact this ▸ hwV'
  refine ⟨E.1, E.2, fun u hu => ?_, fun u hu hu1 => ?_⟩
  · set l := sInf (pastTimes c q E.1)
    set d := sSup (pastTimes c q E.1)
    refine interior_maximal (t := Ioo (l : ℝ) d) (fun v hv => ?_) isOpen_Ioo ?_
    · refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have h1 : max (q - d) (q - v - ε) < q - v := max_lt (by linarith [hv.2]) (by linarith)
      obtain ⟨w, hw, hw1⟩ := hs _ _ h1
      have hw2 := (le_max_left _ _).trans_lt hw.1
      have hw3 := (le_max_right _ _).trans_lt hw.1
      have hl : (0 : ℝ) ≤ l := l.2
      have hwq : w < q := by linarith [hw.2, hv.1]
      obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ) = q - w := ⟨⟨q - w, by linarith⟩, rfl⟩
      refine ⟨q - w, ?_, ?_⟩
      · show pt (c.η (q + Side.left.sign * (q - w))) ∈ E.1
        rw [show q + Side.left.sign * (q - w) = w by simp [Side.sign]]
        exact key m ⟨by rw [← NNReal.coe_lt_coe, hm]; linarith [hw.2, hv.1], by rw [← NNReal.coe_lt_coe, hm]; linarith⟩ w hm hwq hw1
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.2]
    · obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ) = q - u := ⟨⟨q - u, by linarith [hu.2]⟩, rfl⟩
      have := hsub (show m ∈ Icc u₁ u₂ from
        ⟨by rw [← NNReal.coe_le_coe, hm, h₁]; linarith [hu.2], by rw [← NNReal.coe_le_coe, hm, h₂]; linarith [hu.1]⟩)
      rw [← hm]
      exact ⟨NNReal.coe_lt_coe.2 this.1, NNReal.coe_lt_coe.2 this.2⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ) = q - u := ⟨⟨q - u, by linarith [hu.2]⟩, rfl⟩
    exact key m (hsub ⟨by rw [← NNReal.coe_le_coe, hm, h₁]; linarith [hu.2], by rw [← NNReal.coe_le_coe, hm, h₂]; linarith [hu.1]⟩)
      u hm (by linarith [hu.2]) hu1

/-- **The bead lies in the component**: a bead of the past at `q` which meets `O` is a component of `O` without the curve on `[q,b]`; its
closed traversal interval lies in `[a,q]`. -/
theorem bead_in (hc : ContourFacts c) (H : Filled c a b O) {q : ℝ} (hqb : q < b) {E : Region}
    (hE : IsComp (openPast c q) E) {v : ℝ} (hv : v ∈ Icc a b) (hvE : pt (c.η v) ∈ E) :
    E ⊆ O ∧ IsComp (O \ (fun u => pt (c.η u)) '' Icc q b) E ∧ SkB.beadTimes c q .left E ⊆ Icc 0 (q - a) := by
  have hsub : E ⊆ openPast c q := by obtain ⟨y, -, rfl⟩ := hE; exact connectedComponentIn_subset _ _
  have hpre : IsPreconnected E := by obtain ⟨y, -, rfl⟩ := hE; exact isPreconnected_connectedComponentIn
  have hEo : IsOpen E := by obtain ⟨y, -, rfl⟩ := hE; exact (isOpen_openPast c q).connectedComponentIn
  have hdis : ∀ z ∈ E, z ∉ frontier O := by
    intro z hz hzf
    obtain ⟨u, hu, rfl⟩ := H.front z hzf
    exact notMem_openPast hc (hqb.le.trans hu) (hsub hz)
  obtain ⟨y, hyE, hyO⟩ := mem_closure_iff.1 (H.dense v hv) E hEo hvE
  have hEO : E ⊆ O := by
    refine hpre.subset_left_of_subset_union H.isOpen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) ⟨y, hyE, hyO⟩
    by_cases h : z ∈ O
    · exact Or.inl h
    · refine Or.inr fun hzc => hdis z hz ?_
      rw [H.isOpen.frontier_eq]; exact ⟨hzc, h⟩
  have hEA : E ⊆ O \ (fun u => pt (c.η u)) '' Icc q b := fun z hz => ⟨hEO hz, by
    rintro ⟨u, hu, rfl⟩
    exact notMem_openPast hc hu.1 (hsub hz)⟩
  have hAp : O \ (fun u => pt (c.η u)) '' Icc q b ⊆ openPast c q := by
    rintro z ⟨hz, hzn⟩
    induction z using OnePoint.rec with
    | infty => exact absurd hz H.finite
    | coe z =>
      refine mem_openPast' hc ?_
      rintro ⟨r, hr, rfl⟩
      exact hzn ⟨r, ⟨hr, (H.inside r hz).2.le⟩, rfl⟩
  refine ⟨hEO, ⟨y, hEA hyE, ?_⟩, ?_⟩
  · obtain ⟨x, -, rfl⟩ := hE
    rw [connectedComponentIn_eq hyE] at hEA ⊢
    exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hsub hyE)) hEA)
      (connectedComponentIn_mono y hAp)
  · refine closure_minimal (fun u hu => ?_) isClosed_Icc
    have hu : pt (c.η (q + Side.left.sign * u)) ∈ E := hu
    have e : q + Side.left.sign * u = q - u := by simp [Side.sign, sub_eq_add_neg]
    rw [e] at hu
    have h1 := H.inside _ (hEO hu)
    have h2 : q - u < q := not_le.1 fun h => notMem_openPast hc h (hsub hu)
    exact ⟨by linarith, by linarith [h1.1]⟩

end MoT.S27UA
