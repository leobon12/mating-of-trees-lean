import MoT.S27F6G

/-!
# Piece 27.F6, part H: the filled forest is proper; the continuity test (deterministic)

The stage `{b ≤ n}` of the filled forest is compact: an ultrafilter on it lives on the contour, or on one closed disk, or leaves every closed disk,
and then `shrink` applies. The same three cases prove the continuity test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27F6

open MoT.Lev MoT.For MoT.Sec27

variable {γ : ℝ} {s : Side} {F : Forest γ s}

/-! ## The points of the filled forest -/

theorem origin_eq (H : Reg F) : origin = contourPt γ bare F 0 := by
  have h1 : lineCoord F.path 0 = 0 := by rw [lineCoord, inf_self, H.path.zero, neg_zero]
  have h2 : F.vec 0 = fun _ => pole := funext fun r => by
    show F.onCircle r _ = pole
    unfold Forest.onCircle
    split_ifs with hr
    · rw [height_before (jump_pos_time hr), bdryPt_eq]
      cases s
      · show bp _ (jump F.path r - 0) = pole
        rw [sub_zero]; exact (H.disk r hr).bp_end
      · exact bp_zero
    · rfl
  rw [contourPt_eq, h1, h2]
  unfold origin
  congr 2
  funext e
  by_cases h : e = s
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem filled_eq (H : Reg F) : filled F = range (contourPt γ bare F) ∪ ⋃ v ∈ jumps F.path, closedDisk F v := by
  apply Subset.antisymm
  · rintro p (rfl | ((⟨i, z, hi, -⟩ | ⟨S, hS, -⟩) | ⟨e, G, t, hG, rfl⟩) | ⟨e, G, v, z, hG, hv, hz, rfl⟩)
    · exact Or.inl ⟨0, (origin_eq H).symm⟩
    · exact absurd hi (by simp [bare])
    · obtain ⟨i, hi, -⟩ := hS.2
      exact absurd hi (by simp [bare])
    · by_cases h : e = s
      · subst h
        have : F = G := by simpa [only] using hG
        subst this; exact Or.inl (mem_range_self _)
      · simp [only, noForest, Function.update_of_ne h] at hG
    · by_cases h : e = s
      · subst h
        have : F = G := by simpa [only] using hG
        subst this
        exact Or.inr (mem_iUnion₂.2 ⟨v, hv, mem_image_of_mem _ (subset_closure (mem_image_of_mem _ hz))⟩)
      · simp [only, noForest, Function.update_of_ne h] at hG
  · have hc : range (contourPt γ bare F) ⊆ filled F := by
      rintro _ ⟨t, rfl⟩
      exact Or.inr (Or.inl (Or.inr ⟨s, F, t, by simp [only], rfl⟩))
    refine union_subset hc (iUnion₂_subset fun v hv => ?_)
    rintro _ ⟨w, hw, rfl⟩
    rcases closure_cases hw with h | ⟨z, hz, rfl⟩
    · rw [← onCircle_image H hv] at h
      obtain ⟨u, hu, rfl⟩ := h
      exact hc ⟨_, (diskPt_circle H hv hu).symm⟩
    · exact Or.inr (Or.inr ⟨s, F, v, z, by simp [only], hv, hz, rfl⟩)

/-! ## Three cases for an ultrafilter -/

theorem stage_compact (H : Reg F) (n : ℝ) : IsCompact (contourPt γ bare F '' {t | lineCoord F.path t ≤ n}) :=
  (compact_stage H.path n).image (contourPt_cont H)

/-- An ultrafilter on a stage of the filled forest lives on the contour, or on one disk, or converges to a contour point `y` to which the
roots `v p` of its disks converge. -/
theorem three_cases (H : Reg F) (n : ℝ) (𝒰 : Ultrafilter Pos) (h1 : ∀ᶠ p in (𝒰 : Filter Pos), p ∈ filled F) (h2 : ∀ᶠ p in (𝒰 : Filter Pos), p.1 ≤ n) :
    contourPt γ bare F '' {t | lineCoord F.path t ≤ n} ∈ 𝒰 ∨ (∃ v ∈ jumps F.path, lineCoord F.path v ≤ n ∧ closedDisk F v ∈ 𝒰) ∨
      ∃ v : Pos → ℝ≥0, (∀ᶠ p in (𝒰 : Filter Pos), v p ∈ jumps F.path ∧ lineCoord F.path (v p) ≤ n ∧ p ∈ closedDisk F (v p)) ∧
        (∀ r, ∀ᶠ p in (𝒰 : Filter Pos), v p ≠ r) ∧ ∃ y ∈ contourPt γ bare F '' {t | lineCoord F.path t ≤ n},
          Tendsto (fun p => contourPt γ bare F (v p)) 𝒰 (𝓝 y) ∧ (𝒰 : Filter Pos) ≤ 𝓝 y := by
  by_cases hA : contourPt γ bare F '' {t | lineCoord F.path t ≤ n} ∈ 𝒰
  · exact Or.inl hA
  by_cases hB : ∃ v ∈ jumps F.path, lineCoord F.path v ≤ n ∧ closedDisk F v ∈ 𝒰
  · exact Or.inr (Or.inl hB)
  right; right
  let v : Pos → ℝ≥0 := fun p => if h : ∃ v ∈ jumps F.path, p ∈ closedDisk F v then h.choose else 0
  have hv : ∀ᶠ p in (𝒰 : Filter Pos), v p ∈ jumps F.path ∧ lineCoord F.path (v p) ≤ n ∧ p ∈ closedDisk F (v p) := by
    filter_upwards [h1, h2, Ultrafilter.compl_mem_iff_notMem.2 hA] with p p1 p2 p3
    rw [filled_eq H] at p1
    rcases p1 with ⟨t, rfl⟩ | p1
    · exact absurd ⟨t, by rwa [contourPt_fst] at p2, rfl⟩ p3
    · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 p1
      have hex : ∃ v ∈ jumps F.path, p ∈ closedDisk F v := ⟨q, hq, hpq⟩
      have he : v p = hex.choose := dite_eq_left hex
      rw [he]
      exact ⟨hex.choose_spec.1, by rw [← disk_fst hex.choose_spec.2]; exact p2, hex.choose_spec.2⟩
  have hne : ∀ r, ∀ᶠ p in (𝒰 : Filter Pos), v p ≠ r := fun r => by
    by_contra h
    have h3 : ∀ᶠ p in (𝒰 : Filter Pos), v p = r := not_not.1 fun h' => h (Ultrafilter.eventually_not.2 h')
    obtain ⟨p, hp, rfl⟩ := (hv.and h3).exists
    refine hB ⟨_, hp.1, hp.2.1, ?_⟩
    filter_upwards [hv, h3] with q hq hq'
    rw [← hq']; exact hq.2.2
  obtain ⟨y, hy, hy'⟩ := (stage_compact H n).ultrafilter_le_nhds (𝒰.map fun p => contourPt γ bare F (v p)) (by
    rw [le_principal_iff]
    exact hv.mono fun p hp => ⟨v p, hp.2.1, rfl⟩)
  have h4 : Tendsto (fun p => contourPt γ bare F (v p)) 𝒰 (𝓝 y) := hy'
  exact ⟨v, hv, hne, y, hy, h4, shrink F (w := id) hne (hv.mono fun p hp => hp.2.2) h4⟩

theorem filled_stage (H : Reg F) (n : ℝ) : IsCompact {p | p ∈ filled F ∧ p.1 ≤ n} := by
  have h0 : contourPt γ bare F '' {t | lineCoord F.path t ≤ n} ⊆ {p | p ∈ filled F ∧ p.1 ≤ n} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨by rw [filled_eq H]; exact Or.inl (mem_range_self _), by rw [contourPt_fst]; exact ht⟩
  refine isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 h𝒰 => ?_
  rw [le_principal_iff] at h𝒰
  rcases three_cases H n 𝒰 (Filter.mem_of_superset h𝒰 fun _ h => h.1) (Filter.mem_of_superset h𝒰 fun _ h => h.2) with h | ⟨v, hv, hn, h⟩ | ⟨v, -, -, y, hy, -, h⟩
  · obtain ⟨y, hy, hy'⟩ := (stage_compact H n).ultrafilter_le_nhds 𝒰 (le_principal_iff.2 h)
    exact ⟨y, h0 hy, hy'⟩
  · obtain ⟨y, hy, hy'⟩ := (closedDisk_compact F v).ultrafilter_le_nhds 𝒰 (le_principal_iff.2 h)
    exact ⟨y, ⟨by rw [filled_eq H]; exact Or.inr (mem_iUnion₂.2 ⟨v, hv, hy⟩), by rw [disk_fst hy]; exact hn⟩, hy'⟩
  · exact ⟨y, h0 hy, h⟩

/-- A set all of whose stages are closed is closed. -/
theorem closed_of_stage {A : Set Pos} (h : ∀ n : ℝ, IsClosed {p | p ∈ A ∧ p.1 ≤ n}) : IsClosed A := by
  refine isClosed_iff_ultrafilter.2 fun p 𝒰 h𝒰 hA => ?_
  have h1 : ∀ᶠ q : Pos in 𝒰, q.1 ≤ p.1 + 1 :=
    ((continuous_fst.tendsto p).mono_left h𝒰).eventually (ge_mem_nhds (lt_add_one p.1))
  exact ((isClosed_iff_ultrafilter.1 (h (p.1 + 1))) p 𝒰 h𝒰 (Filter.inter_mem hA h1)).1

theorem filled_closed (H : Reg F) : IsClosed (filled F) := closed_of_stage fun n => (filled_stage H n).isClosed

/-! ## The looptree in the filled forest -/

theorem embeds (H : Reg F) : ∃ e : Looptree F.path → Pos, IsClosedEmbedding e ∧ ∀ t : ℝ≥0, e (contour F.path t) = contourPt γ bare F t := by
  let g : Looptree F.path → ℝ≥0 := Function.surjInv contour_surj
  have hg : ∀ z, contour F.path (g z) = z := Function.surjInv_eq contour_surj
  let e : Looptree F.path → Pos := fun z => contourPt γ bare F (g z)
  have he : ∀ t : ℝ≥0, e (contour F.path t) = contourPt γ bare F t := fun t => (contourPt_inj H).2 (hg _)
  have hc : Continuous e := continuous_iff_continuousAt.2 fun z => by
    refine tendsto_contourPt H (𝓕 := 𝓝 z) (f := g) (t := g z) ?_
    simp only [hg]; exact tendsto_id
  have hi : Function.Injective e := fun z z' h => by rw [← hg z, ← hg z']; exact (contourPt_inj H).1 h
  refine ⟨e, .of_continuous_injective_isClosedMap hc hi fun S hS => closed_of_stage fun n => ?_, he⟩
  have h1 : {p | p ∈ e '' S ∧ p.1 ≤ n} = contourPt γ bare F '' ({t | lineCoord F.path t ≤ n} ∩ contour F.path ⁻¹' S) := by
    ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨g z, ⟨by rwa [contourPt_fst] at h, by rw [mem_preimage, hg]; exact hz⟩, rfl⟩
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨_, h2, he t⟩, by rw [contourPt_fst]; exact h1⟩
  rw [h1]
  exact (((compact_stage H.path n).inter_right (hS.preimage (contour_continuous H.path))).image (contourPt_cont H)).isClosed

theorem range_closed (H : Reg F) : IsClosed (range (contourPt γ bare F)) := by
  obtain ⟨e, he, h⟩ := embeds H
  have : range (contourPt γ bare F) = range e := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, h t⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := contour_surj z
      exact ⟨t, (h t).symm⟩
  rw [this]; exact he.isClosed_range

/-! ## The continuity test -/

theorem test (H : Reg F) {E : Type*} [MetricSpace E] {f : Pos → E} (h1 : ContinuousOn f (range (contourPt γ bare F)))
    (h2 : ∀ v ∈ jumps F.path, ContinuousOn f (closedDisk F v))
    (h3 : ∀ n ε : ℝ, 0 < ε → {v | v ∈ jumps F.path ∧ lineCoord F.path v ≤ n ∧ ENNReal.ofReal ε < Metric.ediam (f '' closedDisk F v)}.Finite) :
    ContinuousOn f (filled F) := by
  intro p hp
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
  have hp' : (𝒰 : Filter Pos) ≤ 𝓝 p := h𝒰.trans nhdsWithin_le_nhds
  have hF : filled F ∈ 𝒰 := h𝒰 self_mem_nhdsWithin
  have hn : ∀ᶠ q : Pos in 𝒰, q.1 ≤ p.1 + 1 := ((continuous_fst.tendsto p).mono_left hp').eventually (ge_mem_nhds (lt_add_one p.1))
  have on_closed : ∀ {A : Set Pos}, IsClosed A → A ∈ 𝒰 → ContinuousOn f A → Tendsto f 𝒰 (𝓝 (f p)) := fun {A} hA hm hc =>
    (hc p (isClosed_iff_ultrafilter.1 hA p 𝒰 hp' hm)).mono_left (_root_.le_inf hp' (le_principal_iff.2 hm))
  rcases three_cases H (p.1 + 1) 𝒰 hF hn with h | ⟨v, hv, -, h⟩ | ⟨v, hv, hne, y, hy, hyv, h⟩
  · exact on_closed (range_closed H) (Filter.mem_of_superset h (image_subset_range _ _)) h1
  · exact on_closed (closedDisk_compact F v).isClosed h (h2 v hv)
  · obtain rfl : p = y := tendsto_nhds_unique (f := id) (l := (𝒰 : Filter Pos)) hp' h
    have hyr : p ∈ range (contourPt γ bare F) := image_subset_range _ _ hy
    have h4 : Tendsto (fun q => f (contourPt γ bare F (v q))) 𝒰 (𝓝 (f p)) :=
      (h1 p hyr).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hyv, Eventually.of_forall fun _ => mem_range_self _⟩)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h5 : ∀ᶠ q in (𝒰 : Filter Pos), v q ∉ {v | v ∈ jumps F.path ∧ lineCoord F.path v ≤ p.1 + 1 ∧
        ENNReal.ofReal (ε / 2) < Metric.ediam (f '' closedDisk F v)} := by
      have := (eventually_all_finite (h3 (p.1 + 1) (ε / 2) (half_pos hε))).2 fun r _ => hne r
      exact this.mono fun q hq hm => hq _ hm rfl
    filter_upwards [hv, h5, Metric.tendsto_nhds.1 h4 (ε / 2) (half_pos hε)] with q q1 q2 q3
    have q4 : Metric.ediam (f '' closedDisk F (v q)) ≤ ENNReal.ofReal (ε / 2) := not_lt.1 fun h => q2 ⟨q1.1, q1.2.1, h⟩
    have q5 := (Metric.edist_le_ediam_of_mem (mem_image_of_mem f q1.2.2) (mem_image_of_mem f (root_mem H q1.1))).trans q4
    rw [edist_dist] at q5
    have q6 := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).1 q5
    linarith [dist_triangle (f q) (f (contourPt γ bare F (v q))) (f p)]

end MoT.S27F6
