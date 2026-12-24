import MoT.Sk26Def
import MoT.Pf.S26_Tr5a

/-!
# 26.Tr5: the suffix minimum in a gap

Text `39-transfer` 235-250.

Let `(a,b)` be a gap with jumping colour `j`. If the coordinate `j` stays at or above its value at `b` on `[s,b]`, take `q` of a countable dense
set in `(s,b)`. Then `b` is a simultaneous running minimum of the path counted from `q`, and the returning coordinate has there the depth
`Z^i_a - Z^i_q < 0`, which is known at `q`, because the opening `a` is known at `q` (2.C4). Such a depth is missed (26.Tr5a).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S26TR5

open MoT.Sfc MoT.Lev MoT.Sk26
open MoT.Pf.S02_C0 MoT.Pf.S02_C4 MoT.Pf.S02_C5

/-- The end of a gap is a simultaneous running minimum from `q ∈ (a,b)`, if both coordinates are on `[q,b]` at least what they are at `b`. -/
lemma mem_simMin_shift {z : ℝ≥0 → ℝ × ℝ} {q b : ℝ≥0} (hqb : q ≤ b) (h1 : ∀ u ∈ Icc q b, (z b).1 ≤ (z u).1)
    (h2 : ∀ u ∈ Icc q b, (z b).2 ≤ (z u).2) : b - q ∈ simMin fun u => z (q + u) - z q := by
  intro v hv
  have hm : q + v ∈ Icc q b := ⟨le_self_add, (add_le_add_right hv q).trans (add_tsub_cancel_of_le hqb).le⟩
  dsimp only
  rw [add_tsub_cancel_of_le hqb]
  exact ⟨sub_le_sub_right (h1 _ hm) _, sub_le_sub_right (h2 _ hm) _⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}

/-- For a fixed time `q`: at no simultaneous running minimum from `q` one coordinate is what it was at the opening of the gap around `q`. -/
lemma opening_missed {W : ℝ≥0 → Ω → ℝ × ℝ} {𝓖 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P)
    (hW𝓖 : IsIncrFilt 𝓖 W P) (hWc : ∀ ω, Continuous fun t => W t ω) (q : ℝ≥0) :
    ∀ᵐ ω ∂P, IsAnc (path W ω) (ancOrigin (path W ω) q) q → ∀ t ∈ simMin (fun u => W (q + u) ω - W q ω),
      (W (q + t) ω).1 ≠ (W (ancOrigin (path W ω) q) ω).1 ∧ (W (q + t) ω).2 ≠ (W (ancOrigin (path W ω) q) ω).2 := by
  obtain ⟨g, hg, hge⟩ := observed_ancOrigin hW hW𝓖 q
  have hprog : IsStronglyProgressive 𝓖 W :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hW𝓖.adapted t).stronglyMeasurable) hWc
  set p : Ω → ℝ × ℝ := fun ω => W (min (g ω) q) ω - W q ω with hp
  have hpm : Measurable[𝓖 q] p := by
    refine Measurable.sub ?_ (hW𝓖.adapted q)
    let : MeasurableSpace Ω := 𝓖 q
    have h1 : Measurable fun ω => ((⟨min (g ω) q, mem_Iic.2 (min_le_right _ _)⟩ : Iic q), ω) :=
      (hg.min measurable_const).subtype_mk.prodMk measurable_id
    exact ((hprog q).measurable).comp h1
  filter_upwards [MoT.Pf.S26_Tr5a.depths_miss hσ hρ hW hW𝓖 q (measurable_fst.comp hpm),
    MoT.Pf.S26_Tr5a.depths_miss hσ hρ hW hW𝓖 q (measurable_snd.comp hpm), hge] with ω h1 h2 hgω hanc t ht
  have e : min (g ω) q = ancOrigin (path W ω) q := by
    rw [← hgω]; exact min_eq_left hanc.1.le
  have hlt := hanc.2 q ⟨hanc.1, le_rfl⟩
  simp only [Function.comp, hp, e, Prod.fst_sub, Prod.snd_sub] at h1 h2
  exact ⟨fun c => (h1 (sub_neg.2 hlt.1) t ht).1 (by rw [c]), fun c => (h2 (sub_neg.2 hlt.2) t ht).2 (by rw [c])⟩

/-- **26.Tr5, the suffix minimum** (`39-transfer` 235-250). Almost surely every gap has a jumping colour `j`; the other coordinate returns; inside
the gap both coordinates are above their values at the opening; after every interior time the coordinate `j` goes below its value at the end. -/
theorem n26_Tr5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ)
    (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ a b, IsGap (ancFree (path Z ω)) a b → ∃ j, IsJumpGap (path Z ω) j a b ∧ coord j.opp (Z b ω) = coord j.opp (Z a ω) ∧
      (∀ i, ∀ s ∈ Ioo a b, coord i (Z a ω) < coord i (Z s ω)) ∧ ∀ s ∈ Ioo a b, ∃ u ∈ Icc s b, coord j (Z u ω) < coord j (Z b ω) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z', 𝓖, hZ', h𝓖, hZZ⟩ := exists_isIncrFilt hσ hρ' hZ
  obtain ⟨W, hW, hW𝓖, hWc, hae⟩ := exists_good_version hZ' h𝓖
  filter_upwards [hZZ, hae, ae_all_iff.2 fun n => opening_missed hσ hρ hW hW𝓖 hWc (TopologicalSpace.denseSeq ℝ≥0 n),
    ae_unbounded_ancFree hσ hW, ae_no_gap_zero hσ hW, ae_gap_increment hσ hρ' hZ] with ω h1 h2 h3 hF h0 hinc a b hgap
  have eZ : path Z ω = path W ω := by
    rw [← h2]; funext t; exact (h1 t).symm
  have e : ∀ t, Z t ω = W t ω := fun t => congrFun eZ t
  have hinc := hinc a b hgap
  have hgap' := hgap
  rw [eZ] at hgap'
  have hz : Continuous (path W ω) := hWc ω
  have ha : 0 < a := by
    refine pos_iff_ne_zero.2 fun h => ?_
    subst h
    exact h0 b hgap'
  have hin : ∀ s ∈ Ioo a b, (Z a ω).1 < (Z s ω).1 ∧ (Z a ω).2 < (Z s ω).2 := by
    intro s hs
    rw [e a, e s]
    exact ((gap_isAnc hz hgap' ha).1 s hs).2 s ⟨hs.1, le_rfl⟩
  -- the end of the gap is no simultaneous minimum from an interior time
  have key : ∀ s ∈ Ioo a b, ¬ ((∀ u ∈ Icc s b, (Z b ω).1 ≤ (Z u ω).1) ∧ ∀ u ∈ Icc s b, (Z b ω).2 ≤ (Z u ω).2) := by
    rintro s hs ⟨m1, m2⟩
    obtain ⟨_, ⟨hy1, hy2⟩, n, rfl⟩ :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty (Ioo s b) isOpen_Ioo (nonempty_Ioo.2 hs.2)
        |>.imp fun y hy => (show y ∈ Ioo s b ∧ y ∈ range (TopologicalSpace.denseSeq ℝ≥0) from hy)
    obtain ⟨horig, -, hanc, -⟩ := gap_facts hz hF hgap' ha ⟨hs.1.trans hy1, hy2⟩
    simp only [e] at m1 m2 hinc
    have hmem := mem_simMin_shift (z := path W ω) hy2.le (fun u hu => m1 u ⟨hy1.le.trans hu.1, hu.2⟩)
      fun u hu => m2 u ⟨hy1.le.trans hu.1, hu.2⟩
    have h4 := h3 n (by rw [horig]; exact hanc) _ hmem
    rw [horig, add_tsub_cancel_of_le hy2.le] at h4
    rcases hinc with h | h
    · exact h4.1 h.1
    · exact h4.2 h.1
  have hall : ∀ i, ∀ s ∈ Ioo a b, coord i (Z a ω) < coord i (Z s ω) := by
    rintro (_ | _) s hs
    · exact (hin s hs).1
    · exact (hin s hs).2
  rcases hinc with ⟨hr, hj⟩ | ⟨hr, hj⟩
  · refine ⟨.right, ⟨hgap, hj⟩, hr, hall, fun s hs => ?_⟩
    by_contra hc
    push Not at hc
    refine key s hs ⟨fun u hu => ?_, hc⟩
    rw [hr]
    rcases hu.2.lt_or_eq with h | h
    · exact (hin u ⟨hs.1.trans_le hu.1, h⟩).1.le
    · rw [h, hr]
  · refine ⟨.left, ⟨hgap, hj⟩, hr, hall, fun s hs => ?_⟩
    by_contra hc
    push Not at hc
    refine key s hs ⟨hc, fun u hu => ?_⟩
    rw [hr]
    rcases hu.2.lt_or_eq with h | h
    · exact (hin u ⟨hs.1.trans_le hu.1, h⟩).2.le
    · rw [h, hr]

end MoT.S26TR5
