import MoT.S29N0B
import MoT.ZipDisk

/-!
# Piece 29.N0, part C: the times of disconnection
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S29N0

variable {a : Stage} {c : Curve} {V : Set ℂ}

theorem comp_conn {A U : Set ℂ} (hU : IsComp A U) : IsPreconnected U := by
  obtain ⟨z, -, rfl⟩ := hU; exact isPreconnected_connectedComponentIn

theorem comp_sub {A U : Set ℂ} (hU : IsComp A U) : U ⊆ A := by
  obtain ⟨z, -, rfl⟩ := hU; exact connectedComponentIn_subset _ _

theorem comp_nonempty {A U : Set ℂ} (hU : IsComp A U) : U.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hU; exact ⟨z, mem_connectedComponentIn hz⟩

theorem off_all (a : Stage) (t : ℝ≥0) : IGBlueprint.H \ range a.η ⊆ IGBlueprint.H \ a.track t :=
  sdiff_subset_sdiff_right (image_subset_range _ _)

/-- A component of the complement of the whole chord which meets `D_t` lies in it. -/
theorem in_rest (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V) {t : ℝ≥0} {z : ℂ} (hz : z ∈ V) (hz' : z ∈ rest a t) :
    V ⊆ rest a t := conn_subset h (comp_conn hV) ((comp_sub hV).trans (off_all a t)) hz hz'

theorem closed_off (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V) {t : ℝ≥0} (hn : ¬ V ⊆ rest a t) :
    IsComp (IGBlueprint.H \ a.track t) V ∧ Disjoint V (rest a t) := by
  refine ⟨?_, disjoint_left.2 fun z hz hz' => hn (in_rest h hV hz hz')⟩
  obtain ⟨z, hz, rfl⟩ := hV
  have hz1 := off_all a t hz
  refine ⟨z, hz1, Subset.antisymm (connectedComponentIn_mono z (off_all a t)) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz1) fun w hw => ?_
  have hw1 := connectedComponentIn_subset _ _ hw
  refine ⟨hw1.1, ?_⟩
  rintro ⟨s, rfl⟩
  rcases le_total s t with hst | hst
  · exact hw1.2 ⟨s, ⟨zero_le, hst⟩, rfl⟩
  · rcases closure_rest h (after_closure h hst) hw1.1 with h1 | h1
    · refine hn (in_rest h ⟨z, hz, rfl⟩ (mem_connectedComponentIn hz) ?_)
      exact conn_subset h isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hw h1 (mem_connectedComponentIn hz1)
    · exact hw1.2 h1

theorem not_both (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V) {t : ℝ≥0} (h1 : V ⊆ rest a t) :
    ¬ IsComp (IGBlueprint.H \ a.track t) V := by
  intro h2
  obtain ⟨v, -, hv⟩ := visit h (lt_add_one t)
  obtain ⟨z, hz⟩ := comp_nonempty hV
  have h3 : rest a t ⊆ V := by
    obtain ⟨w, hw, rfl⟩ := h2
    rw [connectedComponentIn_eq hz]
    exact (rest_conn h t).subset_connectedComponentIn (h1 hz) (rest_off h t)
  exact (comp_sub hV (h3 hv)).2 ⟨v, rfl⟩

theorem comp_iff_not (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V) (t : ℝ≥0) :
    IsComp (IGBlueprint.H \ a.track t) V ↔ ¬ V ⊆ rest a t :=
  ⟨fun h1 h2 => not_both h hV h2 h1, fun h1 => (closed_off h hV h1).1⟩

/-- Lying in `D_t` lasts a little longer. -/
theorem in_rest_later (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V) {t : ℝ≥0} (h1 : V ⊆ rest a t) :
    ∃ s, t < s ∧ V ⊆ rest a s := by
  obtain ⟨z, hz⟩ := comp_nonempty hV
  have h2 : ¬ QuantumZipper.swallowTime (drv a) z ≤ ENNReal.ofReal t := fun h2 => (h1 hz).2 ⟨(h1 hz).1, h2⟩
  rw [ENNReal.ofReal_coe_nnreal] at h2
  obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 h2)
  refine ⟨s, ENNReal.coe_lt_coe.1 hs1, in_rest h hV hz ⟨(h1 hz).1, fun h3 => ?_⟩⟩
  have h4 := h3.2
  rw [ENNReal.ofReal_coe_nnreal] at h4
  exact absurd hs2 (not_lt.2 h4)

theorem lt_closeCap (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V)
    (hc : ∃ t, IsComp (IGBlueprint.H \ a.track t) V) (t : ℝ≥0) : V ⊆ rest a t ↔ t < Zip.closeCap a V := by
  constructor
  · intro h1
    obtain ⟨s, hs, h2⟩ := in_rest_later h hV h1
    refine hs.trans_le (le_csInf hc fun r hr => ?_)
    by_contra hn
    exact (comp_iff_not h hV r).1 hr (h2.trans (rest_anti h (not_le.1 hn).le))
  · intro h1
    by_contra h2
    have h3 : Zip.closeCap a V ≤ t := csInf_le (OrderBot.bddBelow _) ((comp_iff_not h hV t).2 h2)
    exact absurd h1 (not_lt.2 h3)

theorem closing_all (h : Zip.Drives a c) {V : Set ℂ} (hV : IsComp (IGBlueprint.H \ range a.η) V) :
    (∀ t, (V ⊆ rest a t ∨ IsComp (IGBlueprint.H \ a.track t) V ∧ Disjoint V (rest a t)) ∧
      ¬ (V ⊆ rest a t ∧ IsComp (IGBlueprint.H \ a.track t) V)) ∧
    ((∃ t, IsComp (IGBlueprint.H \ a.track t) V) → ∀ t, V ⊆ rest a t ↔ t < Zip.closeCap a V) ∧
    ∀ t, V ⊆ rest a t → ∃ U ⊆ IGBlueprint.H, IsComp (IGBlueprint.H \ range (tail a t).η) U ∧ a.unzip t '' U = V ∧
      ((∃ s, IsComp (IGBlueprint.H \ a.track s) V) →
        (∃ s, IsComp (IGBlueprint.H \ (tail a t).track s) U) ∧ Zip.closeCap a V = t + Zip.closeCap (tail a t) U) := by
  refine ⟨fun t => ⟨or_iff_not_imp_left.2 fun h1 => closed_off h hV h1, fun h1 => not_both h hV h1.1 h1.2⟩,
    fun hc t => lt_closeCap h hV hc t, fun t ht => ?_⟩
  obtain ⟨U, hU, he⟩ : ∃ U ⊆ IGBlueprint.H, a.unzip t '' U = V := by
    have h1 := ht
    rw [← (conf h t).2.image_eq, subset_image_iff] at h1
    exact h1
  refine ⟨U, hU, (comp_range h t hU).2 (he ▸ hV), he, fun hc => ?_⟩
  have key : ∀ u, IsComp (IGBlueprint.H \ (tail a t).track u) U ↔ IsComp (IGBlueprint.H \ a.track (t + u)) V := fun u => by
    rw [comp_track h t u hU, he]
  have hlt : ∀ s, IsComp (IGBlueprint.H \ a.track s) V → t ≤ s := fun s hs => by
    by_contra hn
    exact (comp_iff_not h hV s).1 hs (ht.trans (rest_anti h (not_le.1 hn).le))
  have hc' : ∃ s, IsComp (IGBlueprint.H \ (tail a t).track s) U := by
    obtain ⟨s, hs⟩ := hc
    exact ⟨s - t, (key _).2 (by rwa [add_tsub_cancel_of_le (hlt s hs)])⟩
  refine ⟨hc', le_antisymm ?_ (le_csInf hc fun s hs => ?_)⟩
  · exact tsub_le_iff_left.1 (le_csInf hc' fun s hs => tsub_le_iff_left.2 (csInf_le (OrderBot.bddBelow _) ((key s).1 hs)))
  · have h1 : Zip.closeCap (tail a t) U ≤ s - t :=
      csInf_le (OrderBot.bddBelow _) ((key _).2 (by rwa [add_tsub_cancel_of_le (hlt s hs)]))
    calc _ ≤ t + (s - t) := by gcongr
      _ = s := add_tsub_cancel_of_le (hlt s hs)

end MoT.S29N0
