import IGBlueprint.S76QuantumData
import MoT.Pf.S17_N1a
import MoT.LevConeDef
import MoT.SfcSides

/-!
# Piece 25.Fl9, part A: two times of the past in one bead (deterministic)

`38-flats` 213-232. `c` is a curve with the facts of 17.N17.1, `r` a cut at which the past is read by its records as in 22.C1. If the times
`w < q < r` have each a single visit and no time of `[w, q]` is a simultaneous minimum of `Z` on the interval up to `r`, then the points at `w` and `q`
lie in one component of the interior of the past at `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL9

open MoT.Sfc MoT.Lev

/-- The outward times at which the past of `c` at `r` is in `V`. -/
def pastTimes (c : Contour) (r : ℝ) (V : Region) : Set ℝ≥0 := {u | pt (c.η (r + Side.left.sign * u)) ∈ V}

/-- The interior of the past, on the sphere. -/
def openPast (c : Contour) (r : ℝ) : Region := onSphere (win (halfImage c r .left))

theorem isOpen_openPast (c : Contour) (r : ℝ) : IsOpen (openPast c r) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior

/-- A point before the cut `r` with a single visit is in the interior of the past. -/
theorem mem_openPast {c : Contour} (hc : ContourFacts c) {q r : ℝ} (hqr : q < r) (h1 : c.η ⁻¹' {c.η q} = {q}) :
    pt (c.η q) ∈ openPast c r := by
  have hcl : IsClosed (future c r) := by rw [hc.future_regular r]; exact isClosed_closure
  have hq : c.η q ∈ (future c r)ᶜ := by
    rintro ⟨u, hu, he⟩
    have : u ∈ c.η ⁻¹' {c.η q} := he
    rw [h1] at this
    exact absurd (mem_singleton_iff.1 this ▸ hu : q ∈ Ici r) (not_le.2 hqr)
  have hsub : (future c r)ᶜ ⊆ past c r := fun z hz => by
    have : z ∈ past c r ∪ future c r := by rw [hc.cover r]; trivial
    exact this.resolve_right hz
  exact ⟨c.η q, interior_maximal hsub hcl.isOpen_compl hq, rfl⟩

/-- The interior of the past at `r` is not visited from `r` on. -/
theorem notMem_openPast {c : Contour} (hc : ContourFacts c) {u r : ℝ} (hru : r ≤ u) : pt (c.η u) ∉ openPast c r := by
  rintro ⟨z, hz, he⟩
  have hz' : z ∈ interior (past c r) := hz
  have e : z = c.η u := OnePoint.coe_injective he
  have hcut : z ∈ cut c r := ⟨interior_subset hz', e ▸ mem_image_of_mem _ hru⟩
  rw [hc.cut_past r] at hcut
  exact hcut.2 hz'

/-- The outward time of a single visit before `r` is inside the traversal interval of the component of its point. -/
theorem mem_traversal {c : Contour} (hcont : Continuous c.η) (hc : ContourFacts c) {q r : ℝ} (hqr : q < r) (h1 : c.η ⁻¹' {c.η q} = {q})
    (hb : ∀ V, IsComp (openPast c r) V → BddAbove (pastTimes c r V)) {u : ℝ≥0} (hu : (u : ℝ) = r - q) :
    ∃ V, IsComp (openPast c r) V ∧ pt (c.η q) ∈ V ∧ u ∈ Ioo (sInf (pastTimes c r V)) (sSup (pastTimes c r V)) := by
  have hq := mem_openPast hc hqr h1
  set V := connectedComponentIn (openPast c r) (pt (c.η q)) with hV
  have hcomp : IsComp (openPast c r) V := ⟨_, hq, rfl⟩
  have hqV : pt (c.η q) ∈ V := mem_connectedComponentIn hq
  have hVo : IsOpen V := (isOpen_openPast c r).connectedComponentIn
  have hSo : IsOpen (pastTimes c r V) := by
    refine hVo.preimage (OnePoint.continuous_coe.comp (hcont.comp ?_))
    fun_prop
  have huS : u ∈ pastTimes c r V := by
    show pt (c.η (r + Side.left.sign * u)) ∈ V
    rwa [hu, show r + Side.left.sign * (r - q) = q by simp [Side.sign]]
  have hu0 : 0 < u := by
    have : (0 : ℝ) < u := by rw [hu]; linarith
    exact_mod_cast this
  refine ⟨V, hcomp, hqV, ?_, ?_⟩
  · obtain ⟨l, hl, hs⟩ := exists_Ioc_subset_of_mem_nhds (hSo.mem_nhds huS) ⟨0, hu0⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between hl
    exact (csInf_le (OrderBot.bddBelow _) (hs ⟨hm1, hm2.le⟩)).trans_lt hm2
  · obtain ⟨l, hl, hs⟩ := exists_Ico_subset_of_mem_nhds (hSo.mem_nhds huS) ⟨u + 1, by simp⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between hl
    exact hm1.trans_le (le_csSup (hb V hcomp) (hs ⟨hm1.le, hm2⟩))

/-- An interval covered by pairwise disjoint open sets lies in one of them. -/
theorem subset_one {ι : Type*} {U : ι → Set ℝ≥0} {J : Set ℝ≥0} (hJ : IsPreconnected J) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hs : J ⊆ ⋃ i, U i) {i : ι} {x : ℝ≥0} (hx : x ∈ J) (hxi : x ∈ U i) : J ⊆ U i := by
  refine hJ.subset_left_of_subset_union (ho i) (isOpen_iUnion fun j => isOpen_iUnion fun _ : j ≠ i => ho j) ?_ ?_ ⟨x, hx, hxi⟩
  · rw [disjoint_iUnion_right]; intro j; rw [disjoint_iUnion_right]; intro hj; exact hd i j hj.symm
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hs hy)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)

/-- What is used of 22.C1 for the past at `r`. -/
structure PastRead (c : Contour) (Z : ℝ → ℝ × ℝ) (r : ℝ) : Prop where
  set : simMin (fun u : ℝ≥0 => Z (r + Side.left.sign * u) - Z r) =
    (⋃ (V : Region) (_ : IsComp (openPast c r) V), Ioo (sInf (pastTimes c r V)) (sSup (pastTimes c r V)))ᶜ
  bdd : ∀ V, IsComp (openPast c r) V → BddAbove (pastTimes c r V)
  disj : ∀ V V', IsComp (openPast c r) V → IsComp (openPast c r) V' → V ≠ V' →
    Disjoint (Ioo (sInf (pastTimes c r V)) (sSup (pastTimes c r V))) (Ioo (sInf (pastTimes c r V')) (sSup (pastTimes c r V')))

/-- **Two single visits without a simultaneous minimum between them lie in one bead of the past.** -/
theorem same_bead {c : Contour} (hcont : Continuous c.η) (hc : ContourFacts c) {Z : ℝ → ℝ × ℝ} {r : ℝ} (H : PastRead c Z r) {w q : ℝ}
    (hwq : w ≤ q) (hqr : q < r) (hw : c.η ⁻¹' {c.η w} = {w}) (hq : c.η ⁻¹' {c.η q} = {q})
    (hno : ∀ p ∈ Icc w q, ¬ ∀ p' ∈ Icc p r, (Z p).1 ≤ (Z p').1 ∧ (Z p).2 ≤ (Z p').2) :
    ∃ E, IsComp (openPast c r) E ∧ pt (c.η w) ∈ E ∧ pt (c.η q) ∈ E := by
  let uq : ℝ≥0 := ⟨r - q, by linarith⟩
  let uw : ℝ≥0 := ⟨r - w, by linarith⟩
  have hle : uq ≤ uw := by show r - q ≤ r - w; linarith
  obtain ⟨V, hV, hqV, huq⟩ := mem_traversal hcont hc hqr hq H.bdd (u := uq) rfl
  obtain ⟨V', hV', hwV', huw⟩ := mem_traversal hcont hc (hwq.trans_lt hqr) hw H.bdd (u := uw) rfl
  let U : {V : Region // IsComp (openPast c r) V} → Set ℝ≥0 := fun V => Ioo (sInf (pastTimes c r V)) (sSup (pastTimes c r V))
  have hcov : Icc uq uw ⊆ ⋃ V, U V := by
    intro u hu
    have h1 : r - q ≤ u := hu.1
    have h2 : (u : ℝ) ≤ r - w := hu.2
    have hn : u ∉ simMin (fun u : ℝ≥0 => Z (r + Side.left.sign * u) - Z r) := by
      intro hm
      refine hno (r - u) ⟨by linarith, by linarith⟩ fun p' hp' => ?_
      obtain ⟨u', hu'⟩ : ∃ u' : ℝ≥0, (u' : ℝ) = r - p' := ⟨⟨r - p', by linarith [hp'.2]⟩, rfl⟩
      have := hm u' (by rw [← NNReal.coe_le_coe, hu']; linarith [hp'.1])
      simpa [Side.sign, ← sub_eq_add_neg, hu'] using this
    rw [H.set, notMem_compl_iff, mem_iUnion₂] at hn
    obtain ⟨V, hV, h⟩ := hn
    exact mem_iUnion.2 ⟨⟨V, hV⟩, h⟩
  have hsub := subset_one (U := U) isPreconnected_Icc (fun _ => isOpen_Ioo)
    (fun i j hij => H.disj i j i.2 j.2 fun h => hij (Subtype.ext h)) hcov (i := ⟨V, hV⟩) (left_mem_Icc.2 hle) huq
  have hVV : V = V' := by
    by_contra hne
    exact disjoint_left.1 (H.disj V V' hV hV' hne) (hsub (right_mem_Icc.2 hle)) huw
  exact ⟨V, hV, hVV ▸ hwV', hqV⟩

end MoT.S25FL9
