import IGBlueprint.Lib.N9_4Redraw
import MoT.S29N3AA
import MoT.S31B4D

/-!
# Piece 29.N3a, part B: the common contour inside a bead, and single visits of the chord (deterministic)

* `at_piece`: when the chord is inside the piece `n`, the contour is at the same time at the matching interior point of the bead `n`.
* `on_line`: a contour point on the bank of a bead which is visited once is on the line of this side.
* `once_at`: if the contour is inside a bead at the time `u`, and visits its point once, the chord visits its point once, at the capacity time `t u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3A

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {n m : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve}
  {u u' : ℝ≥0} {s : Side}

variable (W : Glue γ x t d φ)
include W

/-- Different beads have disjoint pieces. -/
theorem apart {l' : ℝ} {g' : HField} {b' : Fin 1 → Curve} (hn : mid γ (one x) n = some (l, g, b)) (hm : mid γ (one x) m = some (l', g', b'))
    (hne : m ≠ n) : Disjoint (d.piece n).U (closure (d.piece m).U) := by
  have out : ∀ {n : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve}, mid γ (one x) n = some (l, g, b) → d.out n = some (l, g) := fun h => by
    rw [← W.out, forget, RawChain.map, h]; rfl
  have idx : ∀ {n : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve}, mid γ (one x) n = some (l, g, b) → d.idx n = 0 := fun h => by
    obtain ⟨l', h', c', h2, -⟩ := W.list.1 _ _ _ (out h); exact (one_some h2).1
  obtain ⟨hp, -⟩ := W.piece hn
  obtain ⟨hq, -⟩ := W.piece hm
  have ho : IsOpen (d.piece n).U := (hp.2 .left).1.1.1.2.1.1
  refine Disjoint.closure_right (Set.disjoint_left.2 fun p h1 h2 => hne ?_) ho
  exact W.list.2.1 m n (by rw [out hm]; rfl) (by rw [out hn]; rfl) ((idx hm).trans (idx hn).symm) (S28C3.comp_meet hq.1 hp.1 h2 h1)

theorem chart_mem (hn : mid γ (one x) n = some (l, g, b)) {y : Sph} (hy : y ∈ closure half) : (d.piece n).F y ∈ closure (d.piece n).U := by
  rw [N77_3Fin.closure_eq ((W.piece hn).1.2 .left).1.1]; exact mem_image_of_mem _ hy

/-- The contour is at the matching point. -/
theorem place_run (hn : mid γ (one x) n = some (l, g, b)) (h0 : (place γ x φ u).2.1 n ≠ pt 0) (h1 : (place γ x φ u).2.1 n ≠ pole) :
    pt ((capOf x.2).η (t u)) = (d.piece n).F ((place γ x φ u).2.1 n) := (W.bead n l g b hn).2 u h0 h1

/-- **When the chord is inside a piece, the contour is inside its bead.** -/
theorem at_piece (hc : Continuous (capOf x.2).η) (hQ : ∀ a c : ℝ≥0, a < c → ∃ q ∈ Ioo a c, OneVisit (forestOf γ x) q)
    (hn : mid γ (one x) n = some (l, g, b)) (h : pt ((capOf x.2).η (t u)) ∈ (d.piece n).U) :
    (place γ x φ u).2.1 n ∈ half ∧ pt ((capOf x.2).η (t u)) = (d.piece n).F ((place γ x φ u).2.1 n) := by
  obtain ⟨hp, -⟩ := W.piece hn
  have hE := (hp.2 .left).1.1
  have hct : Continuous fun u' => pt ((capOf x.2).η (t u')) := OnePoint.continuous_coe.comp (hc.comp W.time.cont)
  have hop : ∀ᶠ u' in 𝓝[>] u, pt ((capOf x.2).η (t u')) ∈ (d.piece n).U :=
    (hct.tendsto u).mono_left nhdsWithin_le_nhds (hE.1.2.1.1.mem_nhds h)
  -- arbitrarily soon after `u` the coordinate is not a mark
  have hfr : ∃ᶠ u' in 𝓝[>] u, (place γ x φ u').2.1 n ≠ pt 0 ∧ (place γ x φ u').2.1 n ≠ pole := by
    by_contra hno
    rw [not_frequently] at hno
    obtain ⟨c, hc1, hc2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hop.and hno)
    have hmark : ∀ m, ∀ u' ∈ Ioo u c, (place γ x φ u').2.1 m ∈ ({pt 0, pole} : Set Sph) := fun m u' hu' => by
      by_contra hcon
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hcon
      rcases eq_or_ne m n with rfl | hne
      · exact (hc2 hu').2 hcon
      · obtain ⟨-, h2, h3⟩ := place_bead W hcon.1 hcon.2
        rcases hm : mid γ (one x) m with _ | ⟨l', g', b'⟩
        · rw [forget, RawChain.map, hm] at h2; simp at h2
        · have h4 := chart_mem W hm h3
          rw [← place_run W hm hcon.1 hcon.2] at h4
          exact Set.disjoint_left.1 (apart W hn hm hne) (hc2 hu').1 h4
    have : DiscreteTopology ({pt 0, pole} : Set Sph) := inferInstance
    obtain ⟨q, hq, hqO⟩ := hQ u c hc1
    obtain ⟨q', hq', -⟩ := hQ u q hq.1
    have hq'2 : q' ∈ Ioo u c := ⟨hq'.1, hq'.2.trans hq.2⟩
    have h5 := one_visit W hqO (place_ext W fun m =>
      isPreconnected_Ioo.constant_of_mapsTo ⟨this⟩ (place_cont W m).continuousOn (hmark m) hq'2 hq)
    exact hq'.2.ne h5
  -- the limit
  set f : ℝ≥0 → Sph := fun u' => (place γ x φ u').2.1 n with hf
  have hfc : Continuous f := place_cont W n
  set A : Set ℝ≥0 := {u' | f u' ≠ pt 0 ∧ f u' ≠ pole} with hA
  have huA : u ∈ closure A := mem_closure_iff_frequently.2 (hfr.filter_mono nhdsWithin_le_nhds)
  have hAcl : MapsTo f A (closure half) := fun u' hu' => (place_bead W hu'.1 hu'.2).2.2
  have hfu : f u ∈ closure half := by
    have := hAcl.closure hfc huA
    rwa [closure_closure] at this
  have hval : pt ((capOf x.2).η (t u)) = (d.piece n).F (f u) := by
    have : (𝓝[A] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 huA
    refine tendsto_nhds_unique ((hct.tendsto u).mono_left (nhdsWithin_le_nhds (s := A))) ?_
    have h6 : Tendsto (fun u' => (d.piece n).F (f u')) (𝓝[A] u) (𝓝 ((d.piece n).F (f u))) :=
      (hE.2 (f u) hfu).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(hfc.tendsto u).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall hAcl⟩)
    refine h6.congr' (eventually_nhdsWithin_of_forall fun u' hu' => ?_)
    exact (place_run W hn hu'.1 hu'.2).symm
  refine ⟨?_, hval⟩
  rw [hval] at h
  obtain ⟨w, hw, hw'⟩ := hE.1.2.2.1.surjOn h
  have := S28C3.piece_inj W.shape hp (subset_closure hw) hfu hw'
  change f u ∈ half
  rw [← this]; exact hw

/-- **A contour point on the bank of a bead which is visited once is on the line.** -/
theorem on_line (hfin : ∀ s n y, (d.out n).isSome → 0 < y → bankPos γ d.out s n y < ⊤) (hO : OneVisit (forestOf γ x) u) {a : ℝ} (ha : a ≠ 0)
    (h : (place γ x φ u).2.1 n = realPt a) : ∃ s, OnLine (forestOf γ x) s u := by
  have h0 : (place γ x φ u).2.1 n ≠ pt 0 := fun h' => ha (S33P4.realPt_inj (h.symm.trans (h'.trans (by simp [realPt]))))
  have h1 : (place γ x φ u).2.1 n ≠ pole := by rw [h]; exact OnePoint.coe_ne_infty _
  obtain ⟨k1, k2, -⟩ := place_bead W h0 h1
  obtain ⟨s, x₀, hx₀, rfl⟩ : ∃ (s : Side) (x₀ : ℝ), 0 < x₀ ∧ a = s.sign * x₀ := by
    have hs : ∀ s : Side, s.sign = 1 ∨ s.sign = -1 := fun s => by cases s <;> simp [Side.sign]
    rcases ha.lt_or_gt with h' | h'
    · rcases hs .left with h2 | h2
      · exact ⟨.right, -a, by linarith, by simp [Side.sign] at h2 ⊢; try linarith⟩
      · exact ⟨.left, -a, by linarith, by rw [h2]; ring⟩
    · rcases hs .left with h2 | h2
      · exact ⟨.left, a, h', by rw [h2]; ring⟩
      · exact ⟨.right, a, h', by simp [Side.sign] at h2 ⊢⟩
  obtain ⟨b1, b2⟩ := S31B4.welded_bank (fun s => S31B4.forest_good γ x s) W.weld s n
  obtain ⟨y, hy, hyv⟩ := bank_full (s := s) (r := forget (mid γ (one x))) k2 (fun y hy => by rw [W.out] at k2 ⊢; exact hfin s n y k2 hy) b1 hx₀
  have h2 : (place γ x φ (Lev.lineTime (forestOf γ x s).path y)).2.1 n = realPt (s.sign * x₀) := (b2 y hy).trans hyv
  have k3 := (place_bead W (u := Lev.lineTime (forestOf γ x s).path y) (n := n) (by rw [h2, ← h]; exact h0) (by rw [h2, ← h]; exact h1)).1
  have h3 := one_visit W hO (u' := Lev.lineTime (forestOf γ x s).path y) (by rw [k1, k3, h, h2])
  exact ⟨s, y, hy, by rw [← h3]; rfl⟩

/-- A contour point which is not a mark, visited once and on no line, is inside the bead. -/
theorem inside (hfin : ∀ s n y, (d.out n).isSome → 0 < y → bankPos γ d.out s n y < ⊤) (hO : OneVisit (forestOf γ x) u)
    (hL : ∀ s, ¬ OnLine (forestOf γ x) s u) (h0 : (place γ x φ u).2.1 n ≠ pt 0) (h1 : (place γ x φ u).2.1 n ≠ pole) :
    (place γ x φ u).2.1 n ∈ half := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
  have h2 : (0 : ℝ) ≤ z.im := N9_4.pt_mem_closure_half.1 (show pt z ∈ closure half by rw [show pt z = _ from hz]; exact (place_bead W h0 h1).2.2)
  rcases h2.lt_or_eq with h3 | h3
  · exact ⟨z, h3, hz⟩
  · exfalso
    have h4 : (place γ x φ u).2.1 n = realPt z.re := by
      rw [← hz]; show pt z = pt _; congr 1; exact Complex.ext rfl h3.symm
    obtain ⟨s, hs⟩ := on_line W hfin hO (fun h5 => h0 (by rw [h4, h5]; simp [realPt])) h4
    exact hL s hs

/-- **Single visits.** -/
theorem once_at (hc : Continuous (capOf x.2).η) (hsurj : Function.Surjective t) (hQ : ∀ a c : ℝ≥0, a < c → ∃ q ∈ Ioo a c, OneVisit (forestOf γ x) q)
    (hn : mid γ (one x) n = some (l, g, b)) (hO : OneVisit (forestOf γ x) u) (h : (place γ x φ u).2.1 n ∈ half) :
    OnceAt (capOf x.2) (t u) := by
  obtain ⟨hp, -⟩ := W.piece hn
  have hE := (hp.2 .left).1.1
  have hv := place_run W hn (half_ne h).1 (half_ne h).2
  have hU : pt ((capOf x.2).η (t u)) ∈ (d.piece n).U := by rw [hv]; exact hE.1.2.2.1.mapsTo h
  refine ⟨?_, fun q hq => ?_⟩
  · obtain ⟨z, hz, e⟩ := piece_closed hp hU
    rw [← pt_inj e]; exact hz
  · obtain ⟨u', rfl⟩ := hsurj q
    obtain ⟨k1, k2⟩ := at_piece W hc hQ hn (u := u') (by rw [hq]; exact hU)
    have k3 := S28C3.piece_inj W.shape hp (subset_closure k1) (subset_closure h) (k2.symm.trans (by rw [hq]; exact hv))
    refine congrArg t (one_visit W hO ?_)
    rw [(place_bead W (half_ne k1).1 (half_ne k1).2).1, (place_bead W (half_ne h).1 (half_ne h).2).1, k3]

end MoT.S29N3A
