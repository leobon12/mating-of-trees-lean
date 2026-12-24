import MoT.S31B3E
import MoT.S31B3A
import MoT.S31B3B
import MoT.S31B4D

/-!
# Piece 31.B3, part G: the pasted map

`ι` lists the exterior beads `B i` of `x'`, `V i` is the disk of `x` of the bead `i`, `ψ i` their identification (`Paired`). `glue_cont`: the pasted map is
continuous on the closed half-plane. `glue_conf`: it is conformal off the walls and carries the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

open MoT.For MoT.Zip MoT.Sk31 MoT.S34J1

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {q : ℂ → ℂ} {ι : Type} {B V : ι → Set ℂ} {e : ι → Side} {ψ : ι → ℂ → ℂ}

/-- A disk is closed after `u` exactly if it lies in the domain which remains at the time `u`. -/
theorem late (R : Ready γ x u) {s : Side} {U : Set ℂ} {b : Sweep} (hb : IsBubble (capOf x.2) s U b) :
    U ⊆ remains γ x u ↔ u < closeNat γ x U := by
  refine ((S29N0.closing R.drives hb.comp).2.1 (bubble_closes hb).2 _).trans ?_
  rw [← R.clock.1.lt_iff_lt, R.clock.2.2.1]; rfl

theorem bead_inj (R : Ready γ x u) (R' : Ready γ x' u) (hB : Function.Injective B) (hb : ∀ i, ∃ b', Bead x' (e i) (B i) b')
    (hP : ∀ i, Paired γ x x' u q (e i) (B i) (V i) (ψ i)) : Function.Injective V := fun i j h => by
  obtain ⟨bi, hi⟩ := (hP i).bub
  obtain ⟨bj, hj⟩ := (hP j).bub
  have h1 : closeNat γ x (V i) = closeNat γ x (V j) := by rw [h]
  have h2 := R.sides.apart _ _ _ _ _ _ hi hj h1
  rw [(hP i).time, (hP j).time] at h1
  obtain ⟨ci, ki⟩ := hb i
  obtain ⟨cj, kj⟩ := hb j
  exact hB (R'.fine.one (e i) _ _ _ _ ki.1 (h2 ▸ kj.1) (add_left_cancel h1))

theorem bead_uniq (R' : Ready γ x' u) (hB : Function.Injective B) (hb : ∀ i, ∃ b', Bead x' (e i) (B i) b') {i j : ι} {z : ℂ}
    (hz : z ∉ closure (midOpen x'.2)) (h1 : z ∈ closure (B i)) (h2 : z ∈ closure (B j)) : i = j := by
  obtain ⟨ci, ki⟩ := hb i
  obtain ⟨cj, kj⟩ := hb j
  obtain ⟨N, -, -, -, h3⟩ := near R' (shut_im (bubble_sub ki.1) h1) fun h => hz (trace_mid R' h)
  exact hB ((h3 _ ki.1.comp h1).trans (h3 _ kj.1.comp h2).symm)

/-- **Beads which accumulate shrink.** -/
theorem glue_small (R : Ready γ x u) (M : MidMap γ x x' u q) (hP : ∀ i, Paired γ x x' u q (e i) (B i) (V i) (ψ i)) (hV : Function.Injective V)
    (r ε : ℝ) (hε : 0 < ε) :
    {i | (∃ z ∈ closure (B i), z ∈ closure (midOpen x'.2) ∧ ‖z‖ ≤ r) ∧ ∃ y ∈ closure (B i), ∃ w ∈ closure (B i), ε ≤ dist (ψ i y) (ψ i w)}.Finite := by
  have hc : IsCompact (closure (midOpen x'.2) ∩ Metric.closedBall 0 r) := (isCompact_closedBall _ _).inter_left isClosed_closure
  obtain ⟨m, hm⟩ := (hc.image_of_continuousOn (M.cont.mono inter_subset_left)).isBounded.exists_norm_le
  have hF := S31T.finite_large_comps_path (η := x.2.run) zero_le_one (N17_2Window.continuous_run x.2).continuousOn (m + 1) (show 0 < ε / 4 by positivity)
  refine (hF.preimage hV.injOn).subset ?_
  rintro i ⟨⟨z, hz, hzK, hzr⟩, y, hy, w, hw, hyw⟩
  obtain ⟨b, hb⟩ := (hP i).bub
  have himg : ∀ p ∈ closure (B i), ψ i p ∈ closure (V i) := fun p hp => by
    have := (hP i).cont.image_closure (mem_image_of_mem _ hp)
    rwa [(hP i).bij.image_eq] at this
  have hzm : ‖ψ i z‖ ≤ m := by
    rw [(hP i).agree z hz hzK]; exact hm _ (mem_image_of_mem _ ⟨hzK, by rwa [mem_closedBall_zero_iff]⟩)
  obtain ⟨p, hp, hfar⟩ : ∃ p ∈ closure (B i), ε / 2 ≤ dist (ψ i z) (ψ i p) := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon y hy
    have h2 := hcon w hw
    have h3 := dist_triangle_left (ψ i y) (ψ i w) (ψ i z)
    linarith
  obtain ⟨s, hs, hsd⟩ := Metric.mem_closure_iff.1 (himg z hz) (min 1 (ε / 12)) (lt_min one_pos (by positivity))
  obtain ⟨t, ht, htd⟩ := Metric.mem_closure_iff.1 (himg p hp) (ε / 12) (by positivity)
  have hcomp : IsComp (IGBlueprint.H \ pt ⁻¹' (x.2.run '' Icc 0 1)) (V i) := by
    have := hb.comp
    rw [← S33P4.finite_range R.drives] at this
    exact this
  refine ⟨hcomp, s, hs, ?_, t, ht, ?_⟩
  · have h1 : ‖s‖ ≤ ‖ψ i z‖ + dist (ψ i z) s := by rw [dist_comm, dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
    linarith [hsd.trans_le (min_le_left _ _)]
  · have h1 := dist_triangle4 (ψ i z) s t (ψ i p)
    rw [dist_comm t] at h1
    linarith [hsd.trans_le (min_le_right _ _)]

/-- **The pasted map is continuous.** -/
theorem glue_cont (R : Ready γ x u) (R' : Ready γ x' u) (M : MidMap γ x x' u q) (hB : Function.Injective B)
    (hb : ∀ i, ∃ b', Bead x' (e i) (B i) b') (hs : ∀ s U b, Bead x' s U b → ∃ i, B i = U) (hP : ∀ i, Paired γ x x' u q (e i) (B i) (V i) (ψ i)) :
    ContinuousOn (paste (closure (midOpen x'.2)) q (fun i => closure (B i)) ψ) {z | 0 ≤ z.im} := by
  have hBH : ∀ i, B i ⊆ IGBlueprint.H := fun i => by obtain ⟨c, k⟩ := hb i; exact bubble_sub k.1
  refine paste_cont (convex_halfSpace_im_ge 0) M.cont (fun i => isClosed_closure) (fun i z hz => shut_im (hBH i) hz)
    (fun i => (hP i).cont) (fun i z h1 h2 => (hP i).agree z h1 h2) (fun z hz => ?_) (fun i z hz hzK => ?_)
    (fun i j z hz h1 h2 => bead_uniq R' hB hb hz h1 h2) fun r ε hε => glue_small R M hP (bead_inj R R' hB hb hP) r ε hε
  · refine (cover R' hz).imp_right ?_
    rintro ⟨s, U, b, hU, hzU⟩
    obtain ⟨i, rfl⟩ := hs s U b hU
    exact ⟨i, hzU⟩
  · obtain ⟨c, k⟩ := hb i
    obtain ⟨N, -, -, ⟨ρ, hρ, -, h2, -⟩, h3⟩ := near R' (shut_im (hBH i) hz) fun h => hzK (trace_mid R' h)
    obtain rfl := h3 _ k.1.comp hz
    exact mem_nhdsWithin.2 ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hρ, h2⟩

/-! ## Off the walls -/

theorem off_cases (R' : Ready γ x' u) (hs : ∀ s U b, Bead x' s U b → ∃ i, B i = U) {z : ℂ} (hz : z ∈ offWalls x'.2) :
    z ∈ midOpen x'.2 ∨ ∃ i, z ∈ B i := by
  rw [S31B4.offWalls_eq] at hz
  have h1 : pt z ∈ half \ ((wall x'.2 .left).trace ∪ (wall x'.2 .right).trace) := ⟨⟨z, hz.1, rfl⟩, hz.2⟩
  have h2 := mem_connectedComponentIn h1
  rcases R'.shape.comps _ ⟨_, h1, rfl⟩ with ⟨s, h3⟩ | ⟨p, hp, h3⟩
  · have h4 := (S33P4.comp_plane R'.drives h3.1).2
    rcases kinds R' h4 with ⟨-, -, -, -, h5⟩ | ⟨s', b, h5⟩
    · exact Or.inl (h5 h2)
    · obtain ⟨i, hi⟩ := hs s' _ b h5
      exact Or.inr ⟨i, by rw [hi]; exact h2⟩
  · exact Or.inl (mem_iUnion₂.2 ⟨p, hp, by show pt z ∈ p.U; rw [h3]; exact h2⟩)

theorem mid_off : midOpen x'.2 ⊆ offWalls x'.2 := fun z hz => by
  rw [S31B4.offWalls_eq]
  refine ⟨mid_H hz, ?_⟩
  obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 hz
  obtain ⟨r, -, hr⟩ := hp.1
  rw [hr] at h
  exact (connectedComponentIn_subset _ _ h).2

theorem bead_off (R' : Ready γ x' u) {s : Side} {U : Set ℂ} {b : Sweep} (hb : IsBubble (capOf x'.2) s U b) : U ⊆ offWalls x'.2 := fun z hz => by
  rw [S31B4.offWalls_eq]
  obtain ⟨h1, h2⟩ := S29N0.comp_sub hb.comp hz
  refine ⟨h1, fun h => h2 ?_⟩
  rw [← S33P4.finite_range R'.drives]; exact S28C3.walls_sub R'.shape h

/-- The image of the middle does not meet the disk of an exterior bead. -/
theorem mid_apart (R : Ready γ x u) (R' : Ready γ x' u) (M : MidMap γ x x' u q) (hb : ∀ i, ∃ b', Bead x' (e i) (B i) b')
    (hP : ∀ i, Paired γ x x' u q (e i) (B i) (V i) (ψ i)) {z : ℂ} (hz : z ∈ midOpen x'.2) (i : ι) : q z ∉ V i := fun hV => by
  obtain ⟨b, hbV⟩ := (hP i).bub
  by_cases hr : z ∈ range (capOf x'.2).η
  · obtain ⟨t, rfl⟩ := hr
    have h1 := M.follows (natClock γ x' t)
    rw [R'.clock.2.2.2] at h1
    exact (S29N0.comp_sub hbV.comp hV).2 (h1 ▸ mem_range_self _)
  · have h1 : z ∈ IGBlueprint.H \ range (capOf x'.2).η := ⟨mid_H hz, hr⟩
    have h2 := mem_connectedComponentIn h1
    rcases kinds R' ⟨z, h1, rfl⟩ with ⟨s, b', hb', ho, -⟩ | ⟨s, b', hb'⟩
    · obtain ⟨c, hc, -, ht⟩ := M.disk s _ b' hb' ho
      have h3 := comp_meet hc.comp hbV.comp (mem_image_of_mem q h2) hV
      have h4 := R.sides.apart _ _ _ _ _ _ hc hbV (by rw [h3])
      rw [h3, (hP i).time] at ht
      obtain ⟨b₁, k⟩ := hb i
      have h5 := R'.fine.one s _ _ _ _ (h4 ▸ k.1) hb' (add_left_cancel ht)
      exact disjoint_left.1 (bead_mid R' k) (by rw [h5]; exact h2) hz
    · exact disjoint_left.1 (bead_mid R' hb') h2 hz

/-- **The pasted map is conformal off the walls.** -/
theorem glue_conf (R : Ready γ x u) (R' : Ready γ x' u) (M : MidMap γ x x' u q) (hB : Function.Injective B)
    (hb : ∀ i, ∃ b', Bead x' (e i) (B i) b') (hs : ∀ s U b, Bead x' s U b → ∃ i, B i = U) (hP : ∀ i, Paired γ x x' u q (e i) (B i) (V i) (ψ i))
    {Q : ℂ → ℂ} (hQm : EqOn Q q (closure (midOpen x'.2))) (hQb : ∀ i, EqOn Q (ψ i) (closure (B i))) :
    ConfOff γ x x' u (offWalls x'.2) Q := by
  have hBo : ∀ i, IsOpen (B i) := fun i => by obtain ⟨c, k⟩ := hb i; exact comp_open R' k.1.comp
  have hBoff : ∀ i, B i ⊆ offWalls x'.2 := fun i => by obtain ⟨c, k⟩ := hb i; exact bead_off R' k.1
  have hqm : EqOn Q q (midOpen x'.2) := hQm.mono subset_closure
  have hqb : ∀ i, EqOn Q (ψ i) (B i) := fun i => (hQb i).mono subset_closure
  have hVm : ∀ i, V i ⊆ remains γ x u := fun i => by
    obtain ⟨b, h⟩ := (hP i).bub
    obtain ⟨b', h'⟩ := hb i
    refine (late R h).2 ?_
    rw [(hP i).time]; exact lt_add_of_pos_right _ (R'.close_pos h'.1)
  have hd : DifferentiableOn ℂ Q (offWalls x'.2) := fun z hz => by
    rcases off_cases R' hs hz with h | ⟨i, h⟩
    · exact (((M.conf.diff.congr hqm) z h).differentiableAt (mid_open.mem_nhds h)).differentiableWithinAt
    · exact ((((hP i).diff.congr (hqb i)) z h).differentiableAt ((hBo i).mem_nhds h)).differentiableWithinAt
  have hi : InjOn Q (offWalls x'.2) := fun z hz w hw h => by
    rcases off_cases R' hs hz with h1 | ⟨i, h1⟩ <;> rcases off_cases R' hs hw with h2 | ⟨j, h2⟩
    · rw [hqm h1, hqm h2] at h; exact M.conf.inj h1 h2 h
    · rw [hqm h1, hqb j h2] at h
      exact absurd (h ▸ (hP j).bij.mapsTo h2) (mid_apart R R' M hb hP h1 j)
    · rw [hqb i h1, hqm h2] at h
      exact absurd (h ▸ (hP i).bij.mapsTo h1) (mid_apart R R' M hb hP h2 i)
    · rw [hqb i h1, hqb j h2] at h
      obtain ⟨bi, k1⟩ := (hP i).bub
      obtain ⟨bj, k2⟩ := (hP j).bub
      obtain rfl := bead_inj R R' hB hb hP (comp_meet k1.comp k2.comp ((hP i).bij.mapsTo h1) (h ▸ (hP j).bij.mapsTo h2))
      exact (hP i).bij.injOn h1 h2 h
  have hm : MapsTo Q (offWalls x'.2) (remains γ x u) := fun z hz => by
    rcases off_cases R' hs hz with h | ⟨i, h⟩
    · rw [hqm h]; exact M.conf.maps h
    · rw [hqb i h]; exact hVm i ((hP i).bij.mapsTo h)
  refine ⟨hd, hi, hm, field_local fun z hz => ?_⟩
  have hsub : ∀ A, points (win A) ⊆ A := fun A => interior_subset
  have hQc : Conf Q (win (offWalls x'.2)) hWin :=
    ⟨hd.mono (hsub _), hi.mono (hsub _), fun w hw => S29N0.rest_subset _ _ (hm (hsub _ hw))⟩
  have key : ∀ (A : Set ℂ) (f : ℂ → ℂ), A ⊆ offWalls x'.2 → EqOn Q f A → restrictField (win A) x'.1 = chg γ (win A) f x.1 →
      restrictField (win A) (restrictField (win (offWalls x'.2)) x'.1) = restrictField (win A) (chg γ (win (offWalls x'.2)) Q x.1) := fun A f hA hf h => by
    have hle : win A ≤ win (offWalls x'.2) := fun w hw => interior_mono hA hw
    have hid : Conf id (win A) (win (offWalls x'.2)) := ⟨differentiableOn_id, injOn_id _, fun w hw => hle hw⟩
    have hle' : win (offWalls x'.2) ≤ hWin := fun w hw => (hsub _ hw).1
    have e1 : restrictField (win A) (restrictField (win (offWalls x'.2)) x'.1) = restrictField (win A) x'.1 := S03S2.rest_rest hle hle' x'.1
    rw [e1, h, ← S03S2.chg_incl γ hle, chg_comp γ hQc hid]
    exact S03S2.chg_congr' γ (fun w hw => (hf (hsub _ hw)).symm) _
  rcases off_cases R' hs (hsub _ hz) with h | ⟨i, h⟩
  · exact ⟨win (midOpen x'.2), fun w hw => interior_mono mid_off hw, by show z ∈ interior _; rwa [mid_open.interior_eq], key _ q mid_off hqm M.conf.field⟩
  · exact ⟨win (B i), fun w hw => interior_mono (hBoff i) hw, by show z ∈ interior _; rwa [(hBo i).interior_eq], key _ (ψ i) (hBoff i) (hqb i) (hP i).field⟩

end MoT.S31B3
