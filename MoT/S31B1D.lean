import MoT.S31B1N252
import MoT.S29N3AC
import MoT.S29N1G
import MoT.Sk27JoinC

/-!
# Piece 31.B1, part D: a disk of a welding and the time of its jump (deterministic)

`Fair F`: what almost every pair of forests satisfies. `Jm`: the disk of the jump `v` is the component `U` of the bead `k`. `sees_iff`: at the time
`w` the jump `v` is past if and only if a point of the boundary of `U`, visited only once, has been visited. So the order of the jumps
relative to the points of the contour can be read from the bead with its curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.For MoT.Sk28 MoT.S33J1 MoT.S29N3A

variable {γ : ℝ}

/-- What is used of a pair of forests. -/
structure Fair (F : (s : Side) → Forest γ s) : Prop where
  good : ∀ s, (F s).Good
  core : ∀ s, Lev.IsLooptreeCore (F s).path
  dense : ∀ a c : ℝ≥0, a < c → ∃ q ∈ Ioo a c, OneVisit F q
  jumps : ∀ a c : ℝ≥0, a < c → ∃ s, ∃ v ∈ Lev.jumps (F s).path, v ∈ Ioo a c
  root : ∀ e, ∀ v ∈ Lev.jumps (F e).path, ∀ u, Lev.contour (F e).path u = Lev.contour (F e).path v → u = v ∨ u = Lev.circleTime (F e).path v 0
  circ : ∀ e, ∀ r ∈ Lev.jumps (F e).path, ∀ᵐ u ∂volume.restrict (Ioo 0 (Lev.jump (F e).path r)), OneVisit F (Lev.circleTime (F e).path r u)
  nice : ∀ e, ∀ v ∈ Lev.jumps (F e).path, S34J1.Nice γ ((F e).disk v).rep
  per : ∀ e, ∀ v ∈ Lev.jumps (F e).path, Zip.perim γ ((F e).disk v).rep = Lev.jump (F e).path v

variable {m : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} {φ : Side → Pos → Pos} {k : ℕ} {v w : ℝ≥0} {s : Side} {U : Region} {G : SphereMap}

/-- The common contour point of time `v`. -/
def site (γ : ℝ) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos) (v : ℝ≥0) : Pos := φ .left (contourPt γ bare (F .left) v)

theorem spot_eq : spot γ F φ k v = (site γ F φ v).2.1 k := rfl

section
variable (W : Welding γ m F φ)
include W

theorem site_side (s : Side) (v : ℝ≥0) : φ s (contourPt γ bare (F s) v) = site γ F φ v := by
  cases s
  · rfl
  · exact ((W.fibres (.left, _) (.right, _) (contour_mem _ v) (contour_mem _ v)).2 (.rel _ _ ⟨v, rfl, rfl⟩)).symm

theorem site_mem (v : ℝ≥0) : site γ F φ v ∈ pts γ (forget m) (noForest γ) := W.maps .left (contour_mem _ v)

/-- A contour point in the interior of a bead is in this bead only. -/
theorem site_bead (h0 : spot γ F φ k v ≠ pt 0) (h1 : spot γ F φ k v ≠ pole) :
    site γ F φ v = beadPt (forget m) k (spot γ F φ k v) ∧ (forget m k).isSome := by
  obtain ⟨-, -, h | ⟨i, z, hi, hz, h⟩⟩ := mem_cases (site_mem W v)
  · rcases h k with h | h
    · exact absurd h h0
    · exact absurd h h1
  · have hn : k = i := by
      by_contra hne
      rw [spot_eq, h] at h0 h1
      simp only [beadPt, hne, ite_false] at h0 h1
      split_ifs at h0 h1
      · exact h1 rfl
      · exact h0 rfl
    subst hn
    have e : spot γ F φ k v = pt z := by rw [spot_eq, h]; simp [beadPt]
    rw [e]; exact ⟨h, hi⟩

theorem site_same (h : site γ F φ v = site γ F φ w) : Relation.EqvGen (SameVisit F) v w := by
  have h1 := S29N1.times_eq ((W.fibres (.left, contourPt γ bare (F .left) v) (.left, contourPt γ bare (F .left) w) (contour_mem _ v) (contour_mem _ w)).1 h)
  have h2 : v ∈ S29N1.times F (.left, contourPt γ bare (F .left) v) := ⟨v, rfl, .refl _⟩
  rw [h1] at h2
  obtain ⟨u', h3, h4⟩ := h2
  exact .trans _ _ _ (.symm _ _ h4) (.symm _ _ (.rel _ _ ⟨.left, h3⟩))

theorem site_once (hv : OneVisit F v) (h : site γ F φ w = site γ F φ v) : w = v := hv _ (site_same W h.symm)

theorem spot_once (hv : OneVisit F v) (h0 : spot γ F φ k v ≠ pt 0) (h1 : spot γ F φ k v ≠ pole) (h : spot γ F φ k w = spot γ F φ k v) : w = v :=
  site_once W hv (by rw [(site_bead W h0 h1).1, (site_bead W (h ▸ h0) (h ▸ h1)).1, h])

end

/-- The disk of the jump `v` of the forest `s` is the component `U` of the bead `k`, with the chart `G`; on the circle the chart is the contour. -/
structure Jm (γ : ℝ) (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos) (s : Side) (v : ℝ≥0) (k : ℕ) (U : Region)
    (G : SphereMap) : Prop where
  jump : v ∈ Lev.jumps (F s).path
  bead : ∃ l h c, m k = some (l, h, c) ∧ IsComp (half \ (c 0).trace) U ∧ ((F s).disk v).rep = chg γ hWin (localCoord G) h
  chart : Extended G half U
  inner : ∀ z ∈ IGBlueprint.H, φ s (diskPt γ bare (F s) v (pt z)) = beadPt (forget m) k (G (pt z))
  circle : ∀ u ∈ Icc 0 (Lev.jump (F s).path v), site γ F φ (Lev.circleTime (F s).path v u) = beadPt (forget m) k (G ((F s).onCircle v u))

theorem Jm.sub (J : Jm γ m F φ s v k U G) : U ⊆ half := by
  obtain ⟨l, h, c, -, ⟨z, -, rfl⟩, -⟩ := J.bead
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem exists_jm (W : Welding γ m F φ) (hF : Fair F) (hv : v ∈ Lev.jumps (F s).path) : ∃ k U G, Jm γ m F φ s v k U G := by
  obtain ⟨i, l, h, c, hm, U, G, h1, h2, h3, h4, h5⟩ := MoT.Sk27.g2_closed m F φ hF.good W s v hv
  exact ⟨i, U, G, hv, ⟨l, h, c, hm, h1, h3⟩, h2, h4, fun u hu => (site_side W s _).symm.trans (h5 u hu)⟩

/-- Every component of a bead is the disk of a jump. -/
theorem exists_of_comp (W : Welding γ m F φ) (hF : Fair F) {l : ℝ} {h : HField} {c : Fin 1 → Curve} (hm : m k = some (l, h, c))
    (hU : IsComp (half \ (c 0).trace) U) : ∃ s v G, Jm γ m F φ s v k U G := by
  obtain ⟨⟨s, v⟩, ⟨hv, he⟩, -⟩ := W.once k l h c hm U hU
  obtain ⟨k', U', G, J⟩ := exists_jm W hF hv
  have hU0 : U ⊆ half := by obtain ⟨z, -, rfl⟩ := hU; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have h1 : beadPt (forget m) k' '' U' = beadPt (forget m) k '' U := by
    rw [← he, ← J.chart.1.2.2.1.image_eq, half, image_image, image_image]
    exact image_congr fun z hz => (J.inner z hz).symm
  obtain ⟨q, hq⟩ : U'.Nonempty := by
    obtain ⟨l, h, c, -, ⟨z, hz, rfl⟩, -⟩ := J.bead; exact ⟨z, mem_connectedComponentIn hz⟩
  obtain ⟨q', hq', e⟩ : beadPt (forget m) k' q ∈ beadPt (forget m) k '' U := h1 ▸ mem_image_of_mem _ hq
  have hk : k = k' := (beadPt_inj e (half_ne (hU0 hq')).1 (half_ne (hU0 hq')).2).1
  subst hk
  have h2 : U' = U := by
    ext q; constructor
    · intro hq
      obtain ⟨q', hq', e⟩ : beadPt (forget m) k q ∈ beadPt (forget m) k '' U := h1 ▸ mem_image_of_mem _ hq
      rw [← (beadPt_inj e (half_ne (hU0 hq')).1 (half_ne (hU0 hq')).2).2]; exact hq'
    · intro hq
      obtain ⟨q', hq', e⟩ : beadPt (forget m) k q ∈ beadPt (forget m) k '' U' := h1.symm ▸ mem_image_of_mem _ hq
      rw [← (beadPt_inj e (half_ne (J.sub hq')).1 (half_ne (J.sub hq')).2).2]; exact hq'
  exact ⟨s, v, G, h2 ▸ J⟩

/-- A boundary point of `U` which is visited only once has been visited before the time `w`. -/
def Sees (y : ℝ≥0 → Sph) (U : Region) (w : ℝ≥0) : Prop :=
  ∃ w' < w, y w' ∈ frontier U ∧ y w' ≠ pt 0 ∧ y w' ≠ pole ∧ ∀ w'', y w'' = y w' → w'' = w'

theorem circle_pole (hF : Fair F) (hv : v ∈ Lev.jumps (F s).path) :
    (F s).onCircle v 0 = pole ∧ (F s).onCircle v (Lev.jump (F s).path v) = pole := by
  refine onCircle_ends (F s) hv ?_
  rw [← hF.per s v hv]; exact (ENNReal.ofReal_toReal (hF.nice s v hv).fin.ne).symm

/-- Every boundary point of the half-plane is a point of the circle. -/
theorem circle_onto (hF : Fair F) (hv : v ∈ Lev.jumps (F s).path) {q : Sph} (hq : q ∈ frontier half) :
    ∃ u ∈ Icc 0 (Lev.jump (F s).path v), (F s).onCircle v u = q := by
  have hj : 0 < Lev.jump (F s).path v := hv
  by_cases h : q = pole
  · exact ⟨0, ⟨le_rfl, hj.le⟩, h ▸ (circle_pole hF hv).1⟩
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
    have h1 : 0 ≤ z.im := N9_4.pt_mem_closure_half.1 (frontier_subset_closure hq)
    have h2 : z.im = 0 := by
      refine le_antisymm (not_lt.1 fun h2 => ?_) h1
      have hh : IsOpen half := N1_1.isOpen_half
      rw [hh.frontier_eq] at hq
      exact hq.2 ⟨z, h2, rfl⟩
    have h3 : (z : Sph) = realPt z.re := by
      show pt z = pt (z.re : ℂ)
      congr 1; exact Complex.ext rfl (by simpa using h2)
    rw [h3]
    have hz := (hF.nice s v hv).z_mem (e := s) z.re
    rw [hF.per s v hv] at hz
    exact ⟨_, ⟨by linarith [hz.2], by linarith [hz.1]⟩, circle_at (F s) hv (hF.nice s v hv) (hF.per s v hv) z.re⟩

theorem half_open : IsOpen half := N34_4.OfChordMeas.isOpen_half

theorem circle_frontier (F : Forest γ s) (v : ℝ≥0) (u : ℝ) : F.onCircle v u ∈ frontier half := by
  rcases S29N1.circle_cases F v u with h | ⟨y, h⟩
  · rw [h]; exact N72_2Fin.Ch.pole_front rfl
  · rw [h]; exact N72_7Fin.real_front y

theorem Jm.spot (J : Jm γ m F φ s v k U G) {u : ℝ} (hu : u ∈ Icc 0 (Lev.jump (F s).path v)) :
    spot γ F φ k (Lev.circleTime (F s).path v u) = G ((F s).onCircle v u) := by
  rw [spot_eq, J.circle u hu]; simp [beadPt]

theorem Jm.front (J : Jm γ m F φ s v k U G) (u : ℝ) : G ((F s).onCircle v u) ∈ frontier U :=
  N25_6.extended_half_maps_frontier J.chart J.sub (circle_frontier _ _ _)

/-- The circle begins at the time of the jump. -/
theorem circle_top (hF : Fair F) (hv : v ∈ Lev.jumps (F s).path) : Lev.circleTime (F s).path v (Lev.jump (F s).path v) = v := by
  have hj : 0 < Lev.jump (F s).path v := hv
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (pass (hF.core s) hv ⟨hj.le, le_rfl⟩).le
  obtain ⟨_, ⟨q, hq, rfl⟩, h1⟩ := exists_lt_of_csInf_lt (s := (F s).path '' Icc v (v + ε)) ⟨_, v, ⟨le_rfl, le_self_add⟩, rfl⟩ ((hF.good s).1.fall v hv ε hε)
  refine (csInf_le (OrderBot.bddBelow _) (show q ∈ {t | v ≤ t ∧ (F s).path t < Function.leftLim (F s).path v + _} from ⟨hq.1, ?_⟩)).trans hq.2
  show (F s).path q < _
  unfold Lev.jump; linarith

/-- Shortly after the jump there are points of the boundary which are visited once. -/
theorem good_height (W : Welding γ m F φ) (hF : Fair F) (J : Jm γ m F φ s v k U G) {T : ℝ≥0} (hT : v < T) {u₀ : ℝ} (hu₀ : u₀ < Lev.jump (F s).path v) :
    ∃ u ∈ Ioo 0 (Lev.jump (F s).path v), u₀ < u ∧ OneVisit F (Lev.circleTime (F s).path v u) ∧ Lev.circleTime (F s).path v u < T ∧
      G ((F s).onCircle v u) ≠ pt 0 ∧ G ((F s).onCircle v u) ≠ pole := by
  have hv := J.jump
  have hj : 0 < Lev.jump (F s).path v := hv
  obtain ⟨ε, hε, hεT⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ v + ε < T := by
    obtain ⟨q, h1, h2⟩ := exists_between hT
    exact ⟨q - v, tsub_pos_of_lt h1, by rwa [add_tsub_cancel_of_le h1.le]⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, h1⟩ := exists_lt_of_csInf_lt (s := (F s).path '' Icc v (v + ε)) ⟨_, v, ⟨le_rfl, le_self_add⟩, rfl⟩ ((hF.good s).1.fall v hv ε hε)
  have h1' : (F s).path q - Function.leftLim (F s).path v < Lev.jump (F s).path v := by unfold Lev.jump; linarith
  set a := max (max 0 u₀) ((F s).path q - Function.leftLim (F s).path v) with ha
  have haj : a < Lev.jump (F s).path v := max_lt (max_lt hj hu₀) h1'
  have ha0 : 0 ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have hsub : ∀ {u}, u ∈ Ioo a (Lev.jump (F s).path v) → u ∈ Icc 0 (Lev.jump (F s).path v) := fun h => ⟨ha0.trans h.1.le, h.2.le⟩
  let B : Sph → Set ℝ := fun q => {u | u ∈ Icc 0 (Lev.jump (F s).path v) ∧ OneVisit F (Lev.circleTime (F s).path v u) ∧ G ((F s).onCircle v u) = q}
  have hB : ∀ q, (B q).Subsingleton := fun q u hu u' hu' => by
    have h2 : Lev.circleTime (F s).path v u' = Lev.circleTime (F s).path v u :=
      site_once W hu.2.1 (by rw [J.circle u' hu'.1, J.circle u hu.1, hu.2.2, hu'.2.2])
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd h2 (circle_anti (hF.core s) hv hu.1 hu'.1 h).ne
    · exact absurd h2 (circle_anti (hF.core s) hv hu'.1 hu.1 h).ne'
  have h2 : ∀ᵐ u ∂volume.restrict (Ioo a (Lev.jump (F s).path v)), u ∈ Ioo a (Lev.jump (F s).path v) ∧ OneVisit F (Lev.circleTime (F s).path v u) ∧
      u ∉ B (pt 0) ∧ u ∉ B pole := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ha0) (hF.circ s v hv),
      ae_restrict_of_ae ((hB (pt 0)).countable.ae_notMem volume), ae_restrict_of_ae ((hB pole).countable.ae_notMem volume)] with u a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  have hne : (volume.restrict (Ioo a (Lev.jump (F s).path v))) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith
  have := ae_neBot.2 hne
  obtain ⟨u, a1, a2, a3, a4⟩ := h2.exists
  refine ⟨u, ⟨ha0.trans_lt a1.1, a1.2⟩, ((le_max_right _ _).trans (le_max_left _ _)).trans_lt a1.1, a2, ?_, fun h => a3 ⟨hsub a1, a2, h⟩, fun h => a4 ⟨hsub a1, a2, h⟩⟩
  refine (csInf_le (OrderBot.bddBelow _) (show q ∈ {t | v ≤ t ∧ (F s).path t < Function.leftLim (F s).path v + _} from ⟨hq.1, ?_⟩)).trans_lt (hq.2.trans_lt hεT)
  show (F s).path q < _
  linarith [a1.1, le_max_right (max 0 u₀) ((F s).path q - Function.leftLim (F s).path v)]

/-- **The jump is past exactly when a boundary point visited once has been visited.** -/
theorem sees_iff (W : Welding γ m F φ) (hF : Fair F) (J : Jm γ m F φ s v k U G) (w : ℝ≥0) : Sees (spot γ F φ k) U w ↔ v < w := by
  constructor
  · rintro ⟨w', h1, h2, -, -, h5⟩
    have h6 : spot γ F φ k w' ∈ G '' frontier half := by
      have h7 := frontier_subset_closure h2
      rw [N77_3Fin.closure_eq J.chart] at h7
      obtain ⟨p, hp, e⟩ := h7
      refine ⟨p, ?_, e⟩
      rw [half_open.frontier_eq]
      refine ⟨hp, fun hp' => ?_⟩
      have hU : IsOpen U := J.chart.1.2.1.1
      rw [hU.frontier_eq] at h2
      exact h2.2 (e ▸ J.chart.1.2.2.1.mapsTo hp')
    obtain ⟨p, hp, e⟩ := h6
    obtain ⟨u, hu, rfl⟩ := circle_onto hF J.jump hp
    have h8 := h5 _ ((J.spot hu).trans e)
    exact ((pass (hF.core s) J.jump hu).le.trans_eq h8).trans_lt h1
  · intro h
    obtain ⟨u, h1, -, h2, h3, h4, h5⟩ := good_height W hF J h J.jump
    have hu : u ∈ Icc 0 (Lev.jump (F s).path v) := ⟨h1.1.le, h1.2.le⟩
    rw [← J.spot hu] at h4 h5
    refine ⟨_, h3, ?_, h4, h5, fun w'' hw => spot_once W h2 h4 h5 hw⟩
    rw [J.spot hu]; exact J.front u

end MoT.S31B1
