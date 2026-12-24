import MoT.S27OBA
import MoT.S27OAA
import MoT.S27OAE

/-!
# Piece 27.O1b, part B: two forests on one line; the projections are intrinsic (deterministic)

`X F` is the glued space of two regular forests on one bare line. `disk_retr`: the projection to a closed disk; `line_retr`: the projection to the line. Both
are retractions in the sense of `S27OA.Retr`, so every homeomorphism which carries the sets to each other carries the projections to each other.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.Sec27
open MoT.S27OA (Retr contour_sub disk_sub filled_cases)

variable {γ : ℝ} {F : (s : Side) → Forest γ s} {s : Side} {v a t : ℝ≥0} {p : Pos}

/-- The two forests on one bare line. -/
def X (F : (s : Side) → Forest γ s) : Set Pos := pts γ bare (both F)

/-- The position `y` of the line. -/
def lam (y : ℝ) : Pos := (y, fun _ => pt 0, fun _ _ => pole)

theorem filled_sub (H : ∀ s, Reg (F s)) (s : Side) : filled (F s) ⊆ X F := fun p hp => by
  rcases filled_cases (H s) hp with ⟨t, rfl⟩ | ⟨v, hv, z, hz, rfl⟩
  · exact Or.inr (Or.inl (Or.inr ⟨s, F s, t, rfl, rfl⟩))
  · exact Or.inr (Or.inr ⟨s, F s, v, z, rfl, hv, hz, rfl⟩)

theorem X_cases (H : ∀ s, Reg (F s)) (hp : p ∈ X F) : ∃ s, (∃ t, p = contourPt γ bare (F s) t) ∨
    ∃ v ∈ jumps (F s).path, ∃ z ∈ points hWin, p = diskPt γ bare (F s) v (pt z) := by
  rcases hp with rfl | ((⟨i, z, hi, -⟩ | ⟨S, hS, -⟩) | ⟨e, G, t, hG, rfl⟩) | ⟨e, G, v, z, hG, hv, hz, rfl⟩
  · exact ⟨.left, Or.inl ⟨0, origin_eq (H _)⟩⟩
  · exact absurd hi (by simp [bare])
  · obtain ⟨i, hi, -⟩ := hS.2
    exact absurd hi (by simp [bare])
  · obtain rfl : F e = G := Option.some.inj hG
    exact ⟨e, Or.inl ⟨t, rfl⟩⟩
  · obtain rfl : F e = G := Option.some.inj hG
    exact ⟨e, Or.inr ⟨v, hv, z, hz, rfl⟩⟩

theorem disk_X (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) : closedDisk (F s) v ⊆ X F := (disk_sub (H s) hv).trans (filled_sub H s)

theorem contour_X (H : ∀ s, Reg (F s)) (s : Side) (t : ℝ≥0) : contourPt γ bare (F s) t ∈ X F := filled_sub H s (contour_sub (H s) t)

theorem lam_eq (H : ∀ s, Reg (F s)) (s : Side) {y : ℝ} (hy : 0 ≤ y) : lam y = contourPt γ bare (F s) (lineTime (F s).path y) := by
  obtain ⟨h1, h2⟩ := MoT.Pf.S27_F5.f5_at_lineTime (H s).path y hy
  have h3 : (F s).vec (lineTime (F s).path y) = fun _ => pole := funext fun a => by
    by_cases ha : a ∈ jumps (F s).path
    · show (F s).onCircle a _ = pole
      rw [h2 a ha, onCircle_zero (H s)]
    · exact vec_off ha _
  rw [contourPt_eq, h1, h3]
  unfold lam
  congr 2
  funext e
  by_cases h : e = s
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h]

theorem lam_X (H : ∀ s, Reg (F s)) {y : ℝ} (hy : 0 ≤ y) : lam y ∈ X F := by rw [lam_eq H .left hy]; exact contour_X H _ _

/-- The coordinates of a point: the place on the line, no beads. -/
theorem X_coord (H : ∀ s, Reg (F s)) (hp : p ∈ X F) : 0 ≤ p.1 ∧ p.2.1 = fun _ => pt 0 := by
  obtain ⟨s, ⟨t, rfl⟩ | ⟨v, -, z, -, rfl⟩⟩ := X_cases H hp
  · rw [contourPt_eq]; exact ⟨lineCoord_nonneg (H s).path t, rfl⟩
  · rw [diskPt_eq]; exact ⟨lineCoord_nonneg (H s).path v, rfl⟩

/-- A disk is not on the line: its root has another coordinate. -/
theorem vec_ne (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) : ∃ a ∈ jumps (F s).path, a ≠ v ∧ (F s).vec v a ≠ pole := by
  obtain ⟨q, hq, -, h2, h3, h4⟩ := between (H s).path hv (jump_pos_time hv)
  refine ⟨q, hq, h2.ne, fun h => ?_⟩
  rw [← onCircle_zero (H s) q] at h
  exact cd_inside h3 h4 ((onCircle_eq (H s) hq (height_mem (H s).path q v) ⟨le_rfl, (H s).path.up q⟩).1 h)

theorem disk_not_line (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) (hp : p ∈ closedDisk (F s) v) : ∃ a, p.2.2 s a ≠ pole := by
  obtain ⟨w, -, rfl⟩ := hp
  obtain ⟨a, -, h1, h2⟩ := vec_ne H hv
  exact ⟨a, by rwa [diskPt_ne h1]⟩

theorem other_disk (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) {e : Side} (he : e ≠ s) (hp : p ∈ filled (F e)) : p ∉ closedDisk (F s) v := fun h => by
  obtain ⟨a, ha⟩ := disk_not_line H hv h
  rcases filled_cases (H e) hp with ⟨t, rfl⟩ | ⟨v, hv, z, hz, rfl⟩
  · rw [contourPt_other (Ne.symm he)] at ha; exact ha rfl
  · rw [diskPt_other (Ne.symm he)] at ha; exact ha rfl

theorem pole_mem : pole ∈ closure (pt '' {z : ℂ | 0 < z.im}) := by rw [closure_half]; exact Or.inl rfl

theorem vec_closure (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) (t : ℝ≥0) : (F s).vec t v ∈ closure (pt '' {z : ℂ | 0 < z.im}) :=
  onCircle_closure (H s) hv (height_mem (H s).path v t)

theorem coord_closure (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) (hp : p ∈ X F) : p.2.2 s v ∈ closure (pt '' {z : ℂ | 0 < z.im}) := by
  rcases side_cases (s := s) (G := F s) rfl hp with ⟨t, rfl⟩ | ⟨v', hv', z, hz, rfl⟩ | h
  · rw [contourPt_side]; exact vec_closure H hv t
  · by_cases h : v = v'
    · subst h; rw [diskPt_at]; exact subset_closure (mem_image_of_mem pt hz)
    · rw [diskPt_ne h]; exact vec_closure H hv _
  · rw [h]; exact pole_mem

/-! ## Connected sets -/

theorem disk_conn (G : Forest γ s) (v : ℝ≥0) : IsPreconnected (closedDisk G v) := by
  refine IsPreconnected.image (IsPreconnected.closure ?_) _ (diskPt_cont G v).continuousOn
  exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

theorem join_contour (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) (t : ℝ≥0) : ∃ C ⊆ X F, IsPreconnected C ∧ contourPt γ bare (F s) t ∈ C ∧
    C ∩ closedDisk (F s) v = {diskPt γ bare (F s) v ((F s).vec t v)} := by
  obtain ⟨e, he, h⟩ := embeds (H s)
  obtain ⟨C, -, h1, h2, h3⟩ := join_circle (H s).path hv t
  have h4 : ∀ u ∈ Icc 0 (jump (F s).path v), e (circlePt (F s).path v u) = diskPt γ bare (F s) v ((F s).onCircle v u) := fun u hu => by
    rw [circlePt, h, diskPt_circle (H s) hv hu]
  have hm := height_mem (H s).path v t
  refine ⟨e '' C, ?_, h1.isPreconnected.image _ he.continuous.continuousOn, ⟨_, h2, h t⟩, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    obtain ⟨t', rfl⟩ := contour_surj z
    rw [h]; exact contour_X H s t'
  · apply Subset.antisymm
    · rintro _ ⟨⟨z, hz, rfl⟩, h5⟩
      obtain ⟨t', rfl⟩ := contour_surj z
      have h6 : contourPt γ bare (F s) t' ∈ closedDisk (F s) v ∩ range (contourPt γ bare (F s)) := ⟨h t' ▸ h5, mem_range_self _⟩
      rw [disk_circle (H s) hv] at h6
      obtain ⟨u, hu, h7⟩ := h6
      have h8 : contour (F s).path t' ∈ C ∩ circlePt (F s).path v '' Icc 0 (jump (F s).path v) := ⟨hz, u, hu, (contourPt_inj (H s)).1 h7⟩
      rw [h3] at h8
      rw [show contour (F s).path t' = _ from h8, h4 _ hm]; rfl
    · rintro _ rfl
      have h8 : circlePt (F s).path v (height (F s).path v t) ∈ C ∩ circlePt (F s).path v '' Icc 0 (jump (F s).path v) := by rw [h3]; rfl
      exact ⟨⟨_, h8.1, h4 _ hm⟩, _, vec_closure H hv t, rfl⟩

/-- Every point is joined to the initial point inside its own forest. -/
theorem join_origin (H : ∀ s, Reg (F s)) (e : Side) (hp : p ∈ filled (F e)) : ∃ C ⊆ filled (F e), IsPreconnected C ∧ p ∈ C ∧ origin ∈ C := by
  have hI : ∀ t, IsPreconnected (contourPt γ bare (F e) '' Icc 0 t) := fun t => isPreconnected_Icc.image _ (contourPt_cont (H e)).continuousOn
  have h0 : ∀ t, origin ∈ contourPt γ bare (F e) '' Icc 0 t := fun t => ⟨0, ⟨le_rfl, zero_le⟩, (origin_eq (H e)).symm⟩
  have hs : ∀ t, contourPt γ bare (F e) '' Icc 0 t ⊆ filled (F e) := by rintro t _ ⟨u, -, rfl⟩; exact contour_sub (H e) u
  rcases filled_cases (H e) hp with ⟨t, rfl⟩ | ⟨v, hv, z, hz, rfl⟩
  · exact ⟨_, hs t, hI t, ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩, h0 t⟩
  · refine ⟨closedDisk (F e) v ∪ contourPt γ bare (F e) '' Icc 0 v, union_subset (disk_sub (H e) hv) (hs v),
      IsPreconnected.union (contourPt γ bare (F e) v) (root_mem (H e) hv) ⟨v, ⟨zero_le, le_rfl⟩, rfl⟩ (disk_conn _ v) (hI v),
      Or.inl (S27OA.open_mem _ v hz), Or.inr (h0 v)⟩

theorem join_disk (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) (hp : p ∈ X F) : ∃ C ⊆ X F, IsPreconnected C ∧ p ∈ C ∧
    C ∩ closedDisk (F s) v = {diskPt γ bare (F s) v (p.2.2 s v)} := by
  obtain ⟨e, he⟩ := X_cases H hp
  by_cases hes : e = s
  · subst hes
    rcases he with ⟨t, rfl⟩ | ⟨v', hv', z, hz, rfl⟩
    · rw [contourPt_side]; exact join_contour H hv t
    · by_cases h : v = v'
      · subst h
        rw [diskPt_at]
        refine ⟨{diskPt γ bare (F e) v (pt z)}, singleton_subset_iff.2 hp, isPreconnected_singleton, rfl, ?_⟩
        exact inter_eq_left.2 (singleton_subset_iff.2 (S27OA.open_mem _ v hz))
      · obtain ⟨C, h1, h2, h3, h4⟩ := join_contour H hv v'
        rw [diskPt_ne h]
        refine ⟨closedDisk (F e) v' ∪ C, union_subset (disk_X H hv') h1,
          IsPreconnected.union _ (root_mem (H e) hv') h3 (disk_conn _ v') h2, Or.inl (S27OA.open_mem _ v' hz), ?_⟩
        rw [union_inter_distrib_right, h4, (disk_disk (H e) hv' hv (Ne.symm h)).inter_eq, empty_union]
  · have hpe : p ∈ filled (F e) := by
      rcases he with ⟨t, rfl⟩ | ⟨v', hv', z, hz, rfl⟩
      · exact contour_sub (H e) t
      · exact disk_sub (H e) hv' (S27OA.open_mem _ v' hz)
    obtain ⟨C, h1, h2, h3, h4⟩ := join_origin H e hpe
    obtain ⟨C', h1', h2', h3', h4'⟩ := join_contour H hv 0
    have h5 : p.2.2 s v = (F s).vec 0 v := by
      rw [vec_zero (H s)]
      rcases he with ⟨t, rfl⟩ | ⟨v', hv', z, hz, rfl⟩
      · rw [contourPt_other (Ne.symm hes)]
      · rw [diskPt_other (Ne.symm hes)]
    rw [← origin_eq (H s)] at h3'
    refine ⟨C ∪ C', union_subset (h1.trans (filled_sub H e)) h1', IsPreconnected.union _ h4 h3' h2 h2', Or.inl h3, ?_⟩
    have h6 : C ∩ closedDisk (F s) v = ∅ := eq_empty_of_forall_notMem fun q hq => other_disk H hv hes (h1 hq.1) hq.2
    rw [union_inter_distrib_right, h4', h5, h6, empty_union]

/-- The set of the points of the line. -/
def Line : Set Pos := {p | ∀ e a, p.2.2 e a = pole}

theorem line_contour (H : ∀ s, Reg (F s)) (s : Side) (t : ℝ≥0) (h : contourPt γ bare (F s) t ∈ Line) :
    contour (F s).path t = linePt (F s).path (lineCoord (F s).path t) := by
  have hy := lineCoord_nonneg (H s).path t
  refine (contourPt_inj (H s)).1 ?_
  rw [← lam_eq H s hy]
  refine Prod.ext (by rw [contourPt_eq]; rfl) (Prod.ext (by rw [contourPt_eq]; rfl) (funext fun e => funext fun a => h e a))

theorem join_line' (H : ∀ s, Reg (F s)) (hp : p ∈ X F) : ∃ C ⊆ X F, IsPreconnected C ∧ p ∈ C ∧ C ∩ Line = {lam p.1} := by
  have key : ∀ s t, ∃ C ⊆ X F, IsPreconnected C ∧ contourPt γ bare (F s) t ∈ C ∧ C ∩ Line = {lam (lineCoord (F s).path t)} := by
    intro s t
    obtain ⟨e, he, h⟩ := embeds (H s)
    obtain ⟨C, -, h1, h2, h3⟩ := join_line (H s).path t
    have h4 : ∀ y, 0 ≤ y → e (linePt (F s).path y) = lam y := fun y hy => by rw [linePt, h, lam_eq H s hy]
    have hm := lineCoord_nonneg (H s).path t
    refine ⟨e '' C, ?_, h1.isPreconnected.image _ he.continuous.continuousOn, ⟨_, h2, h t⟩, ?_⟩
    · rintro _ ⟨z, -, rfl⟩
      obtain ⟨t', rfl⟩ := contour_surj z
      rw [h]; exact contour_X H s t'
    · apply Subset.antisymm
      · rintro _ ⟨⟨z, hz, rfl⟩, h5⟩
        obtain ⟨t', rfl⟩ := contour_surj z
        rw [h] at h5
        have h8 : contour (F s).path t' ∈ C ∩ linePt (F s).path '' Ici 0 := ⟨hz, _, lineCoord_nonneg (H s).path t', (line_contour H s t' h5).symm⟩
        rw [h3] at h8
        rw [show contour (F s).path t' = _ from h8, h4 _ hm]; rfl
      · rintro _ rfl
        have h8 : linePt (F s).path (lineCoord (F s).path t) ∈ C ∩ linePt (F s).path '' Ici 0 := by rw [h3]; rfl
        exact ⟨⟨_, h8.1, h4 _ hm⟩, fun _ _ => rfl⟩
  obtain ⟨s, ⟨t, rfl⟩ | ⟨v, hv, z, hz, rfl⟩⟩ := X_cases H hp
  · rw [contourPt_fst]; exact key s t
  · obtain ⟨C, h1, h2, h3, h4⟩ := key s v
    rw [disk_fst (S27OA.open_mem _ v hz)]
    refine ⟨closedDisk (F s) v ∪ C, union_subset (disk_X H hv) h1, IsPreconnected.union _ (root_mem (H s) hv) h3 (disk_conn _ v) h2,
      Or.inl (S27OA.open_mem _ v hz), ?_⟩
    have h6 : closedDisk (F s) v ∩ Line = ∅ := eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨a, ha⟩ := disk_not_line H hv hq.1
      exact ha (hq.2 s a)
    rw [union_inter_distrib_right, h4, h6, empty_union]

/-! ## The retractions -/

theorem pre_conn {Y C : Set Pos} (h : C ⊆ Y) (hC : IsPreconnected C) : IsPreconnected (Subtype.val ⁻¹' C : Set Y) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_eq_right.2 h]
  exact hC

/-- The projection to the closed disk of `v`. -/
def prD (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) (p : X F) : X F :=
  ⟨diskPt γ bare (F s) v (p.1.2.2 s v), disk_X H hv (mem_image_of_mem _ (coord_closure H hv p.2))⟩

theorem disk_retr (H : ∀ s, Reg (F s)) (hv : v ∈ jumps (F s).path) : Retr (Subtype.val ⁻¹' closedDisk (F s) v) (prD H hv) where
  cont := ((diskPt_cont (F s) v).comp ((cont_side s v).comp continuous_subtype_val)).subtype_mk _
  fix := by
    rintro ⟨p, hp⟩ ⟨w, hw, rfl⟩
    exact Subtype.ext (by show diskPt γ bare (F s) v _ = _; rw [diskPt_at])
  loc := fun z hz => by
    have h1 : z.1 ≠ diskPt γ bare (F s) v (z.1.2.2 s v) := fun h => hz (by
      show z.1 ∈ closedDisk (F s) v
      rw [h]; exact mem_image_of_mem _ (coord_closure H hv z.2))
    filter_upwards [continuous_subtype_val.continuousAt.eventually (loc (H s) rfl z.2 hv h1)] with z' h2
    exact Subtype.ext (by show diskPt γ bare (F s) v _ = diskPt γ bare (F s) v _; rw [h2 z'.2])
  join := fun z => by
    obtain ⟨C, h1, h2, h3, h4⟩ := join_disk H hv z.2
    refine ⟨Subtype.val ⁻¹' C, pre_conn h1 h2, h3, ?_⟩
    rw [← preimage_inter, h4]
    ext q
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The projection to the line. -/
def prL (H : ∀ s, Reg (F s)) (p : X F) : X F := ⟨lam p.1.1, lam_X H (X_coord H p.2).1⟩

theorem line_retr (H : ∀ s, Reg (F s)) : Retr (Subtype.val ⁻¹' Line : Set (X F)) (prL H) where
  cont := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk continuous_const
  fix := by
    rintro ⟨p, hp⟩ h
    refine Subtype.ext (Prod.ext rfl (Prod.ext (X_coord H hp).2.symm (funext fun e => funext fun a => (h e a).symm)))
  loc := fun z hz => by
    obtain ⟨e, a, h1⟩ : ∃ e a, z.1.2.2 e a ≠ pole := by
      by_contra h
      push Not at h
      exact hz h
    have key : ∀ q ∈ X F, q.2.2 e a ≠ pole → q.1 = lineCoord (F e).path a := fun q hq h2 => by
      have ha : a ∈ jumps (F e).path := by
        by_contra ha
        rcases side_cases (s := e) (G := F e) rfl hq with ⟨t, rfl⟩ | ⟨v', hv', w, hw, rfl⟩ | h
        · rw [contourPt_side, vec_off ha] at h2; exact h2 rfl
        · rw [diskPt_ne (fun h1 => ha (by rw [h1]; exact hv')), vec_off ha] at h2; exact h2 rfl
        · rw [h] at h2; exact h2 rfl
      by_contra h3
      exact h2 (off_bank (H e) rfl hq ha fun h4 => h3 (by have := congrArg Prod.fst h4; rwa [bank_bare] at this))
    filter_upwards [((cont_side e a).comp continuous_subtype_val).continuousAt.eventually_ne h1] with z' h2
    exact Subtype.ext (by show lam _ = lam _; rw [key _ z'.2 h2, key _ z.2 h1])
  join := fun z => by
    obtain ⟨C, h1, h2, h3, h4⟩ := join_line' H z.2
    refine ⟨Subtype.val ⁻¹' C, pre_conn h1 h2, h3, ?_⟩
    rw [← preimage_inter, h4]
    ext q
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end MoT.S27OB
