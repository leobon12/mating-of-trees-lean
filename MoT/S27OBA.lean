import MoT.S27F6G

/-!
# Piece 27.O1b, part A: the projections to the disks are locally constant, on every glued space (deterministic)

`r` is any background chain and `F` any forests; the forest `G` of side `s` is regular. `loc`: off the closed disk of a jump `v` of `G` the coordinate of
that disk is locally constant on the glued space `pts γ r F`. This is read from the coordinates: a point which is not on the disk differs from the root of
the disk in another coordinate, and each such difference fixes the coordinate of `v` (`off_bank`, `off_side`, `off_circle`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6

variable {γ : ℝ} {s : Side} {r : RawChain HField} {F : Forests γ} {G : Forest γ s} {v a t : ℝ≥0} {p : Pos}

theorem onCircle_zero (H : Reg G) (v : ℝ≥0) : G.onCircle v 0 = pole := by
  unfold Forest.onCircle
  split_ifs with hv
  · rw [bdryPt_eq]
    cases s
    · show bp _ (jump G.path v - 0) = pole
      rw [sub_zero]; exact (H.disk v hv).bp_end
    · exact bp_zero
  · rfl

theorem vec_off (hv : v ∉ jumps G.path) (t : ℝ≥0) : G.vec t v = pole := by
  show G.onCircle v _ = pole
  unfold Forest.onCircle
  exact ite_eq_right hv

theorem vec_zero (H : Reg G) : G.vec 0 = fun _ => pole := funext fun v => by
  by_cases hv : v ∈ jumps G.path
  · show G.onCircle v _ = pole
    rw [height_before (jump_pos_time hv), onCircle_zero H]
  · exact vec_off hv 0

theorem contourPt_side (t : ℝ≥0) : (contourPt γ r G t).2.2 s = G.vec t := by
  show Function.update (fun (_ : Side) (_ : ℝ≥0) => pole) s (G.vec t) s = _
  rw [Function.update_self]

theorem diskPt_side (v : ℝ≥0) (w : Sph) : (diskPt γ r G v w).2.2 s = Function.update (G.vec v) v w := by
  show Function.update (fun (_ : Side) (_ : ℝ≥0) => pole) s _ s = _
  rw [Function.update_self]

theorem contourPt_other {e : Side} (he : e ≠ s) (t : ℝ≥0) : (contourPt γ r G t).2.2 e = fun _ => pole := by
  show Function.update (fun (_ : Side) (_ : ℝ≥0) => pole) s _ e = _
  rw [Function.update_of_ne he]

theorem diskPt_other {e : Side} (he : e ≠ s) (v : ℝ≥0) (w : Sph) : (diskPt γ r G v w).2.2 e = fun _ => pole := by
  show Function.update (fun (_ : Side) (_ : ℝ≥0) => pole) s _ e = _
  rw [Function.update_of_ne he]

/-- The coordinates of a point of the glued space on the side `s`. -/
theorem side_cases (hG : F s = some G) (hp : p ∈ pts γ r F) :
    (∃ t, p = contourPt γ r G t) ∨ (∃ v ∈ jumps G.path, ∃ z : ℂ, 0 < z.im ∧ p = diskPt γ r G v (pt z)) ∨ p.2.2 s = fun _ => pole := by
  rcases hp with rfl | ((⟨i, z, hi, -, rfl⟩ | ⟨S, hS, rfl⟩) | ⟨e, G', t, hG', rfl⟩) | ⟨e, G', v, z, hG', hv, hz, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)
  · by_cases h : e = s
    · subst h
      rw [hG] at hG'
      obtain rfl := Option.some.inj hG'
      exact Or.inl ⟨t, rfl⟩
    · exact Or.inr (Or.inr (contourPt_other (Ne.symm h) _))
  · by_cases h : e = s
    · subst h
      rw [hG] at hG'
      obtain rfl := Option.some.inj hG'
      exact Or.inr (Or.inl ⟨v, hv, z, hz, rfl⟩)
    · exact Or.inr (Or.inr (diskPt_other (Ne.symm h) _ _))

theorem diskPt_at (v : ℝ≥0) (w : Sph) : (diskPt γ r G v w).2.2 s v = w := by rw [diskPt_side, Function.update_self]

theorem diskPt_ne {w : Sph} (h : a ≠ v) : (diskPt γ r G v w).2.2 s a = G.vec v a := by rw [diskPt_side, Function.update_of_ne h]

/-! ## A difference in one coordinate fixes the others -/

theorem vec_bank (H : Reg G) (hv : v ∈ jumps G.path) (h : lineCoord G.path t ≠ lineCoord G.path v) : G.vec t v = pole := by
  rcases (height_nonneg G.path v t).eq_or_lt with h1 | h1
  · show G.onCircle v _ = pole
    rw [← h1, onCircle_zero H]
  · exact absurd (inside H.path hv h1).2.1 h

theorem vec_circle (H : Reg G) (hv : v ∈ jumps G.path) (ha : a ∈ jumps G.path) (hav : a ≠ v) (h : G.vec t a ≠ G.vec v a) : G.vec t v = G.vec a v := by
  rcases lt_or_gt_of_ne hav with h1 | h1
  · have h2 : G.vec a v = pole := by
      show G.onCircle v _ = pole
      rw [height_before h1, onCircle_zero H]
    rcases (height_nonneg G.path v t).eq_or_lt with h3 | h3
    · rw [h2]
      show G.onCircle v _ = pole
      rw [← h3, onCircle_zero H]
    · refine absurd ?_ h
      show G.onCircle a _ = G.onCircle a _
      rw [(inside H.path hv h3).2.2 a h1]
  · have h2 : G.vec v a = pole := by
      show G.onCircle a _ = pole
      rw [height_before h1, onCircle_zero H]
    rcases (height_nonneg G.path a t).eq_or_lt with h3 | h3
    · refine absurd ?_ h
      rw [h2]
      show G.onCircle a _ = pole
      rw [← h3, onCircle_zero H]
    · show G.onCircle v _ = G.onCircle v _
      rw [(inside H.path ha h3).2.2 v h1]

theorem off_bank (H : Reg G) (hG : F s = some G) (hp : p ∈ pts γ r F) (hv : v ∈ jumps G.path)
    (h : (p.1, p.2.1) ≠ onBank γ r s.opp (lineCoord G.path v)) : p.2.2 s v = pole := by
  rcases side_cases hG hp with ⟨t, rfl⟩ | ⟨v', hv', z, hz, rfl⟩ | h1
  · rw [contourPt_side]
    exact vec_bank H hv fun h1 => h (by rw [← h1]; rfl)
  · have h1 : v ≠ v' := fun h1 => h (by rw [h1]; rfl)
    rw [diskPt_ne h1]
    exact vec_bank H hv fun h1 => h (by rw [← h1]; rfl)
  · rw [h1]

theorem off_side {e : Side} (he : e ≠ s) (hG : F s = some G) (hp : p ∈ pts γ r F) (h : p.2.2 e a ≠ pole) : p.2.2 s v = pole := by
  rcases side_cases hG hp with ⟨t, rfl⟩ | ⟨v', hv', z, hz, rfl⟩ | h1
  · exact absurd (congrFun (contourPt_other he _) a) h
  · exact absurd (congrFun (diskPt_other he _ _) a) h
  · rw [h1]

theorem off_circle (H : Reg G) (hG : F s = some G) (hp : p ∈ pts γ r F) (hv : v ∈ jumps G.path) (hav : a ≠ v) (h : p.2.2 s a ≠ G.vec v a) :
    p.2.2 s v = G.vec a v := by
  have ha : a ∈ jumps G.path := by
    by_contra ha
    rw [vec_off ha] at h
    rcases side_cases hG hp with ⟨t, rfl⟩ | ⟨v', hv', z, hz, rfl⟩ | h1
    · rw [contourPt_side, vec_off ha] at h; exact h rfl
    · rw [diskPt_ne (fun h1 => ha (by rw [h1]; exact hv')), vec_off ha] at h; exact h rfl
    · rw [h1] at h; exact h rfl
  rcases side_cases hG hp with ⟨t, rfl⟩ | ⟨v', hv', z, hz, rfl⟩ | h1
  · rw [contourPt_side] at h ⊢
    exact vec_circle H hv ha hav h
  · by_cases h1 : a = v'
    · subst h1
      rw [diskPt_ne hav.symm]
    · rw [diskPt_ne h1] at h
      have h2 : v ≠ v' := fun h2 => h (by rw [h2])
      rw [diskPt_ne h2]
      exact vec_circle H hv ha hav h
  · rw [h1] at h ⊢
    rw [← vec_zero H] at h ⊢
    exact vec_circle H hv ha hav h

/-! ## Locally constant -/

theorem cont_side (e : Side) (a : ℝ≥0) : Continuous fun p : Pos => p.2.2 e a :=
  (continuous_apply a).comp ((continuous_apply e).comp (continuous_snd.comp continuous_snd))

/-- Off the closed disk of `v` the coordinate of `v` is locally constant. -/
theorem loc (H : Reg G) (hG : F s = some G) (hp : p ∈ pts γ r F) (hv : v ∈ jumps G.path) (h : p ≠ diskPt γ r G v (p.2.2 s v)) :
    ∀ᶠ p' in 𝓝 p, p' ∈ pts γ r F → p'.2.2 s v = p.2.2 s v := by
  by_cases h1 : (p.1, p.2.1) = onBank γ r s.opp (lineCoord G.path v)
  swap
  · have hc : Continuous fun p : Pos => (p.1, p.2.1) := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    filter_upwards [hc.continuousAt.eventually_ne h1] with p' h2 h3
    rw [off_bank H hG h3 hv h2, off_bank H hG hp hv h1]
  by_cases h2 : ∃ e a, e ≠ s ∧ p.2.2 e a ≠ pole
  · obtain ⟨e, a, he, h2⟩ := h2
    filter_upwards [(cont_side e a).continuousAt.eventually_ne h2] with p' h3 h4
    rw [off_side he hG h4 h3, off_side he hG hp h2]
  by_cases h3 : ∃ a, a ≠ v ∧ p.2.2 s a ≠ G.vec v a
  · obtain ⟨a, ha, h3⟩ := h3
    filter_upwards [(cont_side s a).continuousAt.eventually_ne h3] with p' h4 h5
    rw [off_circle H hG h5 hv ha h4, off_circle H hG hp hv ha h3]
  push Not at h2 h3
  refine absurd ?_ h
  obtain ⟨p1, p2, p3⟩ := p
  have e1 : p1 = (onBank γ r s.opp (lineCoord G.path v)).1 := congrArg Prod.fst h1
  have e2 : p2 = (onBank γ r s.opp (lineCoord G.path v)).2 := congrArg Prod.snd h1
  refine Prod.ext e1 (Prod.ext e2 (funext fun e => funext fun a => ?_))
  by_cases he : e = s
  · subst he
    by_cases ha : a = v
    · subst ha; exact (diskPt_at _ _).symm
    · rw [diskPt_ne ha]; exact h3 a ha
  · rw [diskPt_other he]
    exact h2 e a he

end MoT.S27OB
