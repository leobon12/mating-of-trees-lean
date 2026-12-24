import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import IGBlueprint.S53Dual
import MoT.S32L3B
import MoT.S27F6G
import MoT.S33J1A
import MoT.Sk28Def
import MoT.Sk31Def

/-!
# Piece 31.B1, part S: the shifted forest (deterministic)

`F' = shiftForest u F`: jumps, passage times of circles, and contour points of `F'` in terms of those of `F`. `shift_visit`: two times which are
joined in the pair of shifted forests are joined, after the shift, in the pair of forests.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S31B1

open MoT.For MoT.Lev MoT.Sk28 MoT.Sk31

variable {γ : ℝ} {s : Side} {F : Forest γ s} {u v w a b r : ℝ≥0}

theorem shift_path (t : ℝ≥0) : (shiftForest u F).path t = F.path (u + t) - F.path u := rfl

theorem shift_img (a b : ℝ≥0) : (shiftForest u F).path '' Icc a b = (fun y => y - F.path u) '' (F.path '' Icc (u + a) (u + b)) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨u + t, ⟨add_le_add_right ht.1 u, add_le_add_right ht.2 u⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have h1 : u + (t - u) = t := add_tsub_cancel_of_le (le_self_add.trans ht.1)
    exact ⟨t - u, ⟨le_tsub_of_add_le_left ht.1, tsub_le_iff_left.2 ht.2⟩, by rw [shift_path, h1]⟩

theorem shift_inf (hF : IsGoodPath F.path) (hab : a ≤ b) : infOn (shiftForest u F).path a b = infOn F.path (u + a) (u + b) - F.path u := by
  unfold infOn
  rw [shift_img]
  exact ((OrderIso.subRight (F.path u)).map_csInf' ⟨_, mem_image_of_mem _ (left_mem_Icc.2 (add_le_add_right hab u))⟩ (S33J1.bdd hF.cadlag _ _)).symm

theorem shift_jump (hF : IsGoodPath F.path) (hr : 0 < r) : jump (shiftForest u F).path r = jump F.path (u + r) := S32L3.shift_jump hF.cadlag u hr

theorem shift_pos (hr : r ∈ jumps (shiftForest u F).path) : 0 < r := S33J1.jump_pos hr

theorem shift_jumps (hF : IsGoodPath F.path) (hr : 0 < r) : r ∈ jumps (shiftForest u F).path ↔ u + r ∈ jumps F.path := by
  show 0 < Lev.jump (shiftForest u F).path r ↔ 0 < Lev.jump F.path (u + r); rw [shift_jump hF hr]

theorem shift_disk (hr : r ∈ jumps (shiftForest u F).path) : (shiftForest u F).disk r = F.disk (u + r) := ite_eq_left hr

theorem shift_left (hF : IsGoodPath F.path) (hr : 0 < r) : Function.leftLim (shiftForest u F).path r = Function.leftLim F.path (u + r) - F.path u := by
  have h := shift_jump (u := u) hF hr
  unfold Lev.jump at h
  rw [shift_path] at h
  linarith

theorem shift_height (hF : IsGoodPath F.path) (hr : 0 < r) (t : ℝ≥0) : height (shiftForest u F).path r t = height F.path (u + r) (u + t) := by
  unfold height
  simp only [add_lt_add_iff_left]
  split_ifs with h
  · rfl
  · rw [shift_inf hF (not_lt.1 h), shift_left hF hr]
    congr 1; ring

/-- **The passage times of the circles.** -/
theorem shift_circle (hF : IsGoodPath F.path) (hr : 0 < r) (H : ℝ) (hne : ∃ t, u + r ≤ t ∧ F.path t < Function.leftLim F.path (u + r) + H) :
    circleTime F.path (u + r) H = u + circleTime (shiftForest u F).path r H := by
  have key : ∀ t, (r ≤ t ∧ (shiftForest u F).path t < Function.leftLim (shiftForest u F).path r + H) ↔
      (u + r ≤ u + t ∧ F.path (u + t) < Function.leftLim F.path (u + r) + H) := fun t => by
    rw [shift_left hF hr, shift_path, add_le_add_iff_left]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have h0 : ∀ t, u + r ≤ t → u + (t - u) = t := fun t ht => add_tsub_cancel_of_le (le_self_add.trans ht)
  obtain ⟨t₀, h1, h2⟩ := hne
  have hne' : {t | r ≤ t ∧ (shiftForest u F).path t < Function.leftLim (shiftForest u F).path r + H}.Nonempty :=
    ⟨t₀ - u, (key _).2 (by rw [h0 _ h1]; exact ⟨h1, h2⟩)⟩
  apply le_antisymm
  · rw [← tsub_le_iff_left]
    refine le_csInf hne' fun t ht => ?_
    rw [tsub_le_iff_left]
    exact csInf_le (OrderBot.bddBelow _) ((key t).1 ht)
  · refine le_csInf ⟨t₀, h1, h2⟩ fun t ht => ?_
    rw [← h0 t ht.1]
    exact add_le_add_right (csInf_le (OrderBot.bddBelow {t | r ≤ t ∧ (shiftForest u F).path t < Function.leftLim (shiftForest u F).path r + H})
      ((key _).2 (by rw [h0 t ht.1]; exact ht))) u

theorem shift_on (hF : IsGoodPath F.path) (hr : 0 < r) (y : ℝ) : (shiftForest u F).onCircle r y = F.onCircle (u + r) y := by
  unfold Forest.onCircle
  by_cases h : r ∈ jumps (shiftForest u F).path
  · rw [ite_eq_left h, ite_eq_left ((shift_jumps hF hr).1 h), shift_disk h, shift_jump hF hr]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((shift_jumps hF hr).2 h')]

theorem shift_vec (hF : IsGoodPath F.path) (hr : 0 < r) (t : ℝ≥0) : (shiftForest u F).vec t r = F.vec (u + t) (u + r) := by
  show (shiftForest u F).onCircle r _ = F.onCircle (u + r) _
  rw [shift_on hF hr, shift_height hF hr]

/-- **Two times with the same contour point after `u`.** -/
theorem shift_contour (hF : IsGoodPath F.path) (h : contourPt γ bare (shiftForest u F) v = contourPt γ bare (shiftForest u F) w) :
    contourPt γ bare F (u + v) = contourPt γ bare F (u + w) := by
  rw [S27F6.contourPt_eq, S27F6.contourPt_eq, S27F6.pos_ext] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hm : ∀ t, infOn F.path u (u + t) = F.path u - lineCoord (shiftForest u F).path t := fun t => by
    rw [lineCoord, shift_inf hF zero_le, add_zero]; ring
  have h3 : infOn F.path u (u + v) = infOn F.path u (u + w) := by rw [hm, hm, h1]
  refine ⟨?_, fun r => ?_⟩
  · rw [lineCoord, lineCoord, S27F6.inf_split hF zero_le (le_self_add : u ≤ u + v), S27F6.inf_split hF zero_le (le_self_add : u ≤ u + w), h3]
  · rcases le_or_gt r u with hr | hr
    · show F.onCircle r _ = F.onCircle r _
      congr 1
      unfold height
      rw [ite_eq_right (not_lt.2 (hr.trans le_self_add)), ite_eq_right (not_lt.2 (hr.trans le_self_add)),
        S27F6.inf_split hF hr (le_self_add : u ≤ u + v), S27F6.inf_split hF hr (le_self_add : u ≤ u + w), h3]
    · obtain ⟨r', hr', rfl⟩ : ∃ r', 0 < r' ∧ r = u + r' := ⟨r - u, tsub_pos_of_lt hr, (add_tsub_cancel_of_le hr.le).symm⟩
      rw [← shift_vec hF hr', ← shift_vec hF hr', h2]

theorem shift_visit {F F' : (s : Side) → Forest γ s} (hF : ∀ s, IsGoodPath (F s).path) (hF' : ∀ s, F' s = shiftForest u (F s)) {v w : ℝ≥0}
    (h : Relation.EqvGen (SameVisit F') v w) : Relation.EqvGen (SameVisit F) (u + v) (u + w) := by
  induction h with
  | rel v w h =>
    obtain ⟨s, h⟩ := h
    rw [hF'] at h
    exact .rel _ _ ⟨s, shift_contour (hF s) h⟩
  | refl v => exact .refl _
  | symm v w _ h => exact .symm _ _ h
  | trans v w z _ _ h h' => exact .trans _ _ _ h h'

end MoT.S31B1
