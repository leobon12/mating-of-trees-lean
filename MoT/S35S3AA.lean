import MoT.S33J1A
import MoT.S31B4C
import MoT.ZipTests
import MoT.ZipCode

/-!
# Piece 35.S3a, part A: the contour at a passage time, and the supremum of (slidepass) (deterministic)

* `circle_at`: over any chain, the contour of a forest at the passage time of the height `u` of the circle `v` is the point `u` of this circle.
* `line_at`: over a chain with a bead, the contour at the passage time `τ_y` of the line is the place `y` of the bank.
* `jump_above`, `jump_below`: the jumps of the two-sided path. `sup_above`: the supremum over `ℝ` is that over `[0,∞)` if the latter set is not empty.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S3A

open MoT.For MoT.Zip MoT.S33J1

variable {γ : ℝ} {s : Side} {x : ℝ≥0 → ℝ} {v : ℝ≥0} {u y : ℝ}

/-- The passage of a good path at the height `u` of the circle of `v`. -/
theorem circle_time (hx : Lev.IsGoodPath x) (hu : u ∈ Icc 0 (Lev.jump x v)) : Pass x v u (Lev.circleTime x v u) := by
  set m := Function.leftLim x v + u with hm
  have hxv : m ≤ x v := by have h1 : Lev.jump x v = x v - Function.leftLim x v := rfl; linarith [hu.2]
  set τ := Lev.circleTime x v u with hτ
  have hne : {t | v ≤ t ∧ x t < m}.Nonempty := by
    by_contra h
    refine hx.unbdd ?_
    obtain ⟨b, hb⟩ := bdd hx.cadlag 0 v
    refine ⟨min b m, ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases le_total t v with h1 | h1
    · exact (min_le_left _ _).trans (hb ⟨t, ⟨zero_le, h1⟩, rfl⟩)
    · by_contra ht
      exact h ⟨t, h1, (not_le.1 ht).trans_le (min_le_right _ _)⟩
  have hle0 : v ≤ τ := le_csInf hne fun q hq => hq.1
  have hbefore : ∀ q ∈ Ico v τ, m ≤ x q := fun q hq => by
    by_contra h
    exact notMem_of_lt_csInf hq.2 (OrderBot.bddBelow _) ⟨hq.1, not_le.1 h⟩
  refine ⟨hle0, hbefore, le_antisymm ?_ ?_⟩
  · by_contra h
    rw [not_le] at h
    have h1 : ∀ᶠ t in 𝓝[>] τ, m < x t := (hx.cadlag.isRightContinuous τ).eventually (lt_mem_nhds h)
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
    obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt hne hb
    have h3 : τ ≤ t := csInf_le (OrderBot.bddBelow _) ht
    rcases h3.lt_or_eq with h2 | h2
    · have h4 : m < x t := hb' ⟨h2, htb⟩
      exact lt_asymm ht.2 h4
    · rw [h2] at h; exact lt_asymm ht.2 h
  · rcases hle0.eq_or_lt with h0 | h0
    · rw [← h0]; exact hxv
    · exact (le_left hx.cadlag h0 hbefore).trans (sub_nonneg.1 (hx.up τ))

/-- **The contour on a circle**, over any chain. -/
theorem circle_at (ch : RawChain HField) {F : Forest γ s} (hx : Lev.IsGoodPath F.path) (hv : v ∈ Lev.jumps F.path) (hu : u ∈ Icc 0 (Lev.jump F.path v)) :
    contourPt γ ch F (Lev.circleTime F.path v u) = diskPt γ ch F v (F.onCircle v u) := by
  have h := circle_time hx hu
  have e1 : Lev.lineCoord F.path (Lev.circleTime F.path v u) = Lev.lineCoord F.path v := by
    rw [Lev.lineCoord, Lev.lineCoord, h.inf_old hx.cadlag hu.1 (jump_pos hv)]
  have e2 : F.vec (Lev.circleTime F.path v u) = Function.update (F.vec v) v (F.onCircle v u) := by
    funext r
    by_cases hr : r = v
    · subst hr; rw [Function.update_self, Forest.vec, h.height_self hx.cadlag hu.1]
    · rw [Function.update_of_ne hr, Forest.vec, Forest.vec, h.height_other hx.cadlag hu.1 hr]
  unfold contourPt diskPt
  rw [e1, e2]

/-- The height `0` of a circle is its root. -/
theorem onCircle_zero {F : Forest γ s} (hs : ∀ r ∈ Lev.jumps F.path, rootLen γ (F.disk r).rep univ ≤ ENNReal.ofReal (Lev.jump F.path r)) (r : ℝ≥0) :
    F.onCircle r 0 = pole := by
  unfold Forest.onCircle
  split_ifs with hr
  · rw [sub_zero]
    unfold bdryPt
    cases s
    · exact ite_eq_right fun h => absurd (hs r hr) (not_le.2 h.2)
    · exact ite_eq_right fun h => lt_irrefl _ h.1
  · rfl

/-- **The contour on the line**, over a chain with a bead. -/
theorem line_at {ch : RawChain HField} {i : ℕ} (hi : (ch i).isSome) {F : Forest γ s} (hx : Lev.IsGoodPath F.path)
    (hs : ∀ r ∈ Lev.jumps F.path, rootLen γ (F.disk r).rep univ ≤ ENNReal.ofReal (Lev.jump F.path r)) (hy : 0 ≤ y) :
    contourPt γ ch F (Lev.lineTime F.path y) = (0, bankVec γ ch s.opp y, fun _ _ => pole) := by
  have hv : F.vec (Lev.lineTime F.path y) = fun _ => pole := by
    funext r; unfold Forest.vec; rw [S31B4.line_height hx hy, onCircle_zero hs]
  have hb : onBank γ ch s.opp y = (0, bankVec γ ch s.opp y) := ite_eq_right fun h => by rw [h i] at hi; exact absurd hi (by simp)
  unfold contourPt
  rw [hv, S31B4.line_coord hx hy, hb]
  simp

/-- The passage times of the line increase strictly. -/
theorem line_strict (hx : Lev.IsGoodPath x) {y y' : ℝ} (hy : 0 ≤ y) (h : y < y') : Lev.lineTime x y < Lev.lineTime x y' := by
  have h1 := (S31B4.line_time hx hy).1
  obtain ⟨h2, h3, -⟩ := S31B4.line_time hx (hy.trans h.le)
  rcases lt_trichotomy (Lev.lineTime x y) (Lev.lineTime x y') with h4 | h4 | h4
  · exact h4
  · rw [h4, h2] at h1; linarith
  · have := (S31B4.line_time hx hy).2.1 _ h4
    rw [h2] at this; linarith

/-! ## The two-sided path -/

variable {n X : ℝ≥0 → ℝ} {p : ℝ → ℝ}

theorem jump_above (hn : IsCadlag n) (hp : ∀ t : ℝ, 0 ≤ t → p t = n t.toNNReal) {τ : ℝ≥0} (hτ : 0 < τ) : Lev.jump p τ = Lev.jump n τ := by
  have h0 : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have h1 : Tendsto p (𝓝[<] (τ : ℝ)) (𝓝 (Function.leftLim n τ)) := by
    have h2 : Tendsto Real.toNNReal (𝓝[<] (τ : ℝ)) (𝓝[<] τ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_real_toNNReal.tendsto (τ : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (τ : ℝ)))
        rwa [Real.toNNReal_coe] at this
      · filter_upwards [Ioo_mem_nhdsLT h0] with t ht
        exact NNReal.coe_lt_coe.1 (by rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2)
    refine ((hn.tendsto_nhdsLT_leftLim τ).comp h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h0] with t ht
    exact (hp t ht.1.le).symm
  unfold Lev.jump
  rw [leftLim_eq_of_tendsto h1, hp _ h0.le, Real.toNNReal_coe]

theorem jump_below (hX : IsCadlag X) (hp : ∀ t < 0, p t = Function.leftLim X (-t).toNNReal) (hv : 0 < v) :
    -Lev.jump p (-(v : ℝ)) = Lev.jump X v := by
  unfold Lev.jump
  rw [Zip.leftLim_leftLim hX v hp, hp _ (by simpa using hv), neg_neg, Real.toNNReal_coe]; ring

/-- The supremum over `ℝ` is the supremum over `[0,∞)`, if there is a point there. -/
theorem sup_above (hp : ∀ t : ℝ, 0 ≤ t → p t = n t.toNNReal) {τ : ℝ≥0} {m : ℝ} (hne : {w | w < τ ∧ n w < m}.Nonempty) :
    sSup {t : ℝ | t < τ ∧ p t < m} = (sSup {w : ℝ≥0 | w < τ ∧ n w < m} : ℝ≥0) := by
  have hp' : ∀ w : ℝ≥0, p w = n w := fun w => by rw [hp _ (NNReal.coe_nonneg w), Real.toNNReal_coe]
  have hb : BddAbove {w : ℝ≥0 | w < τ ∧ n w < m} := ⟨τ, fun w hw => hw.1.le⟩
  have hb' : BddAbove {t : ℝ | t < τ ∧ p t < m} := ⟨τ, fun w hw => hw.1.le⟩
  have hne' : {t : ℝ | t < τ ∧ p t < m}.Nonempty := by
    obtain ⟨w, h1, h2⟩ := hne
    exact ⟨w, NNReal.coe_lt_coe.2 h1, by rw [hp']; exact h2⟩
  refine le_antisymm (csSup_le hne' fun t ht => ?_) ?_
  · rcases lt_or_ge t 0 with h | h
    · exact h.le.trans (NNReal.coe_nonneg _)
    · have h1 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ h
      rw [← h1]
      exact NNReal.coe_le_coe.2 (le_csSup hb ⟨NNReal.coe_lt_coe.1 (by rw [h1]; exact ht.1), by rw [← hp _ h]; exact ht.2⟩)
  · rw [NNReal.coe_sSup]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact le_csSup hb' ⟨NNReal.coe_lt_coe.2 hw.1, by rw [hp']; exact hw.2⟩

/-- A supremum which is a positive time is one over a set which is not empty. -/
theorem nonempty_of_sup {S : Set ℝ≥0} (h : 0 < sSup S) : S.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.1 hn, csSup_empty] at h
  exact lt_irrefl _ h

/-- **The passage below the last minimum**: if `p ≥ p τ + d` on `[0, τ)`, and `m < p τ + d` is negative, the supremum is minus the passage time of
the line of the other forest. -/
theorem sup_below (hX : IsCadlag X) (h0 : X 0 = 0) (hub : {t | X t < -y}.Nonempty) (hy : 0 < y) (hp0 : p 0 = 0)
    (hp : ∀ t < 0, p t = Function.leftLim X (-t).toNNReal) {τ : ℝ≥0} (hm : ∀ t : ℝ, 0 ≤ t → t < τ → -y ≤ p t) :
    sSup {t : ℝ | t < τ ∧ p t < -y} = -(Lev.lineTime X y : ℝ) := by
  have hl : Function.leftLim X 0 = 0 := by rw [leftLim_eq_of_eq_bot _ (by simp), h0]
  have hS : {t : ℝ | t < τ ∧ p t < -y} = {t : ℝ | t < -((0 : ℝ≥0) : ℝ) ∧ p t < p (-((0 : ℝ≥0) : ℝ)) + -y} := by
    ext t
    simp only [mem_ofPred_eq, NNReal.coe_zero, neg_zero, hp0, zero_add]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨h.1.trans_le τ.2, h.2⟩⟩
    by_contra h1
    exact not_lt.2 (hm t (not_lt.1 h1) h.1) h.2
  have hT : {t : ℝ≥0 | (0 : ℝ≥0) ≤ t ∧ X t < Function.leftLim X 0 + -y} = {t | X t < -y} := by
    ext t; simp [hl]
  have hj : -y < Lev.jump X 0 := by unfold Lev.jump; rw [hl, h0]; linarith
  rw [hS, Zip.slidepass_below hX hj (by rw [hT]; exact hub) (Y := p) fun t ht => ?_]
  · unfold Lev.circleTime Lev.lineTime; rw [hT]
  · rcases ht.lt_or_eq with h | rfl
    · exact hp t h
    · rw [hp0, neg_zero, Real.toNNReal_zero, hl]

end MoT.S35S3A
