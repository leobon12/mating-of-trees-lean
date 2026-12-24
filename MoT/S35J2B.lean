import MoT.Sk35Def
import MoT.S33J1A

/-!
# Piece 35.J2, part B: the two-sided path, and the roots of the disks (deterministic)

* `jump_above`, `jump_zero`, `jump_below`: the jumps of the two-sided path of a code.
* `circle_root`, `low_root`: the root of a disk of a forest is the contour point at its disconnection and at its first encounter, on any background.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J2

open MoT.For MoT.Zip MoT.Sk35 MoT.Lev

/-! ## The jumps of the two-sided path -/

section Two
variable {Y G : ℝ≥0 → ℝ}

theorem two_below {t : ℝ} (ht : t < 0) : twoPath Y G t = Function.leftLim G (-t).toNNReal := ite_eq_right (not_le.2 ht)

theorem two_above (u : ℝ≥0) : twoPath Y G u = Y u :=
  (ite_eq_left (NNReal.coe_nonneg u)).trans (by rw [Real.toNNReal_coe])

theorem jump_above (hY : IsCadlag Y) {u : ℝ≥0} (hu : 0 < u) : Lev.jump (twoPath Y G) (u : ℝ) = Lev.jump Y u := by
  have hu' : (0 : ℝ) < u := hu
  have h1 : Tendsto (fun t : ℝ => t.toNNReal) (𝓝[<] (u : ℝ)) (𝓝[<] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_real_toNNReal.tendsto (u : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (u : ℝ)))
      rwa [Real.toNNReal_coe] at this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have := (Real.toNNReal_lt_toNNReal_iff hu').2 ht
      rwa [Real.toNNReal_coe] at this
  have h2 : Tendsto (twoPath Y G) (𝓝[<] (u : ℝ)) (𝓝 (Function.leftLim Y u)) := by
    refine ((hY.tendsto_nhdsLT_leftLim u).comp h1).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hu'] with t ht
    exact (ite_eq_left ht.1.le).symm
  rw [Lev.jump, Lev.jump, leftLim_eq_of_tendsto h2, two_above]

theorem jump_zero (hG : IsCadlag G) (hY0 : Y 0 = 0) (hG0 : G 0 = 0) : Lev.jump (twoPath Y G) 0 = 0 := by
  have h1 := leftLim_leftLim hG 0 (g := twoPath Y G) fun t ht => two_below ht
  rw [NNReal.coe_zero, neg_zero, hG0] at h1
  have h2 := two_above (Y := Y) (G := G) 0
  rw [NNReal.coe_zero, hY0] at h2
  rw [Lev.jump, h1, h2, sub_zero]

theorem jump_below (hG : IsCadlag G) {v : ℝ≥0} (hv : 0 < v) : Lev.jump (twoPath Y G) (-(v : ℝ)) = -Lev.jump G v := by
  have h1 := leftLim_leftLim hG v (g := twoPath Y G) fun t ht => two_below ht
  have h2 : -(v : ℝ) < 0 := neg_lt_zero.2 hv
  rw [Lev.jump, h1, two_below h2, neg_neg, Real.toNNReal_coe, Lev.jump, neg_sub]

end Two

/-! ## The roots of the disks of a forest -/

section Root
variable {γ : ℝ} {s : Side} {F : Forest γ s}

/-- The perimeters of the chosen charts are the sizes of the jumps. -/
def Sized (F : Forest γ s) : Prop := ∀ v ∈ Lev.jumps F.path, perim γ (F.disk v).rep = Lev.jump F.path v

theorem Sized.ends (hF : Sized F) (v : ℝ≥0) {u : ℝ} (hu : u = 0 ∨ u = Lev.jump F.path v) : F.onCircle v u = pole := by
  unfold Forest.onCircle
  split_ifs with hv
  · have h0 : 0 < Lev.jump F.path v := hv
    have h1 : rootLen γ (F.disk v).rep univ = ENNReal.ofReal (Lev.jump F.path v) := by
      have h2 : (rootLen γ (F.disk v).rep univ).toReal = Lev.jump F.path v := hF v hv
      rw [← h2, ENNReal.ofReal_toReal]
      intro h3; rw [h3, ENNReal.toReal_top] at h2; exact h0.ne h2
    have e1 : bdryPt γ (F.disk v).rep 0 = pole := ite_eq_right fun h => lt_irrefl _ h.1
    have e2 : bdryPt γ (F.disk v).rep (Lev.jump F.path v) = pole := ite_eq_right fun h => absurd h.2 (by rw [h1]; exact lt_irrefl _)
    rcases hu with rfl | rfl <;> cases s <;> simp [Side.select, e1, e2]
  · rfl

/-- The root is reached at the disconnection of the disk. -/
theorem circle_root (r : RawChain HField) (hF : Sized F) (hx : IsCadlag F.path) (hc : IsLooptreeCore F.path) {v : ℝ≥0} (hv : v ∈ jumps F.path) :
    diskPt γ r F v pole = contourPt γ r F (circleTime F.path v 0) := by
  have h0 : 0 < Lev.jump F.path v := hv
  have h := S33J1.pass hc hv ⟨le_rfl, h0.le⟩
  have e1 : lineCoord F.path (circleTime F.path v 0) = lineCoord F.path v := by
    rw [lineCoord, lineCoord, h.inf_old hx le_rfl (S33J1.jump_pos hv)]
  have e2 : F.vec (circleTime F.path v 0) = Function.update (F.vec v) v pole := by
    funext q
    by_cases hq : q = v
    · subst hq; rw [Function.update_self, Forest.vec, h.height_self hx le_rfl, hF.ends _ (.inl rfl)]
    · rw [Function.update_of_ne hq, Forest.vec, Forest.vec, h.height_other hx le_rfl hq]
  unfold contourPt diskPt
  rw [e1, e2]

/-- The root is met at the first encounter. -/
theorem low_root (r : RawChain HField) (hF : Sized F) {v : ℝ≥0} (hv : v ∈ jumps F.path) : diskPt γ r F v pole = contourPt γ r F v := by
  have h0 : 0 < Lev.jump F.path v := hv
  have h1 : height F.path v v = Lev.jump F.path v := by
    unfold height infOn
    rw [ite_eq_right (lt_irrefl v), Icc_self, image_singleton, csInf_singleton]
    exact max_eq_left h0.le
  have e2 : Function.update (F.vec v) v pole = F.vec v := by
    rw [Function.update_eq_self_iff, Forest.vec, h1, hF.ends _ (.inr rfl)]
  unfold contourPt diskPt
  rw [e2]

end Root

end MoT.S35J2
