import MoT.S33P4C

/-!
# Piece 29.N3b, part B: the bank of a piece meets the other boundary curve in no inner point (deterministic)

`mid_off`: a point of the bank `s` of a piece between the walls is not on the wall of the other side. `ext_off`: a point of the glued bank of an
exterior piece is not on the ray of its side. Both follow from the common order of the contacts and from the injectivity of the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S29N3B

open MoT.For MoT.S28C1 MoT.S33P4
open IGBlueprint.Lib.N5_3Fin (Good shore contacts contact_order)
open IGBlueprint.Lib.N3_2 (heightOf)

variable {c : Curve} {e : Side} {p : Piece}

theorem run_first {W : Curve} (hW : W.Simple) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : W.firstTime {W.run u} = u := N47_4Fin.first_simple hW hu

/-- `precedes` on a simple curve, in times. -/
theorem prec_iff {W : Curve} (hW : W.Simple) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    W.precedes (W.run u) (W.run v) ↔ u ≤ v := by
  unfold Curve.precedes
  rw [run_first hW hu, run_first hW hv]
  exact ⟨fun h => h.2.2, fun h => ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, h⟩⟩

/-- **Contacts of the two walls have the same order on both.** -/
theorem contact_walls (h : WallShape c) {u v u' v' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hv' : v' ∈ Icc (0 : ℝ) 1) (e1 : (wall c .left).run u = (wall c .right).run u') (e2 : (wall c .left).run v = (wall c .right).run v') :
    u < v ↔ u' < v' := by
  have gL := S28C3.wall_good h .left
  have gR := S28C3.wall_good h .right
  obtain ⟨-, -, -, -, hord, -⟩ := h.order
  have key : ∀ {W : Curve}, Good W → ∀ {x y : Sph}, x ≠ y → (W.precedes x y ↔ (changeEnds W).precedes (exH y) (exH x)) := fun {W} hW x y hxy => by
    refine ⟨fun h1 => (arc_ex hW h1 hxy).1, fun h1 => ?_⟩
    have h2 := (arc_ex (N6_5Fin.good_changeEnds hW) h1 (fun h3 => hxy (exH.injective h3).symm)).1
    rwa [N6_5.changeEnds_changeEnds, exH_exH, exH_exH] at h2
  have mem : ∀ {W : Curve} {x : Sph}, x ∈ W.trace → exH x ∈ (changeEnds W).trace := fun {W x} hx => by
    rw [N6_6Pocket.trace_changeEnds]; exact mem_image_of_mem _ hx
  have tr : ∀ {W : Curve} {w : ℝ}, w ∈ Icc (0 : ℝ) 1 → W.run w ∈ W.trace := fun hw => ⟨_, hw, rfl⟩
  by_cases huv : u = v
  · subst huv
    have : u' = v' := gR.1 hu' hv' (e1.symm.trans e2)
    simp [this]
  have hne : (wall c .left).run u ≠ (wall c .left).run v := fun h1 => huv (gL.1 hu hv h1)
  have huv' : u' ≠ v' := fun h1 => hne (by rw [e1, e2, h1])
  have h1 : (wall c .left).precedes ((wall c .left).run u) ((wall c .left).run v) ↔
      (wall c .right).precedes ((wall c .left).run u) ((wall c .left).run v) := by
    rw [key gL hne, key gR hne]
    refine (hord _ ⟨mem ?_, mem (tr hv)⟩ _ ⟨mem ?_, mem (tr hu)⟩).symm
    · rw [e2]; exact tr hv'
    · rw [e1]; exact tr hu'
  rw [prec_iff gL.1 hu hv] at h1
  rw [e1, e2, prec_iff gR.1 hu' hv'] at h1
  constructor
  · exact fun h2 => lt_of_le_of_ne (h1.1 h2.le) huv'
  · exact fun h2 => lt_of_le_of_ne (h1.2 h2.le) huv

theorem contact_side (h : WallShape c) (s : Side) {u v u' v' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hv' : v' ∈ Icc (0 : ℝ) 1) (e1 : (wall c s).run u = (wall c s.opp).run u') (e2 : (wall c s).run v = (wall c s.opp).run v') :
    u < v ↔ u' < v' := by
  cases s
  · exact contact_walls h hu hv hu' hv' e1 e2
  · exact (contact_walls h hu' hv' hu hv e1.symm e2.symm).symm

theorem sign_inj {s : Side} {z z' : ℝ} (hz : 0 < z) (hz' : 0 < z') : s.sign * z ≠ s.opp.sign * z' := by
  rw [opp_sign]; cases s <;> simp only [Side.sign] <;> intro h <;> linarith

/-- The general step: curves `A`, `B` along the two banks of a chart which is injective, with contacts in one order. -/
theorem bank_off {A B : Curve} {s : Side} (hF : InjOn p.F (closure half))
    (mA : ChordChart p.F p.U (A.run (p.a s)) (A.run (p.b s))) (rA : RunsAlong p.F s A (p.a s) (p.b s) (p.u s))
    (mB : ChordChart p.F p.U (B.run (p.a s.opp)) (B.run (p.b s.opp))) (rB : RunsAlong p.F s.opp B (p.a s.opp) (p.b s.opp) (p.u s.opp))
    (ho : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1, A.run u = B.run u' → A.run v = B.run v' →
      (u < v ↔ u' < v')) {z : ℝ} (hz : 0 < z) : p.F (realPt (s.sign * z)) ∉ B.trace := by
  rintro ⟨u', hu', e1⟩
  obtain ⟨a0, ab, b1, -, -, ia, fa⟩ := rA
  obtain ⟨a0', ab', b1', -, -, ib, fb⟩ := rB
  have hu : p.u s z ∈ Ioo (p.a s) (p.b s) := ia ▸ mem_image_of_mem _ hz
  have hcl := fun r => N9_8.realPt_mem_closure_half r
  rw [fa z hz] at e1
  have mu : p.u s z ∈ Icc (0 : ℝ) 1 := ⟨a0.trans hu.1.le, hu.2.le.trans b1⟩
  have h1 := (ho (p.a s) ⟨a0, ab.le.trans b1⟩ _ mu (p.a s.opp) ⟨a0', ab'.le.trans b1'⟩ u' hu' (mA.2.1.symm.trans mB.2.1) e1.symm).1 hu.1
  have h2 := (ho _ mu (p.b s) ⟨a0.trans ab.le, b1⟩ u' hu' (p.b s.opp) ⟨a0'.trans ab'.le, b1'⟩ e1.symm (mA.2.2.symm.trans mB.2.2)).1 hu.2
  obtain ⟨z', hz', e2⟩ : u' ∈ p.u s.opp '' Ioi 0 := ib ▸ ⟨h1, h2⟩
  have h3 : p.F (realPt (s.sign * z)) = p.F (realPt (s.opp.sign * z')) := by rw [fa z hz, fb z' hz', e2, e1]
  exact sign_inj hz hz' (realPt_inj (hF (hcl _) (hcl _) h3))

/-- **Pieces between the walls.** -/
theorem mid_off (h : WallShape c) (hp : IsPiece half (wall c) p) (s : Side) {z : ℝ} (hz : 0 < z) :
    p.F (realPt (s.sign * z)) ∉ (wall c s.opp).trace :=
  bank_off (S28C3.piece_inj h hp) (hp.2 s).1 (hp.2 s).2 (hp.2 s.opp).1 (hp.2 s.opp).2
    (fun _ hu _ hv _ hu' _ hv' e1 e2 => contact_side h s hu hv hu' hv' e1 e2) hz

/-! ## Exterior pieces -/

theorem ext_inj (h : Ext c e p) : InjOn p.F (closure half) := by
  have h1 : IsComp (half \ (wall c e).trace) p.U := (((h.shape.isWall e).2.2.2 p.U).2 h.outer).1
  obtain ⟨q, hq, hU⟩ := S28C3.comp_pocket (S28C3.wall_good h.shape e) h1
  exact chart_inj (h.piece.2 e).1.1 (hU ▸ hq.2.2.2.2.1) h.sub

theorem opp_opp (e : Side) : e.opp.opp = e := by cases e <;> rfl

theorem ext_off (h : Ext c e p) {z : ℝ} (hz : 0 < z) : p.F (realPt (e.opp.sign * z)) ∉ shore e := by
  have hg := S28C3.wall_good h.shape e
  have h1 := h.piece.2 e.opp
  have h2 := h.piece.2 e
  rw [ext_opp] at h1
  rw [ext_self] at h2
  intro hs
  obtain ⟨v, hv, hv'⟩ := S12E1.ray_time hs
  refine bank_off (A := wall c e) (B := rayCurve e) (ext_inj h) h1.1 h1.2 ?_ ?_ ?_ hz ⟨v, hv, hv'⟩
  · rw [opp_opp]; exact h2.1
  · rw [opp_opp]; exact h2.2
  · intro u hu v hv u' hu' v' hv' e1 e2
    have m1 : u ∈ contacts e (wall c e) := ⟨hu, by show _ ∈ shore e; rw [e1]; exact S12E1.ray_mem_shore e hu'⟩
    have m2 : v ∈ contacts e (wall c e) := ⟨hv, by show _ ∈ shore e; rw [e2]; exact S12E1.ray_mem_shore e hv'⟩
    have k1 := (contact_order hg).lt_iff_lt m1 m2
    have k2 := (S12E1.ray_height e).lt_iff_lt hu' hv'
    simp only [Function.comp_apply, e1, e2] at k1
    exact k1.symm.trans k2

/-- **The glued bank of an exterior piece lies in `ℍ`**, if the wall misses the opposite ray. -/
theorem ext_inside (h : Ext c e p) (hm : ∀ y ∈ e.opp.ray, realPt y ∉ (wall c e).trace) {z : ℝ} (hz : 0 < z) :
    p.F (realPt (e.opp.sign * z)) ∈ half := by
  have hs : e.sign * (e.opp.sign * z) < 0 := by
    have : e.sign * e.sign = 1 := S29N0.sign_sq e
    rw [opp_sign, show e.sign * (-e.sign * z) = -z from by linear_combination (-z) * this]; linarith
  have hw := h.wall hs
  have h1 := ext_off h hz
  have h2 : p.F (realPt (e.opp.sign * z)) ∈ closure half := (S28C3.wall_good h.shape e).2.2.2 hw
  rcases OnePoint.ne_infty_iff_exists.1 (show p.F (realPt (e.opp.sign * z)) ≠ pole from fun h3 => h1 (h3 ▸ N14_1.pole_mem_closure_ray e)) with ⟨w, e1⟩
  have h3 : 0 ≤ w.im := N1_1.mem_closure_half (by rw [show pt w = _ from e1]; exact h2)
  rcases h3.lt_or_eq with h4 | h4
  · exact ⟨w, h4, e1⟩
  exfalso
  have e2 : p.F (realPt (e.opp.sign * z)) = realPt w.re := by
    rw [← e1]; exact congrArg pt (Complex.ext rfl (by simpa using h4.symm))
  rcases lt_trichotomy (e.sign * w.re) 0 with h5 | h5 | h5
  · exact hm w.re (by show 0 < e.opp.sign * w.re; rw [opp_sign]; linarith) (e2 ▸ hw)
  · have h6 := sign_cancel e w.re
    rw [h5, mul_zero] at h6
    exact h1 (by rw [e2, ← h6]; exact N14_1.zero_mem_closure_ray e)
  · exact h1 (by rw [e2]; exact subset_closure ⟨w.re, h5, rfl⟩)

/-- **The free bank of an exterior piece** is not on the wall. -/
theorem ext_free (h : Ext c e p) {z : ℝ} (hz : 0 < z) : p.F (realPt (e.sign * z)) ∉ (wall c e).trace := by
  have hg := S28C3.wall_good h.shape e
  have h1 := h.piece.2 e.opp
  have h2 := h.piece.2 e
  rw [ext_opp] at h1
  rw [ext_self] at h2
  refine bank_off (A := rayCurve e) (B := wall c e) (ext_inj h) h2.1 h2.2 h1.1 h1.2 ?_ hz
  intro u' hu' v' hv' u hu v hv e1 e2
  have m1 : u ∈ contacts e (wall c e) := ⟨hu, by show _ ∈ shore e; rw [← e1]; exact S12E1.ray_mem_shore e hu'⟩
  have m2 : v ∈ contacts e (wall c e) := ⟨hv, by show _ ∈ shore e; rw [← e2]; exact S12E1.ray_mem_shore e hv'⟩
  have k1 := (contact_order hg).lt_iff_lt m1 m2
  have k2 := (S12E1.ray_height e).lt_iff_lt hu' hv'
  simp only [Function.comp_apply, ← e1, ← e2] at k1
  exact k2.symm.trans k1

end MoT.S29N3B
