import MoT.S33P4C

/-!
# Piece 33.J1, part H: the exterior disks are disconnected in the order of the list (deterministic)

The real bank of a piece is an interval of the ray which ends at the point of disconnection (`bank_end`). So the piece which comes first on the ray is
disconnected first (`close_lt`). The order on the ray is the order on the wall, because the contacts of a simple chord with the ray are met in their order
(`first_lt`). The list is ordered by the time of its left wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.S29N0 MoT.Zip MoT.S28C1 MoT.S33P4
open IGBlueprint.Lib.N5_3Fin (Good shore contacts contact_order)
open IGBlueprint.Lib.N3_2 (heightOf)

variable {a : Stage} {c : Curve} {e : Side} {p p' : Piece} {b b' : Sweep}

/-- **The real bank of a piece ends at the point of disconnection, and has no gap before it.** -/
theorem bank_end (hE : Ext c e p) (hb : IsBubble a e (pt ⁻¹' p.U) b)
    {α x₀ : ℝ} (hF : EqOn p.F (b.F ∘ atInfinity (affChart α x₀)) (closure half)) {v : ℝ} (hv : v ∈ seen p e) :
    ∃ β, 0 ≤ β ∧ e.sign * v < β ∧ ((e.sign * β : ℝ) : ℂ) = a.η (closeCap a (pt ⁻¹' p.U)) ∧
      ∀ w, e.sign * v < e.sign * w → e.sign * w < β → w ∈ seen p e := by
  obtain ⟨x, hx, hv⟩ := hv
  obtain ⟨⟨-, -, h1⟩, h0, h01, h2, -, -, hi, hf⟩ := hE.piece.2 e
  have h3 : p.F pole = pt (a.η (closeCap a (pt ⁻¹' p.U))) := (hF N4_5.pole_mem_closure_half).trans hb.root
  rw [ext_self] at h1 hf
  obtain ⟨y, my, hy⟩ := S13C0.ray_run e
  have h4 : p.b e ≠ 1 := fun h4 => by
    rw [h3, h4, S12E1.ray_one] at h1; exact OnePoint.coe_ne_infty _ h1
  have h5 : p.b e ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt h01, lt_of_le_of_ne h2 h4⟩
  have hu : p.u e x ∈ Ioo (p.a e) (p.b e) := hi ▸ mem_image_of_mem _ hx
  have h6 : p.u e x ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hu.1, hu.2.trans_le h2⟩
  have h7 := hf x hx
  rw [(hy _ h6).2, hv] at h7
  have h8 : e.sign * v = y (p.u e x) := by rw [S33P4.realPt_inj h7, sign_cancel]
  refine ⟨y (p.b e), (hy _ h5).1.le, h8 ▸ my h6 h5 hu.2, ?_, fun w hw hw' => ?_⟩
  · rw [h3, (hy _ h5).2] at h1; exact (S33P4.pt_inj h1).symm
  · have hw0 : 0 < e.sign * w := (h8 ▸ (hy _ h6).1).trans hw
    obtain ⟨u, hu1, hu2⟩ := S12E1.ray_time (s := e) (z := realPt w) (subset_closure ⟨w, hw0, rfl⟩)
    have hu0 : u ≠ 0 := fun h => by
      rw [h, S12E1.ray_zero, show pt 0 = realPt 0 by simp [realPt]] at hu2
      rw [← S33P4.realPt_inj hu2, mul_zero] at hw0; exact lt_irrefl _ hw0
    have hu1' : u ≠ 1 := fun h => by
      rw [h, S12E1.ray_one] at hu2; exact OnePoint.coe_ne_infty _ hu2.symm
    have hu3 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu1.1 (Ne.symm hu0), lt_of_le_of_ne hu1.2 hu1'⟩
    have h9 : e.sign * w = y u := by
      have := (hy _ hu3).2; rw [hu2] at this; rw [S33P4.realPt_inj this, sign_cancel]
    rw [h8, h9, my.lt_iff_lt h6 hu3] at hw
    rw [h9, my.lt_iff_lt hu3 h5] at hw'
    obtain ⟨x', hx', hx2⟩ : u ∈ p.u e '' Ioi 0 := hi ▸ ⟨hu.1.trans hw, hw'⟩
    exact ⟨x', hx', by rw [hf x' hx', hx2, hu2]⟩

/-- **The piece which comes first on the ray is disconnected first.** -/
theorem close_lt (hd : Drives a c) (hE : Ext c e p) (hE' : Ext c e p') (hb : IsBubble a e (pt ⁻¹' p.U) b) (hb' : IsBubble a e (pt ⁻¹' p'.U) b')
    {α x₀ α' x₀' : ℝ} (hF : EqOn p.F (b.F ∘ atInfinity (affChart α x₀)) (closure half))
    (hF' : EqOn p'.F (b'.F ∘ atInfinity (affChart α' x₀')) (closure half)) (hU : p.U ≠ p'.U) {v v' : ℝ} (hv : v ∈ seen p e) (hv' : v' ∈ seen p' e)
    (hlt : e.sign * v < e.sign * v') (hn : (v : ℂ) ∉ range a.η) (hn' : (v' : ℂ) ∉ range a.η) :
    closeCap a (pt ⁻¹' p.U) < closeCap a (pt ⁻¹' p'.U) := by
  obtain ⟨β, -, h1, h2, h3⟩ := bank_end hE hb hF hv
  obtain ⟨β', h0', h1', h2', -⟩ := bank_end hE' hb' hF' hv'
  have h4 : β ≤ e.sign * v' := not_lt.1 fun h4 => hU <|
    comp_unique (N9_8.isClosed_trace c) hE.outer.1 hE'.outer.1 (fun h => hn' ((real_trace hd).1 h)) (hE.seen_ray (h3 v' hlt h4)).2 (hE'.seen_ray hv').2
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h5 | h5
  · rw [← h5, ← h2'] at h2
    have h6 : e.sign * β = e.sign * β' := by exact_mod_cast h2
    have h7 := congrArg (e.sign * ·) h6
    simp only [sign_cancel] at h7
    linarith
  · have h6 := off_outer hd (comp_plane hd hE.outer.1).2 (not_le.2 h5) (r := e.sign * v) (hE.seen_ray hv).1
      (by rw [sign_cancel]; exact closure_plane (by rw [(comp_plane hd hE.outer.1).1]; exact (hE.seen_ray hv).2)) (by rw [sign_cancel]; exact hn)
    have h7 := le_outer hd e (closeCap a (pt ⁻¹' p'.U)) h0' (h2' ▸ mem_image_of_mem _ ⟨zero_le, le_rfl⟩)
    linarith

theorem seen_lt (hE : Ext c e p) (hE' : Ext c e p') (h : p.a e < p'.a e) : ∃ v ∈ seen p e, ∃ v' ∈ seen p' e, e.sign * v < e.sign * v' := by
  obtain ⟨y, my, hy⟩ := S13C0.ray_run e
  have key : ∀ {q : Piece}, Ext c e q → ∀ u ∈ Ioo (q.a e) (q.b e), u ∈ Ioo (0 : ℝ) 1 ∧ e.sign * y u ∈ seen q e := fun {q} hq u hu => by
    obtain ⟨-, h0, -, h2, -, -, hi, hf⟩ := hq.piece.2 e
    rw [ext_self] at hf
    have h3 : u ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hu.1, hu.2.trans_le h2⟩
    obtain ⟨x, hx, rfl⟩ : u ∈ q.u e '' Ioi 0 := hi ▸ hu
    exact ⟨h3, x, hx, by rw [hf x hx, (hy _ h3).2]⟩
  have h1 := (hE.piece.2 e).2.2.1
  have h1' := (hE'.piece.2 e).2.2.1
  have m1 : p.a e < min (p.b e) (p'.a e) := lt_min h1 h
  have m2 := min_le_left (p.b e) (p'.a e)
  have m3 := min_le_right (p.b e) (p'.a e)
  obtain ⟨k1, k2⟩ := key hE ((p.a e + min (p.b e) (p'.a e)) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨k1', k2'⟩ := key hE' ((p'.a e + p'.b e) / 2) ⟨by linarith, by linarith⟩
  exact ⟨_, k2, _, k2', by rw [sign_cancel, sign_cancel]; exact my k1 k1' (by linarith)⟩

/-- **The order on the wall is the order on the ray.** -/
theorem first_lt (hE : Ext c e p) (hE' : Ext c e p') (h : p.a .left < p'.a .left) : p.a e < p'.a e := by
  suffices h1 : p.a e.opp < p'.a e.opp → p.a e < p'.a e by
    cases e
    · exact h
    · exact h1 h
  intro h
  have key : ∀ {q : Piece}, Ext c e q → (rayCurve e).run (q.a e) = (For.wall c e).run (q.a e.opp) ∧ q.a e ∈ Icc (0 : ℝ) 1 ∧
      q.a e.opp ∈ contacts e (For.wall c e) := fun {q} hq => by
    obtain ⟨⟨-, h1, -⟩, h0, h01, h2, -⟩ := hq.piece.2 e
    obtain ⟨⟨-, g1, -⟩, g0, g01, g2, -⟩ := hq.piece.2 e.opp
    rw [ext_self] at h1
    rw [ext_opp] at g1
    have h3 : q.a e ∈ Icc (0 : ℝ) 1 := ⟨h0, h01.le.trans h2⟩
    refine ⟨h1.symm.trans g1, h3, ⟨g0, g01.le.trans g2⟩, ?_⟩
    show (For.wall c e).run (q.a e.opp) ∈ shore e
    rw [← g1, h1]; exact S12E1.ray_mem_shore e h3
  obtain ⟨k1, k2, k3⟩ := key hE
  obtain ⟨k1', k2', k3'⟩ := key hE'
  have h4 : heightOf ((For.wall c e).run (p.a e.opp)) < heightOf ((For.wall c e).run (p'.a e.opp)) :=
    contact_order (S28C3.wall_good hE.shape e) k3 k3' h
  rw [← k1, ← k1'] at h4
  exact ((S12E1.ray_height e).lt_iff_lt k2 k2').1 h4

end MoT.S33J1
