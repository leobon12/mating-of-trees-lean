import MoT.S28K1P
import IGBlueprint.Lib.N81_1FinRsv

/-!
# Piece 28.K1, proof, part 17: a line between two sheets

`Mid a b`: the line `b` runs between `a` and its next sheet and has no common arc with them. The projected line `pj b` crosses every
piece of the slit plane of `pj a` once, and its part in the piece is the traversal of the lens (`Mid.cross_iff`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below lineArc Icc_cases pk lineArc_mid)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (proper_deck below_trans)

variable {a b c : Passage} {l : Lens} {p : Piece} {e i ea ia ec ic : ℝ → ℝ} {S S' : ℝ}

/-! ### Dense times in the half-plane -/

theorem grw_clocked {F : ℝ → Sph} {φ : ℝ → ℝ} (h : N62_7Fin.Clocked F φ)
    (hd : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ w ∈ Ioo u v, F w ∈ half) : Grw (Curve.ofFun F) := by
  intro v₀ v₁ h0 h1 h2
  obtain ⟨m₁, a1, a2⟩ := exists_between h1
  obtain ⟨m₂, a3, a4⟩ := exists_between a2
  obtain ⟨w₁, hw₁, e₁⟩ := h.surj (show m₁ ∈ Icc (0:ℝ) 1 from ⟨h0.trans a1.le, (a2.trans_le h2).le⟩)
  obtain ⟨w₂, hw₂, e₂⟩ := h.surj (show m₂ ∈ Icc (0:ℝ) 1 from ⟨h0.trans (a1.trans a3).le, a4.le.trans h2⟩)
  have hw : w₁ < w₂ := by
    by_contra! hn
    have := h.mono hw₂ hw₁ hn
    rw [e₁, e₂] at this; exact absurd a3 (not_lt.2 this)
  obtain ⟨w, hw', hF⟩ := hd w₁ w₂ hw₁.1 hw hw₂.2
  have hwI : w ∈ Icc (0:ℝ) 1 := ⟨hw₁.1.trans hw'.1.le, hw'.2.le.trans hw₂.2⟩
  have k1 := h.mono hw₁ hwI hw'.1.le
  have k2 := h.mono hwI hw₂ hw'.2.le
  rw [e₁] at k1; rw [e₂] at k2
  exact ⟨φ w, ⟨a1.trans_le k1, k2.trans_lt a4⟩, by rw [h.run w hwI]; exact hF⟩

/-- The chord in another scale. -/
theorem dil_chord {d : Curve} (hd : IsChord half (pt 0) pole d) (hg : Grw d) {r : ℝ} (hr : 0 < r) :
    IsChord half (pt 0) pole (d.map (dilation r)) ∧ Grw (d.map (dilation r)) := by
  have hc : ContinuousOn (fun t => dilation r (d.run t)) (Icc 0 1) :=
    ((N61_1.continuous_dilation hr.ne').comp (N17_2Window.continuous_run d)).continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hc
  refine ⟨⟨hφ.start.trans ?_, hφ.finish.trans ?_, hφ.trace.subset.trans ?_⟩, grw_clocked hφ fun u v h0 h h1 => ?_⟩
  · show dilation r (d.run 0) = _
    rw [show d.run 0 = pt 0 from hd.1]; show pt ((r:ℂ) * 0) = _; rw [mul_zero]
  · show dilation r (d.run 1) = _
    rw [show d.run 1 = pole from hd.2.1]; rfl
  · rintro _ ⟨t, ht, rfl⟩
    exact dil_cl hr (hd.2.2 ⟨t, ht, rfl⟩)
  · obtain ⟨w, hw, h⟩ := hg u v h0 h h1
    exact ⟨w, hw, dil_half hr h⟩

/-- **Which chord is the crossing of a piece**: in the scale of its chart the chord `d` which the chart of the lens maps to the part of the
curve `C`. -/
theorem cross_iff (hS : Sec a c) (cc : Clk c ec ic) (ca : Clk a ea ia) (hp : IsPiece planeRegion (wal a c) p) (hi : l.incident a c)
    (hU : p.U = proj '' points l.dom) :
    ∃ r > 0, ∀ C d : Curve, IsChord half (pt 0) pole d → Grw d → d.map (prc l) = C.inBlock (proj '' points l.dom) →
      ∀ x, IsCrossing p C x ↔ x = d.map (dilation r) := by
  obtain ⟨s₀, s₁, t₀, t₁, hC⟩ := hS.str.cof hi
  obtain ⟨⟨r, hr, hF⟩, -⟩ := piece_chart hS cc ca hp hi hU hC
  have hr' := inv_pos.2 hr
  refine ⟨r⁻¹, hr', fun C d hd hg hm => ?_⟩
  obtain ⟨q1, q2⟩ := dil_chord hd hg hr'
  have hE : Extended p.F half p.U := (hp.2 .left).1.1
  have hmap : (d.map (dilation r⁻¹)).map p.F = C.inBlock p.U := by
    rw [hU, ← hm, N15_8Fin.cmap_comp hd.2.2 (N61_1.continuous_dilation hr'.ne').continuousOn (dil_cl hr') hE.2]
    refine Root811.Piece.cmap_congr fun x hx => ?_
    rw [comp_apply, hF _ (dil_cl hr' (hd.2.2 hx)), dil_inv hr]
  refine fun x => ⟨fun h => ?_, fun h => h ▸ ⟨q1, hmap⟩⟩
  refine cancel hE.2 hE.1.2.2.1.injOn hE.1.2.2.1.mapsTo (fun x hx h => piece_bdry hp hx h) (fun y => ?_) h.1.1 q1.1 h.1.2.2 q1.2.2 q2
    (h.2.trans hmap.symm)
  refine ((prc_fibre hS.str hi y).preimage (PocketExist.injective_dil hr)).mono ?_
  rintro x ⟨hx, e⟩
  exact ⟨dil_cl hr hx, (hF x hx).symm.trans e⟩

/-! ### The middle line -/

/-- The line `b` runs between `a` and its next sheet, without common arcs. -/
structure Mid (a b : Passage) : Prop where
  ab : Str a b
  ba : Str b (a.translate 1)

theorem mid_of {x : DirectedPair} (h : orderedLifts a b x) : Mid a b := by
  obtain ⟨la, lb, h1, h2, n1, n2⟩ := N77_2Fin.core_of_ordered h
  have lc := proper_deck la 1
  refine ⟨⟨la, lb, h1, h2, n1, fun u v huv hs => ?_⟩, ⟨lb, lc, h2, below_trans la lb h1 1, n2, fun u v huv hs => ?_⟩⟩
  · obtain ⟨u', v', h, hs'⟩ := Shr.swap lb la ⟨u, v, huv, hs⟩
    exact n1 u' v' h hs'
  · obtain ⟨u', v', h, hs'⟩ := Shr.swap lc lb ⟨u, v, huv, hs⟩
    exact n2 u' v' h hs'

namespace Mid

variable (M : Mid a b)
include M

theorem sec : Sec a (a.translate 1) := by
  have la := M.ab.la
  have lc := proper_deck la 1
  have key : ¬ Shr a.pos (deck 1 ∘ a.pos) := fun h => by
    obtain ⟨u, v, huv, hs⟩ := h.squeeze la M.ab.lc lc M.ab.h1 M.ab.h2
    exact M.ab.na u v huv hs
  exact ⟨⟨la, lc, M.ab.h1.trans M.ab.h2, Below.refl _, fun u v huv hs => key ⟨u, v, huv, hs⟩,
    fun u v huv hs => key (Shr.swap lc la ⟨u, v, huv, hs⟩)⟩, .inr ⟨OrderIso.refl ℝ, rfl⟩⟩

theorem mem_gap {x : ℝ} (h1 : b.pos x ∉ range a.pos) (h2 : b.pos x ∉ range (deck 1 ∘ a.pos)) : b.pos x ∈ a.gapRegion (a.translate 1) :=
  ⟨by_contra fun h => h1 (N29_5Fin.mem_range_of_notMem M.ab.la h (M.ab.h1.up M.ab.lc x)),
    by_contra fun h => h2 (N29_5Fin.mem_range_of_notMem M.ba.lc (M.ab.h2.down M.ab.lc x) h)⟩

/-- The middle line leaves the other lines at a dense set of times. -/
theorem free {u v : ℝ} (huv : u < v) : ∃ x ∈ Ioo u v, b.pos x ∈ a.gapRegion (a.translate 1) := by
  by_contra! hn
  have hd : ∀ x ∈ Ioo u v, b.pos x ∈ range a.pos ∨ b.pos x ∈ range (deck 1 ∘ a.pos) := fun x hx => by
    by_contra! h
    exact hn x hx (M.mem_gap h.1 h.2)
  by_cases h : ∀ x ∈ Ioo u v, b.pos x ∈ range (deck 1 ∘ a.pos)
  · obtain ⟨u', h1, h2⟩ := exists_between huv
    obtain ⟨v', h3, h4⟩ := exists_between h2
    refine M.ba.na u' v' h3 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x ⟨h1.trans_le hx.1, hx.2.trans_lt h4⟩
  · push Not at h
    obtain ⟨x, hx, hxn⟩ := h
    have ho : IsOpen (b.pos ⁻¹' (range (deck 1 ∘ a.pos))ᶜ ∩ Ioo u v) :=
      ((N29_9Fin.line_embedding M.ba.lc).isClosed_range.isOpen_compl.preimage M.ab.lc.cont).inter isOpen_Ioo
    obtain ⟨v', hv', hs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one x)).1 (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨hxn, hx⟩))
    obtain ⟨w, hw, hw'⟩ := exists_between (show x < v' from hv')
    refine M.ab.nc x w hw ?_
    rintro _ ⟨y, hy, rfl⟩
    have := hs ⟨hy.1, hy.2.trans_lt hw'⟩
    exact (hd y this.2).resolve_right this.1

end Mid

/-- The times of the middle line in a lens. -/
structure Tms (b : Passage) (l : Lens) (S S' : ℝ) : Prop where
  h0 : S ∈ Icc (0:ℝ) 1
  h1 : S' ∈ Icc (0:ℝ) 1
  lt : S < S'
  en : l.entry = pt (lineArc b.pos S)
  ex : l.exit = pt (lineArc b.pos S')
  sub : ∀ t ∈ Icc S S', pt (lineArc b.pos t) ∈ closure l.room
  off : ∀ t ∈ Icc (0:ℝ) 1, pt (lineArc b.pos t) ∈ closure l.room → t ∈ Icc S S'

theorem exists_tms (hb : ProperLine b.pos) (hv : l.valid) (hq : l.crosses b.packedLine) : ∃ S S', Tms b l S S' := by
  obtain ⟨hp, htr, -⟩ := hq
  obtain ⟨S, hS, hSe⟩ := N29_5Fin.packed_point hb hp.1
  obtain ⟨S', hS', hSe'⟩ := N29_5Fin.packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe, hSe'] at hp; exact (N29_5Fin.precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => N29_7Fin.entry_ne_exit hv (by rw [hSe, hSe', h])
  have ht : (b.packedLine.between l.entry l.exit).trace = pt '' (lineArc b.pos '' Icc S S') := by
    rw [hSe, hSe', (N29_5Fin.between_eq hb hS hS' hlt).1]
  refine ⟨S, S', hS, hS', hlt, hSe, hSe', fun t h => ?_, fun t h h' => ?_⟩
  · have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by rw [ht]; exact ⟨_, ⟨t, h, rfl⟩, rfl⟩
    rw [htr] at h1; exact h1.2
  · have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [htr]; exact ⟨by rw [N29_5Fin.packed_trace hb]; exact ⟨_, ⟨t, h, rfl⟩, rfl⟩, h'⟩
    rw [ht] at h1
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h1
    exact N29_5Fin.lineArc_injOn hb ⟨hS.1.trans hs.1, hs.2.trans hS'.2⟩ h (OnePoint.coe_injective e) ▸ hs

end MoT.S28K1
