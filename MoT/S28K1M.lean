import MoT.S28K1L
import MoT.S28K1I
import MoT.S28K1K

/-!
# Piece 28.K1, proof, part 12: the crossings, the order and the lift

`Dat`: a path through the lenses with all clocks. `Dat.crossing_iff`: the crossing of a piece is the reversed chord of its lens, in the scale
of the chart. `Dat.order`: the three orders of the pieces agree. `Dat.oneLift`: one lift with its two walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below lineArc Icc_cases pk)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls mem_clH ofReal_clH half_mem exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N74_3Fin (fr fr_fun turn_clock)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {e i ec ic ea ia : ℝ → ℝ} {l : Lens} {p : Piece}

/-- A path through the lenses of a sector, with the clocks of the outward curve and of the two walls. -/
structure Dat (a c : Passage) (T : Set Lens) (B : Lens → Curve) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) (e i ec ic ea ia : ℝ → ℝ) : Prop where
  run : Run a c T B φ S
  sec : Sec a c
  grw : ∀ l ∈ T, Grw (B l)
  ock : Ock S e i
  cc : Clk c ec ic
  ca : Clk a ea ia

theorem exists_dat (H : Run a c T B φ S) (hS : Sec a c) (hg : ∀ l ∈ T, Grw (B l)) : ∃ e i ec ic ea ia, Dat a c T B φ S e i ec ic ea ia := by
  obtain ⟨e, i, h1⟩ := exists_ock H
  obtain ⟨ec, ic, h2⟩ := exists_clk H.str.lc
  obtain ⟨ea, ia, h3⟩ := exists_clk H.str.la
  exact ⟨e, i, ec, ic, ea, ia, H, hS, hg, h1, h2, h3⟩

theorem dil_inv {r : ℝ} (hr : 0 < r) (x : Sph) : dilation r (dilation r⁻¹ x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((r:ℂ) * (((r⁻¹ : ℝ) : ℂ) * w)) = pt w
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

/-- The reversed chord is a chord in the half-plane at a dense set of times. -/
theorem fr_props {b : Curve} (hb : Chd b) (hg : Grw b) {r : ℝ} (hr : 0 < r) :
    IsChord half (pt 0) pole (fr r b) ∧ Grw (fr r b) := by
  obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := turn_clock hb hr
  refine ⟨⟨?_, ?_, ?_⟩, fun v₀ v₁ hv₀ hv hv₁ => ?_⟩
  · refine (h6 0 i0).trans ?_
    rw [h4, hb.fn, N33_1Fin.exchange_pole]; show pt ((r:ℂ) * 0) = _; rw [mul_zero]
  · refine (h6 1 i1).trans ?_
    rw [h5, hb.st, N33_1Fin.exchange_zero]; rfl
  · rintro _ ⟨v, hv, rfl⟩
    rw [h6 v hv]
    exact dil_cl hr (exch_closure (hb.sub ⟨_, h3 hv, rfl⟩))
  · have m0 : v₀ ∈ Icc (0:ℝ) 1 := ⟨hv₀, hv.le.trans hv₁⟩
    have m1 : v₁ ∈ Icc (0:ℝ) 1 := ⟨hv₀.trans hv.le, hv₁⟩
    obtain ⟨w, hw, hwh⟩ := hg (θ v₁) (θ v₀) (h3 m1).1 (h1 m0 m1 hv) (h3 m0).2
    obtain ⟨v, hv', rfl⟩ := intermediate_value_Ioo' hv.le (h2.mono (Icc_subset_Icc hv₀ hv₁)) hw
    refine ⟨v, hv', ?_⟩
    rw [h6 v ⟨hv₀.trans hv'.1.le, hv'.2.le.trans hv₁⟩]
    exact dil_half hr (N17_2Raw.mapsTo_exchange_half hwh)

/-- The boundary of the half-plane is mapped to the walls. -/
theorem piece_bdry {A : Side → Curve} {K : Region} (hp : IsPiece K A p) {x : Sph} (hx : x ∈ closure half) (h : p.F x ∈ p.U) : x ∈ half := by
  obtain ⟨⟨w, hw, h1⟩, h2⟩ := hp
  have hsub : p.U ⊆ K \ ((A .left).trace ∪ (A .right).trace) := h1 ▸ connectedComponentIn_subset _ _
  have hn : ∀ s : Side, p.F x ∉ (A s).trace := fun s hs => (hsub h).2 (by cases s <;> [exact .inl hs; exact .inr hs])
  have hray : ∀ (s : Side) (y : ℝ), 0 < y → p.F (realPt (s.sign * y)) ∈ (A s).trace := fun s y hy => by
    obtain ⟨-, q1, q2, q3, -, -, q6, q7⟩ := h2 s
    have : p.u s y ∈ Ioo (p.a s) (p.b s) := q6 ▸ mem_image_of_mem _ hy
    exact ⟨_, ⟨q1.trans this.1.le, this.2.le.trans q3⟩, (q7 y hy).symm⟩
  obtain ⟨⟨-, e0, e1⟩, q1, q2, q3, -⟩ := h2 .left
  induction x using OnePoint.rec with
  | infty => exact (hn .left (e1 ▸ ⟨_, ⟨q1.trans q2.le, q3⟩, rfl⟩)).elim
  | coe z =>
    have hz : 0 ≤ z.im := N1_1.mem_closure_half hx
    rcases hz.eq_or_lt with h0 | h0
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h0.symm
      rcases lt_trichotomy z.re 0 with h3 | h3 | h3
      · have := hray .left (-z.re) (by linarith)
        rw [show realPt (Side.left.sign * -z.re) = OnePoint.some z by rw [hzr]; simp [realPt, pt, Side.sign]] at this
        exact (hn _ this).elim
      · have hz0 : z = 0 := by rw [hzr, h3]; rfl
        subst hz0
        exact (hn .left (e0 ▸ ⟨_, ⟨q1, q2.le.trans q3⟩, rfl⟩)).elim
      · have := hray .right z.re h3
        rw [show realPt (Side.right.sign * z.re) = OnePoint.some z by rw [hzr]; simp [realPt, pt, Side.sign]] at this
        exact (hn _ this).elim
    · exact ⟨z, h0, rfl⟩

namespace Dat

variable (D : Dat a c T B φ S e i ec ic ea ia)
include D

theorem piece_of (hp : IsPiece planeRegion (wal a c) p) : ∃ l ∈ T, p.U = proj '' points l.dom := by
  obtain ⟨l, hi, h⟩ := piece_lens D.sec D.cc D.ca hp
  obtain ⟨l', hl', h'⟩ := D.run.all l hi
  exact ⟨l', hl', h' ▸ h⟩

/-- **The crossing of a piece** is the reversed chord of its lens. -/
theorem crossing_iff (hp : IsPiece planeRegion (wal a c) p) (hl : l ∈ T) (hU : p.U = proj '' points l.dom) :
    ∃ r > 0, (∀ z ∈ closure half, p.F z = prc l (dilation r z)) ∧ ∀ b, IsCrossing p (out S) b ↔ b = fr r⁻¹ (B l) := by
  have hi := D.run.inc l hl
  obtain ⟨s₀, s₁, t₀, t₁, hC⟩ := D.run.str.cof hi
  obtain ⟨⟨r, hr, hF⟩, -⟩ := piece_chart D.sec D.cc D.ca hp hi hU hC
  have hb := D.run.ch l hl
  have hr' := inv_pos.2 hr
  obtain ⟨q1, q2⟩ := fr_props hb (D.grw l hl) hr'
  have hE : Extended p.F half p.U := (hp.2 .left).1.1
  have hc : ∀ v ∈ Icc (0:ℝ) 1, dilation r⁻¹ (exchange ((B l).run (1 - v))) ∈ closure half := fun v hv =>
    dil_cl hr' (exch_closure (hb.sub ⟨_, flip_mem hv, rfl⟩))
  have k1 : ContinuousOn (fun t => dilation r⁻¹ (exchange ((B l).run (1 - t)))) (Icc 0 1) :=
    ((N61_1.continuous_dilation hr'.ne').comp (N17_2Rev.continuous_exchange.comp
      ((N17_2Window.continuous_run (B l)).comp (continuous_const.sub continuous_id)))).continuousOn
  have hmap : (fr r⁻¹ (B l)).map p.F = (out S).inBlock p.U := by
    rw [hU, inBlock_out D.run D.ock hl D.sec (D.grw l hl), fr_fun hr', N62_7Fin.map_ofFun k1 (hE.2.comp k1 hc)]
    refine (N62_7Fin.ofFun_congr (hE.2.comp k1 hc) fun u hu => ?_).symm
    show p.F (dilation r⁻¹ (exchange ((B l).run (1 - u)))) = _
    rw [hF _ (hc u hu), dil_inv hr]
  refine ⟨r, hr, hF, fun b => ⟨fun h => ?_, fun h => h ▸ ⟨q1, hmap⟩⟩⟩
  refine cancel hE.2 hE.1.2.2.1.injOn hE.1.2.2.1.mapsTo (fun x hx h => piece_bdry hp hx h) (fun y => ?_) h.1.1 q1.1 h.1.2.2 q1.2.2 q2
    (h.2.trans hmap.symm)
  refine ((prc_fibre D.run.str hi y).preimage (PocketExist.injective_dil hr)).mono ?_
  rintro x ⟨hx, e⟩
  exact ⟨dil_cl hr hx, (hF x hx).symm.trans e⟩

theorem exists_crossing (hp : IsPiece planeRegion (wal a c) p) : ∃! b, IsCrossing p (out S) b := by
  obtain ⟨l, hl, hU⟩ := D.piece_of hp
  obtain ⟨r, -, -, h⟩ := D.crossing_iff hp hl hU
  exact ⟨_, (h _).2 rfl, fun b hb => (h b).1 hb⟩

/-- **The three orders of the pieces agree.** -/
theorem order {p' : Piece} (hp : IsPiece planeRegion (wal a c) p) (hp' : IsPiece planeRegion (wal a c) p') :
    (p.a .left < p'.a .left ↔ p.a .right < p'.a .right) ∧ (p.a .left < p'.a .left ↔ (out S).lastIn p.U ≤ (out S).firstIn p'.U) := by
  have H := D.run
  obtain ⟨l, hl, hU⟩ := D.piece_of hp
  obtain ⟨l', hl', hU'⟩ := D.piece_of hp'
  obtain ⟨s₀, s₁, t₀, t₁, hC, W, W'⟩ := exists_wal H.str H.inc H.all H.one
  obtain ⟨P, hP⟩ := H.exists_pos W
  obtain ⟨-, k1, -⟩ := piece_chart D.sec D.cc D.ca hp (H.inc l hl) hU (hC l hl)
  obtain ⟨-, k2, -⟩ := piece_chart D.sec D.cc D.ca hp' (H.inc l' hl') hU' (hC l' hl')
  have hs := W.Zs (W.uZ l hl)
  have hs' := W.Zs (W.uZ l' hl')
  have ht := W'.Zs (W'.uZ l hl)
  have ht' := W'.Zs (W'.uZ l' hl')
  have g1 : lineArc a.pos (s₀ l) = lineArc c.pos (t₀ l) := OnePoint.coe_injective ((W.en l hl).symm.trans (W'.en l hl))
  have g2 : lineArc a.pos (s₀ l') = lineArc c.pos (t₀ l') := OnePoint.coe_injective ((W.en l' hl').symm.trans (W'.en l' hl'))
  have h1 := H.str.lt_iff hs hs' ht ht' g1 g2
  have h2 : p.a .left < p'.a .left ↔ t₀ l < t₀ l' := by
    rw [k1, k2]; exact D.cc.me.lt_iff_lt ht ht'
  have h3 : p.a .right < p'.a .right ↔ s₀ l < s₀ l' := by
    rw [k1, k2]; exact D.ca.me.lt_iff_lt hs hs'
  have h4 : (out S).lastIn p.U ≤ (out S).firstIn p'.U ↔ s₁ l ≤ s₀ l' := by
    rw [hU, hU', lastIn_out H D.ock hl D.sec (D.grw l hl), firstIn_out H D.ock hl' D.sec (D.grw l' hl'), ← hP.at0 l hl, ← hP.at1 l' hl']
    unfold oti
    rw [D.ock.me.le_iff_le (Ioo_subset_Icc_self (flip_mem' (sig_mem _))) (Ioo_subset_Icc_self (flip_mem' (sig_mem _))),
      hP.anti.le_iff_ge (Ioo_subset_Icc_self (sig_mem _)) (Ioo_subset_Icc_self (sig_mem _))]
    constructor <;> intro h <;> linarith
  refine ⟨h2.trans (h1.symm.trans h3.symm), h2.trans (h1.symm.trans ⟨fun h => h4.2 ?_, fun h => ?_⟩)⟩
  · by_contra! hn
    exact W.free l hl _ ⟨h, hn⟩ (W.uZ l' hl')
  · exact (W.uw l hl).trans_le (h4.1 h)

/-- **One lift with its two walls.** -/
theorem oneLift : OneLift (out S) (olift S i) fun s => s.select (llift c ic) (llift a ia) := by
  have H := D.run
  have hO := D.ock
  have hw := coneWall_out H
  obtain ⟨c1, c2, c3, c4, c5⟩ := D.cc.lift_props H.str.lc
  obtain ⟨a1, a2, a3, a4, a5⟩ := D.ca.lift_props H.str.la
  have hb := beyond_run H hO.image_olift
  have hband : band (olift S i) (fun s => s.select (llift c ic) (llift a ia)) = band1 a c := by
    ext z
    constructor
    · intro hz
      have hl := hz .left
      have hr := hz .right
      rw [(hb _).1] at hl hr
      have l1 : z ∉ range c.pos := c5 ▸ hl.2
      have r1 : z ∉ range a.pos := a5 ▸ hr.2
      exact ⟨by_contra fun h => r1 (N29_5Fin.mem_range_of_notMem H.str.la h hr.1),
        by_contra fun h => l1 (N29_5Fin.mem_range_of_notMem H.str.lc hl.1 h)⟩
    · rintro ⟨h1, h2⟩ s
      rw [(hb _).1]
      cases s
      · refine ⟨fun h => Set.disjoint_left.1 H.str.lc.sides'.2.2.1 h h2, fun h => ?_⟩
        have h : z ∈ range c.pos := c5 ▸ h
        obtain ⟨t, rfl⟩ := h
        exact (N29_5Fin.range_notMem_sides H.str.lc t).2 h2
      · refine ⟨fun h => Set.disjoint_left.1 H.str.la.sides'.2.2.1 h1 h, fun h => ?_⟩
        have h : z ∈ range a.pos := a5 ▸ h
        obtain ⟨t, rfl⟩ := h
        exact (N29_5Fin.range_notMem_sides H.str.la t).1 h1
  have hbd : ∀ U, IsComp (band1 a c) U → Bornology.IsBounded U := fun U hU => by
    obtain ⟨l, hi, rfl⟩ := lens_of_comp H.str hU
    obtain ⟨l', hl', e⟩ := H.all l hi
    exact e ▸ (H.cpt l' hl').isBounded.subset subset_closure
  refine ⟨hO.isLift H.cS, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun U hU hn => ?_, ?_, fun U hU => ?_, fun p hp => ?_⟩
  · rw [hw]; cases s <;> [exact c1; exact a1]
  · cases s <;> [exact c2; exact a2]
  · cases s <;> [exact c3; exact a3]
  · cases s <;> [exact c4; exact a4]
  · rw [(hb s).1, (hb s).2]; cases s <;> [exact c5.symm; exact a5.symm]
  · have hsub : U ⊆ (olift S i '' Ioo 0 1)ᶜ := by obtain ⟨w, -, rfl⟩ := hU; exact connectedComponentIn_subset _ _
    have hdis : ∀ s, Disjoint U (beyond (olift S i) s) := fun s => by
      have hc : IsComp (olift S i '' Ioo 0 1)ᶜ (beyond (olift S i) s) := by
        rw [(hb s).1, hO.image_olift]
        cases s
        · exact comp_up H.str.lc (walls_in H).2 (by rintro _ ⟨s, rfl⟩; exact (H.in_gap s).2)
        · exact comp_down H.str.la (walls_in H).1 (by rintro _ ⟨s, rfl⟩; exact (H.in_gap s).1)
      have hn := hn s
      obtain ⟨w, hw, rfl⟩ := hU
      obtain ⟨w', hw', e'⟩ := hc
      rw [e'] at hn ⊢
      rw [Set.disjoint_left]
      intro z h1 h2
      exact hn ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
    have hUb : U ⊆ band (olift S i) (fun s => s.select (llift c ic) (llift a ia)) := fun z hz s => by
      refine ⟨fun h => Set.disjoint_left.1 (hdis s) hz h, fun h => hsub hz ?_⟩
      rw [hO.image_olift]
      cases s
      · have h : z ∈ range c.pos := c5 ▸ h
        exact (walls_in H).2 h
      · have h : z ∈ range a.pos := a5 ▸ h
        exact (walls_in H).1 h
    refine ⟨?_, hUb⟩
    obtain ⟨w, hw, rfl⟩ := hU
    have hwm := mem_connectedComponentIn hw
    refine (hbd _ ⟨w, hband ▸ hUb hwm, rfl⟩).subset ?_
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hwm (hband ▸ hUb)
  · rw [hband]; exact D.sec.injGap.mono D.sec.sub1
  · rw [hband] at hU
    refine ⟨hbd U hU, ?_⟩
    obtain ⟨l, hi, rfl⟩ := lens_of_comp H.str hU
    obtain ⟨p, h1, h2, -⟩ := lens_isPiece D.sec D.cc D.ca hi
    exact ⟨p, by rw [hw]; exact h1, h2⟩
  · rw [hw] at hp
    obtain ⟨l, hi, h⟩ := piece_lens D.sec D.cc D.ca hp
    exact ⟨_, by rw [hband]; exact hi.2.1, h⟩

end Dat

end MoT.S28K1
