import MoT.S28K1M

/-!
# Piece 28.K1, proof, part 13: the pieces of the background

`near_image`: the image of a chart near a boundary point which lies on the boundary of a lens contains the images of the points of the
half-plane near this point. `Dat.no_bubble`: a component of the complement of the curve inside a lens is no piece of the background.
`Dat.coneCut`: all clauses for one curve.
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

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {e i ec ic ea ia : ℝ → ℝ} {l : Lens} {p : Piece}

/-- Near a common boundary point the image of the chart contains the points of the lens. -/
theorem near_image {F : SphereMap} {L : ℂ → ℂ} (hv : l.valid) (hl : LiftOK l) (hL : LiftC F (points l.dom) L)
    (hr : ∀ x : ℝ, x ≠ 0 → L x ∉ points l.dom) {x₀ y₀ : ℝ} (hx : x₀ ≠ 0) (hy : y₀ ≠ 0) (he : L x₀ = l.liftMap y₀) :
    ∃ ε > 0, ∀ z ∈ H, dist z (y₀ : ℂ) < ε → proj (l.liftMap z) ∈ F '' half := by
  obtain ⟨δ, hδ, T, h1, h2, h3, h4⟩ := bdry_map hv hl hL hr hx hy he
  obtain ⟨ε, hε, h5⟩ := InteractingSLE.Sec7.Aux37Side.exists_ball_image h1 (y := x₀) (mem_ball_self hδ)
  refine ⟨ε, hε, fun z hz hd => ?_⟩
  obtain ⟨u, hu, hu0, hu1, hu2, -⟩ := h5 z (by rw [h2]; exact hd) (le_of_lt hz)
  have hu' : u ∈ H := hu2 hz
  refine ⟨pt u, half_mem hu', ?_⟩
  rw [hL.eq u (H_sub hu'), (h4 u ⟨subset_closure hu', hu⟩).2, hu1]

theorem pj_deck (ha : ProperLine a.pos) (n : ℤ) : pj (a.translate n) = pj a := by
  have hb := N77_2Fin.proper_deck ha n
  rw [show pj (a.translate n) = _ from N77_2Fin.exp_fun hb, show pj a = _ from N77_2Fin.exp_fun ha]
  refine N62_7Fin.ofFun_congr (N77_2Fin.exp_arc_cont ha) fun u hu => ?_
  rcases Icc_cases hu with rfl | rfl | h
  · rw [N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero]
  · rw [N29_5Fin.lineArc_one, N29_5Fin.lineArc_one]
  · rw [show expPacked (pt (lineArc a.pos u)) = proj (a.pos (N29_5Fin.lt u)) from N37_4Fin.exp_arc h,
      show expPacked (pt (lineArc (a.translate n).pos u)) = proj ((a.translate n).pos (N29_5Fin.lt u)) from N37_4Fin.exp_arc h]
    exact (proj_deck n _).symm

theorem trace_closed (b : Curve) : IsClosed b.trace :=
  (isCompact_Icc.image (N17_2Window.continuous_run b)).isClosed

theorem Ock.mem_trace (h : Ock S e i) {x : Sph} (hx : x ∈ (out S).trace) : x = pt 0 ∨ x = pole ∨ ∃ s, x = proj (S s) := by
  obtain ⟨t, ht, rfl⟩ := hx
  rcases Icc_cases ht with rfl | rfl | h'
  · exact .inl h.run_zero
  · exact .inr (.inl h.run_one)
  · exact .inr (.inr ⟨_, h.run_inv h'⟩)

namespace Dat

variable (D : Dat a c T B φ S e i ec ic ea ia)
include D

/-- The path comes near every boundary point of the lens from inside. -/
theorem near_ray (hl : l ∈ T) {y₀ ε : ℝ} (hy : y₀ ≠ 0) (hε : 0 < ε) :
    ∃ z ∈ H, dist z (y₀ : ℂ) < ε ∧ proj (l.liftMap z) ∈ (out S).trace := by
  have H := D.run
  have hb := H.ch l hl
  obtain ⟨hL, -⟩ := exists_walls H.str.la H.str.lc (H.inc l hl).1 (H.inc l hl).2.2
  have hy' : (y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
  have e1 : exchange (pt (y₀ : ℂ)) = realPt (-y₀⁻¹) := by
    show dilation (-1) (invert (pt (y₀ : ℂ))) = _
    have : invert (pt (y₀ : ℂ)) = pt ((y₀ : ℂ)⁻¹) := ite_eq_right hy'
    rw [this]
    show pt (((-1 : ℝ) : ℂ) * (y₀ : ℂ)⁻¹) = pt ((-y₀⁻¹ : ℝ) : ℂ)
    congr 1; push_cast; ring
  obtain ⟨v₀, hv₀, e2⟩ := hb.real (-y₀⁻¹)
  have e3 : exchange ((B l).run v₀) = pt (y₀ : ℂ) := by rw [e2, ← e1, N3_2.exchange_exchange]
  have hv1 : v₀ < 1 := lt_of_le_of_ne hv₀.2 fun h => by
    rw [h, hb.fn] at e2; exact OnePoint.infty_ne_coe _ e2
  have hc : Continuous fun v => exchange ((B l).run v) := N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run (B l))
  have ho : pt '' ball (y₀ : ℂ) ε ∈ 𝓝 (exchange ((B l).run v₀)) := by
    rw [e3]; exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hε, rfl⟩
  obtain ⟨η, hη, h1⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt ho)
  obtain ⟨v, hv, hvh⟩ := D.grw l hl v₀ (min 1 (v₀ + η)) hv₀.1 (lt_min hv1 (by linarith)) (min_le_left _ _)
  have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hv₀.1.trans hv.1.le, hv.2.le.trans (min_le_left _ _)⟩
  obtain ⟨z, hz, e4⟩ := N17_2Raw.mapsTo_exchange_half hvh
  obtain ⟨z', hz', e5⟩ : exchange ((B l).run v) ∈ pt '' ball (y₀ : ℂ) ε :=
    h1 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2.trans_le (min_le_right 1 (v₀ + η))])
  have e6 : z' = z := OnePoint.coe_injective (e5.trans e4.symm)
  refine ⟨z, hz, e6 ▸ hz', ⟨oti e φ l v, Ioo_subset_Icc_self (oti_mem D.ock), ?_⟩⟩
  rw [oti_run H D.ock hl hvI, ← e4]
  exact prc_mid hL (H_sub hz)

/-- **A component inside a lens is no piece of the background.** -/
theorem no_bubble (hp : IsPiece (planeRegion \ (out S).trace) (fun t => wal a c t.opp) p) (hl : l ∈ T) (hsub : p.U ⊆ proj '' points l.dom) :
    False := by
  have H := D.run
  have hi := H.inc l hl
  have hE : Extended p.F half p.U := (hp.2 .left).1.1
  obtain ⟨w1, w2, -, w3⟩ := D.ca.runs (s := .left) (hp.2 .left).2
  obtain ⟨v1, v2, -, v3⟩ := D.cc.runs (s := .right) (hp.2 .right).2
  rcases D.sec.nxt with H' | ⟨o, ho⟩
  · exact no_swap D.sec H' hi hE hsub w1 w2 v1 w3 v3
  · have co := o.continuous
    have co' := o.symm.continuous
    have f1 : ∀ t, proj (a.pos t) = proj (c.pos (o.symm t)) := fun t => by rw [ho]; simp [proj_deck]
    have f2 : ∀ t, proj (c.pos t) = proj (a.pos (o t)) := fun t => by rw [ho]; simp [proj_deck]
    obtain ⟨L, hL, hr, -, h2⟩ := piece_std D.sec hi hE hsub (co'.comp_continuousOn w1) (fun x hx y hy h => o.symm.strictMono (w2 hx hy h))
      (co.comp_continuousOn v1) (fun x hx y hy h => o.strictMono (v2 hx hy h)) (fun x hx => (w3 x hx).trans (f1 _))
      (fun x hx => (v3 x hx).trans (f2 _))
    obtain ⟨hLO, -⟩ := exists_walls H.str.la H.str.lc hi.1 hi.2.2
    obtain ⟨x, hx, hxc⟩ : ∃ x > 0, L ((1 * x : ℝ) : ℂ) ∉ range c.pos := by
      by_contra! hn
      have : Shr a.pos c.pos := shr_ray (co.comp_continuousOn v1) (fun x hx y hy h => o.strictMono (v2 hx hy h))
        fun x hx => by have := hn x hx; rwa [h2 x hx] at this
      rw [ho] at this
      exact D.sec.na 1 one_ne_zero (this.time' o)
    have hx0 : (1 * x : ℝ) ≠ 0 := by rw [one_mul]; exact ne_of_gt hx
    rcases bdry_point H.str hi hLO hL hx0 (hr _ hx0) with ⟨y, hy, he⟩ | h
    · obtain ⟨ε, hε, h3⟩ := near_image hi.1 hLO hL hr hx0 hy he
      obtain ⟨z, hz, h4, h5⟩ := D.near_ray hl hy hε
      have h6 := h3 z hz h4
      rw [hE.1.2.2.1.image_eq] at h6
      obtain ⟨w, -, hw⟩ := hp.1
      exact (connectedComponentIn_subset _ _ (hw ▸ h6)).1.2 h5
    · exact hxc h.2

theorem band2_off {x : Sph} (hx : x ∈ proj '' band2 a c) : x ∉ (out S).trace := by
  obtain ⟨z, hz, rfl⟩ := hx
  intro h
  rcases D.ock.mem_trace h with h | h | ⟨s, h⟩
  · exact Complex.exp_ne_zero z (OnePoint.coe_injective h)
  · exact OnePoint.coe_ne_infty _ h
  · obtain ⟨o1, o2⟩ := D.sec.proj_off2 hz
    rw [h] at o1 o2
    obtain ⟨g1, g2⟩ := D.run.in_gap s
    have m1 : S s ∈ band1 a c :=
      ⟨by_contra fun h => o1 ⟨_, N29_5Fin.mem_range_of_notMem D.run.str.la h g1, rfl⟩,
        by_contra fun h => o2 ⟨_, N29_5Fin.mem_range_of_notMem D.run.str.lc g2 h, rfl⟩⟩
    exact Set.disjoint_left.1 D.sec.disj ⟨_, m1, rfl⟩ ⟨z, hz, h⟩

/-- The complement of the curve, inside the two bands. -/
theorem bg_eq : (planeRegion \ (out S).trace) \ ((wal a c Side.left.opp).trace ∪ (wal a c Side.right.opp).trace) =
    proj '' band2 a c ∪ (proj '' band1 a c \ (out S).trace) := by
  have h : Cpl a c = _ := D.sec.cpl_eq D.cc D.ca
  have h' : (planeRegion \ (out S).trace) \ ((wal a c Side.left.opp).trace ∪ (wal a c Side.right.opp).trace) = Cpl a c \ (out S).trace := by
    ext x
    show (x ∈ planeRegion ∧ x ∉ _) ∧ ¬ (x ∈ (pj a).trace ∨ x ∈ (pj c).trace) ↔ (x ∈ planeRegion ∧ ¬ (x ∈ (pj c).trace ∨ x ∈ (pj a).trace)) ∧ x ∉ _
    tauto
  rw [h', h]
  ext x
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inl h1
  · rintro (h1 | h1)
    · exact ⟨.inr h1, D.band2_off h1⟩
    · exact ⟨.inl h1.1, h1.2⟩

/-- **The pieces of the background** are the images of the components between the wall and the next sheet. -/
theorem rest_comp (hp : IsPiece (planeRegion \ (out S).trace) (fun t => wal a c t.opp) p) : ∃ U, IsComp (band2 a c) U ∧ p.U = proj '' U := by
  have o1 := open_proj _ D.sec.isOpen1
  have o2 := open_proj _ D.sec.isOpen2
  have o3 : IsOpen (proj '' band1 a c \ (out S).trace) := o1.sdiff (trace_closed _)
  have i1 : InjOn proj (band1 a c) := D.sec.injGap.mono D.sec.sub1
  have i2 : InjOn proj (band2 a c) := D.sec.injGap.mono D.sec.sub2
  have hd : Disjoint (proj '' band2 a c) (proj '' band1 a c \ (out S).trace) := D.sec.disj.symm.mono_right sdiff_subset
  have hE := D.bg_eq
  obtain ⟨w, hw, hU⟩ := hp.1
  rw [show ((planeRegion \ (out S).trace) \ (((fun t : Side => wal a c t.opp) .left).trace ∪ ((fun t : Side => wal a c t.opp) .right).trace)) = _ from hE] at hw hU
  rcases hw with h | h
  · obtain ⟨z, hz, rfl⟩ := h
    exact ⟨_, ⟨z, hz, rfl⟩, by rw [hU, comp_part rfl o2 o3 hd ⟨z, hz, rfl⟩, image_comp cont_proj open_proj D.sec.isOpen2 i2 hz]⟩
  · exfalso
    rw [comp_part (union_comm _ _) o3 o2 hd.symm h] at hU
    have h1 := h.1
    obtain ⟨z, hz, rfl⟩ := h1
    obtain ⟨l₀, hi, hl₀⟩ := lens_of_comp D.run.str ⟨z, hz, rfl⟩
    obtain ⟨l, hl, hl'⟩ := D.run.all l₀ hi
    refine D.no_bubble hp hl ?_
    rw [hl', hl₀, image_comp cont_proj open_proj D.sec.isOpen1 i1 hz, hU]
    exact connectedComponentIn_mono _ sdiff_subset

/-- A component between a wall and the next sheet is a piece of the background. -/
theorem rest_piece {U : Set ℂ} (hU : IsComp (band2 a c) U) :
    ∃ p, IsPiece (planeRegion \ (out S).trace) (fun t => wal a c t.opp) p ∧ p.U = proj '' U := by
  have hS := D.sec
  have o1 := open_proj _ hS.isOpen1
  have o2 := open_proj _ hS.isOpen2
  have o3 : IsOpen (proj '' band1 a c \ (out S).trace) := o1.sdiff (trace_closed _)
  have i2 : InjOn proj (band2 a c) := hS.injGap.mono hS.sub2
  have hd : Disjoint (proj '' band2 a c) (proj '' band1 a c \ (out S).trace) := hS.disj.symm.mono_right sdiff_subset
  have H' : Str c (a.translate 1) := by
    rcases hS.nxt with h | ⟨o, ho⟩
    · exact h
    · obtain ⟨z, hz, -⟩ := hU
      rw [band2_empty hS ho] at hz; exact hz.elim
  have hN := hS.next H'
  obtain ⟨l, hi, rfl⟩ := lens_of_comp H' hU
  obtain ⟨e₁, i₁, hA⟩ := exists_clk H'.lc
  obtain ⟨s₀, s₁, t₀, t₁, hC⟩ := H'.cof hi
  obtain ⟨u, hu, -⟩ := lens_piece hN hi hA D.cc hC
  have hw : ∀ s, wal c (a.translate 1) s = wal a c s.opp := fun s => by
    cases s
    · exact pj_deck D.run.str.la 1
    · rfl
  refine ⟨⟨proj '' points l.dom, prc l, cbeg e₁ ec s₀ t₀, cbeg e₁ ec s₁ t₁, u⟩, ⟨?_, fun s => ?_⟩, rfl⟩
  · show IsComp ((planeRegion \ (out S).trace) \ ((wal a c Side.left.opp).trace ∪ (wal a c Side.right.opp).trace)) _
    rw [D.bg_eq]
    obtain ⟨z, hz, e⟩ := hU
    exact ⟨proj z, .inl ⟨z, hz, rfl⟩, by rw [comp_part rfl o2 o3 hd ⟨z, hz, rfl⟩, e, image_comp cont_proj open_proj hS.isOpen2 i2 hz]⟩
  · have := hu s
    rw [hw s] at this
    exact this

/-- **All clauses for one curve.** -/
theorem coneCut : ConeCut (out S) := by
  have hw := coneWall_out D.run
  refine ⟨unique_wall D.run, ⟨_, _, D.oneLift⟩, fun p hp => ?_, fun p p' hp hp' => ?_, fun U hU => ?_, fun p hp => ?_⟩
  · rw [hw] at hp; exact D.exists_crossing hp
  · rw [hw] at hp hp'; exact D.order hp hp'
  · rw [hw] at hU ⊢
    rcases (D.sec.isComp_iff D.cc D.ca U).1 hU with ⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩
    · obtain ⟨l, hi, rfl⟩ := lens_of_comp D.run.str hV
      obtain ⟨p, h1, h2, -⟩ := lens_isPiece D.sec D.cc D.ca hi
      exact .inl ⟨p, h1, h2⟩
    · exact .inr (D.rest_piece hV)
  · rw [hw] at hp ⊢
    obtain ⟨V, hV, e⟩ := D.rest_comp hp
    refine ⟨(D.sec.isComp_iff D.cc D.ca p.U).2 (.inr ⟨V, hV, e⟩), fun p' hp' h => ?_⟩
    obtain ⟨l, hi, hl⟩ := piece_lens D.sec D.cc D.ca hp'
    obtain ⟨z, hz, rfl⟩ := hV
    have m1 : proj z ∈ proj '' points l.dom := by
      rw [← hl, h, e]; exact ⟨z, mem_connectedComponentIn hz, rfl⟩
    exact Set.disjoint_left.1 D.sec.disj (image_mono (inc_sub hi) m1) ⟨z, hz, rfl⟩

end Dat

end MoT.S28K1
