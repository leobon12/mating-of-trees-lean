import MoT.S28C5O

/-!
# Piece 28.K2, part P: two samples with the same chains are the same decorated sphere (deterministic)

`deco_exists`: chords in the pieces of one list give chords in the pieces of any other list, with the same chain. `last_step`: if a list of the pieces
between the walls goes to such a list under `z ↦ z / a`, then the whole outward curve does (`curve_back`). `one_wall`, `two_walls`: this for `W = w`
(the wall determines the pieces) and `W > w` (the first cut determines the second wall in the beads, and so the pieces of the second cut).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S13C0 MoT.S28K1 MoT.Sk28
open MoT.S13R1 (IsGood)

variable {γ : ℝ} {W : Side → Curve} {p p' : Piece}

/-- A chord of a piece, in the chart of another piece with the same domain. -/
theorem deco_move (hW : GoodWalls W) (hp : IsPiece planeRegion W p) (hp' : IsPiece planeRegion W p') (hU : p.U = p'.U) {C b' : Curve}
    (hb' : IsCrossing p' C b') (h : PlaneField) : ∃ b, IsCrossing p C b ∧
      DBead.mk γ (chg γ hWin (localCoord p.F) h, fun _ : Fin 1 => b) = DBead.mk γ (chg γ hWin (localCoord p'.F) h, fun _ => b') := by
  obtain ⟨α, hα, h1, h2, -, ea, eb⟩ := determined hW hp' hp hU.symm pole_off
  obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 (piece_off pole_off hp)
  have hc : Conf (localCoord p.F) hWin ⊤ := ⟨d1, b1.injOn, fun z _ => mem_univ _⟩
  have hF : ∀ z ∈ closure half, p'.F z = p.F (dilation α z) := by
    intro z hz
    induction z using OnePoint.rec with
    | infty =>
      show p'.F pole = p.F pole
      rw [(hp'.2 .left).1.2.2, (hp.2 .left).1.2.2, eb]
    | coe z =>
      rcases (show 0 ≤ z.im from N1_1.mem_closure_half hz).lt_or_eq with h3 | h3
      · exact h1 z h3
      · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext rfl h3.symm⟩
        have h5 : dilation α ((x : ℂ) : Sph) = realPt (α * x) := by
          show pt ((α : ℂ) * x) = pt ((α * x : ℝ) : ℂ); push_cast; rfl
        rw [h5]; exact h2 x
  have hd : MapsTo (dilation α) (closure half) (closure half) := by
    have h3 : MapsTo (dilation α) half half := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨α * z, (conf_mul_half hα).maps hz, rfl⟩
    exact h3.closure (N61_1.continuous_dilation hα.ne')
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hcr : IsCrossing p C (b'.map (dilation α)) := by
    obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hb'
    have cd := N61_1.continuous_dilation hα.ne'
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := dilation α ∘ b'.run) (cd.comp (N17_2Window.continuous_run _)).continuousOn
    refine ⟨⟨hφ.start.trans ?_, hφ.finish.trans ?_, ?_⟩, ?_⟩
    · show dilation α b'.start = pt 0
      rw [k1]; show pt ((α : ℂ) * 0) = pt 0; rw [mul_zero]
    · show dilation α b'.finish = pole
      rw [k2]; rfl
    · rw [N6_3Fin.map_trace_of cd]; rintro _ ⟨z, hz, rfl⟩; exact hd (k3 hz)
    · rw [N17_2Chart.map_map hcc hcc k3 cd.continuousOn hd (hp.2 .left).1.1.2, hU, ← k4]
      exact N1_2.ofFun_congr fun t ht => (hF _ (k3 ⟨t, ht, rfl⟩)).symm
  refine ⟨_, hcr, (DBead.mk_eq_iff γ _ _).2 ⟨α, hα, Prod.ext ?_ (funext fun _ => ?_)⟩⟩
  · show _ = chg γ hWin (mulChart α) (chg γ hWin (localCoord p.F) h)
    rw [chg_comp γ hc (conf_mul_half hα)]
    exact chg_congr h fun z hz => congrArg value (h1 z hz)
  · show b' = (b'.map (dilation α)).map (atInfinity (mulChart (α : ℂ)⁻¹))
    rw [← Complex.ofReal_inv]
    show _ = (b'.map (dilation α)).map (dilation α⁻¹)
    rw [N73_1Fin.map_map_univ _ (N61_1.continuous_dilation hα.ne') (N61_1.continuous_dilation (inv_pos.2 hα).ne'), N61_1.dil_inv_comp hα.ne',
      N61_1.map_id_curve]

/-- **Chords for any list, with the same chain.** -/
theorem deco_exists {q : Dec ⊤ 1} {A : (Fin 1 → Curve) → Side → Curve} {d d' : CutData} (hW : GoodWalls (A q.2)) {C : Curve}
    (hd : d.Of γ planeRegion A (RawChain.single q)) (hd' : d'.Of γ planeRegion A (RawChain.single q)) {x' : ℕ → Fin 1 → Curve}
    (h' : ∀ m, (d'.out m).isSome → IsCrossing (d'.piece m) C (x' m 0)) :
    ∃ x : ℕ → Fin 1 → Curve, (∀ m, (d.out m).isSome → IsCrossing (d.piece m) C (x m 0)) ∧
      beads γ (attach (d.out, x)) = beads γ (attach (d'.out, x')) := by
  have ex : ∀ {d d' : CutData}, d.Of γ planeRegion A (RawChain.single q) → d'.Of γ planeRegion A (RawChain.single q) →
      ∀ m : {m // (d.out m).isSome}, ∃ m' : {m // (d'.out m).isSome}, (d'.piece m').U = (d.piece m).U := fun hd hd' m => by
    obtain ⟨m', h1, h2⟩ := list_cover hd' (entry hd m.2).2.1
    exact ⟨⟨m', h1⟩, h2⟩
  choose f hf using ex hd hd'
  choose g hg using ex hd' hd
  let e : {m // (d.out m).isSome} ≃ {m // (d'.out m).isSome} :=
    { toFun := f
      invFun := g
      left_inv := fun m => Subtype.ext (list_inj hd (g (f m)).2 m.2 ((hg _).trans (hf _)))
      right_inv := fun m => Subtype.ext (list_inj hd' (f (g m)).2 m.2 ((hf _).trans (hg _))) }
  have ha : ∀ m, (d'.piece (f m)).a = (d.piece m).a := fun m => by
    obtain ⟨α, -, -, -, -, h3, -⟩ := determined hW (entry hd' (f m).2).2.1 (entry hd m.2).2.1 (hf m) pole_off
    exact h3
  choose y hy hy' using fun m => deco_move (γ := γ) hW (entry hd m.2).2.1 (entry hd' (f m).2).2.1 (hf m).symm (h' _ (f m).2) q.1
  let x : ℕ → Fin 1 → Curve := fun m _ => if hm : (d.out m).isSome then y ⟨m, hm⟩ else default
  have hx : ∀ (m) (hm : (d.out m).isSome), x m = fun _ => y ⟨m, hm⟩ := fun m hm => funext fun _ => dite_eq_left hm
  refine ⟨x, fun m hm => by rw [hx m hm]; exact hy ⟨m, hm⟩, ?_⟩
  let E : {k // (attach (d.out, x) k).isSome} ≃ {k // (attach (d'.out, x') k).isSome} :=
    (Equiv.subtypeEquivRight occ_att).trans (e.trans (Equiv.subtypeEquivRight occ_att).symm)
  refine beads_congr E (fun k l1 y l2 y' hk hk' => ?_) fun k k' => ?_
  · have k1 : (d.out k.1).isSome := (occ_att _).1 k.2
    have k2 : (d'.out (E k).1).isSome := (f ⟨k.1, k1⟩).2
    obtain ⟨-, p1, o1⟩ := entry hd k1
    obtain ⟨-, p2, o2⟩ := entry hd' k2
    have e1 : y = (chg γ hWin (localCoord (d.piece k.1).F) q.1, x k.1) := by
      simp only [attach, o1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk; exact hk.2.symm
    have e2 : y' = (chg γ hWin (localCoord (d'.piece (E k).1).F) q.1, x' (E k).1) := by
      have h3 : attach (d'.out, x') (E k).1 = some (lab d'.out (E k).1, chg γ hWin (localCoord (d'.piece (E k).1).F) q.1, x' (E k).1) := by
        show (d'.out (E k).1).map _ = _
        rw [o2]; rfl
      rw [h3] at hk'
      simp only [Option.some.injEq, Prod.mk.injEq] at hk'; exact hk'.2.symm
    have o : ∀ y : Fin 1 → Curve, y = fun _ => y 0 := fun y => funext fun i => by rw [Subsingleton.elim i 0]
    rw [e1, e2, hx _ k1, o (x' (E k).1)]
    exact hy' ⟨k.1, k1⟩
  · have k1 : (d.out k.1).isSome := (occ_att _).1 k.2
    have k2 : (d.out k'.1).isSome := (occ_att _).1 k'.2
    rw [lab_att, lab_att, lab_att, lab_att, list_order hd k1 k2]
    refine Iff.trans ?_ (list_order hd' (f ⟨k.1, k1⟩).2 (f ⟨k'.1, k2⟩).2).symm
    rw [ha, ha]

/-- Equal chains with equal fields have equal chords. -/
theorem chords_eq {r r' : RawChain HField} {x x' : ℕ → Fin 1 → Curve} (ho : r = r') (hg : IsGood γ r)
    (h : beads γ (attach (r, x)) = beads γ (attach (r', x'))) {m : ℕ} (hm : (r m).isSome) : x m = x' m := by
  subst ho
  have h1 := rigid (γ := γ) (s := attach (r, x)) (t := attach (r, x')) (by rw [Dc.forget_attach, Dc.forget_attach])
    (by rw [Dc.forget_attach]; exact hg) h
  obtain ⟨⟨l, g⟩, e⟩ := Option.isSome_iff_exists.1 hm
  have h2 := congrFun h1 m
  simp only [attach, e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
  exact h2.2.2

open MoT.S16RB (mul)

theorem last_step {q q' : Dec ⊤ 1} (h : RunShape (q.2 0)) (h' : RunShape (q'.2 0)) {a : ℂ} (ha : a ≠ 0) (hf : q'.1 = chg γ ⊤ (mulChart a) q.1)
    {m m' : CutData} (hm : m.Of γ planeRegion coneMid (RawChain.single q)) (hm' : m'.Of γ planeRegion coneMid (RawChain.single q'))
    (ho : m'.out = m.out) (hF : ∀ j, (m.out j).isSome → (m'.piece j).F = mul a⁻¹ ∘ (m.piece j).F) (hg : IsGood γ m.out)
    (he : beads γ (coneMiddle γ q) = beads γ (coneMiddle γ q')) : DSphere.mk γ q = DSphere.mk γ q' := by
  have cx : ∀ j, (m.out j).isSome → IsCrossing (m.piece j) (q.2 0) (crossing (m.piece j) (q.2 0)) := fun j hj =>
    Classical.epsilon_spec (h.cut.cross _ (entry hm hj).2.1).exists
  have cx' : ∀ j, (m'.out j).isSome → IsCrossing (m'.piece j) (q'.2 0) (crossing (m'.piece j) (q'.2 0)) := fun j hj =>
    Classical.epsilon_spec (h'.cut.cross _ (entry hm' hj).2.1).exists
  have e1 := middle_eq h hm (x := fun j _ => crossing (m.piece j) (q.2 0)) cx
  have e2 := middle_eq h' hm' (x := fun j _ => crossing (m'.piece j) (q'.2 0)) cx'
  have key : ∀ j, (m.out j).isSome → crossing (m.piece j) (q.2 0) = crossing (m'.piece j) (q'.2 0) := fun j hj =>
    congrFun (chords_eq ho.symm hg (e1.symm.trans (he.trans e2)) hj) 0
  have hM : Continuous (mul a⁻¹) := continuous_mulSph (inv_ne_zero ha)
  have hc := curve_back h h' hM hm hm' ho fun j hj => by
    have c1 := cx j hj
    have c2 := cx' j (by rw [ho]; exact hj)
    rw [← c1.2, ← c2.2, ← key j hj, hF j hj]
    exact N17_2Chart.map_map (isClosed_closure.isCompact) (isCompact_univ) c1.1.2.2 ((entry hm hj).2.1.2 .left).1.1.2 (fun _ _ => mem_univ _) hM.continuousOn
  refine (DSphere.mk_eq_iff γ q q').2 ⟨a, ha, Prod.ext hf (funext fun i => ?_)⟩
  rw [Subsingleton.elim i 0]; exact hc.symm

/-- **`W = w`.** -/
theorem one_wall {q q' : Dec ⊤ 1} (h : RunShape (q.2 0)) (h' : RunShape (q'.2 0)) (hw : coneWall (q.2 0) .left = coneWall (q.2 0) .right)
    (hw' : coneWall (q'.2 0) .left = coneWall (q'.2 0) .right)
    (hS : DSphere.mk γ ((q.1, fun _ => coneWall (q.2 0) .left) : Dec ⊤ 1) = DSphere.mk γ ((q'.1, fun _ => coneWall (q'.2 0) .left) : Dec ⊤ 1))
    (hg : ∀ r, plainBeads γ r = chain γ q.1 (coneWall (q.2 0)) → IsGood γ r)
    (he : beads γ (coneMiddle γ q) = beads γ (coneMiddle γ q')) : DSphere.mk γ q = DSphere.mk γ q' := by
  obtain ⟨a, ha, e⟩ := (DSphere.mk_eq_iff γ _ _).1 hS
  obtain ⟨m, hm⟩ := (pieces_chain (γ := γ) (A := coneMid) open_plane Subset.rfl (labelled_single q) fun i l k c e => by
    obtain ⟨-, rfl⟩ := single_eq e; exact h.walls).1
  have s1 : ∀ {c : Curve}, coneWall c .left = coneWall c .right → coneWall c = fun _ => coneWall c .left := fun hc => by
    funext t; cases t
    · rfl
    · exact hc.symm
  have hd : IsSlitCut γ ((q.1, fun _ => coneWall (q.2 0) .left) : Dec ⊤ 1) m :=
    of_walls (n := 1) (n' := 1) (h := q.1) (v := q.2) (v' := fun _ => coneWall (q.2 0) .left) (A := coneMid) (A' := slitWalls) (s1 hw) hm
  obtain ⟨τ, hτ⟩ := S16RB.exists_time (inv_ne_zero ha) (coneWall (q.2 0) .left)
  have hD := S16RB.slitCut_move ha hτ hd
  rw [← e] at hD
  have hm' : (S16RB.moveList a⁻¹ τ m).Of γ planeRegion coneMid (RawChain.single q') :=
    of_walls (n := 1) (n' := 1) (h := q'.1) (v := fun _ => coneWall (q'.2 0) .left) (v' := q'.2) (A := slitWalls) (A' := coneMid) (s1 hw').symm hD
  exact last_step h h' ha (congrArg Prod.fst e) hm hm' rfl (fun _ _ => rfl) (hg _ (chain_of (A := coneMid) h.walls hm).symm) he

open MoT.S16C3A

/-- **`W > w`.** -/
theorem two_walls {q q' : Dec ⊤ 1} (h : RunShape (q.2 0)) (h' : RunShape (q'.2 0)) (hB : Banks (q.2 0)) (hB' : Banks (q'.2 0))
    {d d' : CutData} {b b' : ℕ → Fin 1 → Curve} {e : Side → CutData}
    (C : IsCut γ (attach (d.out, b)) e)
    (X : Cfg γ q.1 (coneWall (q.2 0) .right) (coneWall (q.2 0) .left) d fun m => b m 0)
    (X' : Cfg γ q'.1 (coneWall (q'.2 0) .right) (coneWall (q'.2 0) .left) d' fun m => b' m 0)
    (hb : beads γ (attach (d.out, b)) = beads γ (attach (d'.out, b')))
    (hS : DSphere.mk γ ((q.1, fun _ => coneWall (q.2 0) .right) : Dec ⊤ 1) = DSphere.mk γ ((q'.1, fun _ => coneWall (q'.2 0) .right) : Dec ⊤ 1))
    (hG : ∀ D, IsSlitCut γ ((q'.1, fun _ => coneWall (q'.2 0) .right) : Dec ⊤ 1) D → Sk16.SlitGeometry (coneWall (q'.2 0) .right) D)
    (hg₀ : IsGood γ d.out) (hg : ∀ r, plainBeads γ r = chain γ q.1 (coneWall (q.2 0)) → IsGood γ r)
    (he : beads γ (coneMiddle γ q) = beads γ (coneMiddle γ q')) : DSphere.mk γ q = DSphere.mk γ q' := by
  obtain ⟨a, ha, e1⟩ := (DSphere.mk_eq_iff γ _ _).1 hS
  obtain ⟨τ, hτ⟩ := S16RB.exists_time (inv_ne_zero ha) (coneWall (q.2 0) .right)
  have hD := S16RB.slitCut_move ha hτ X.slit
  rw [← e1] at hD
  -- the chords of the second sample in the moved pieces are the old ones
  obtain ⟨x, hx, hxb⟩ := deco_exists (A := slitWalls) (goodWalls_slit X'.two.onceA) hD X'.slit X'.cross
  have hbx : ∀ m, (d.out m).isSome → b m = x m := fun m hm => chords_eq rfl hg₀ (hb.trans hxb.symm) hm
  have X₂ : Cfg γ q'.1 (coneWall (q'.2 0) .right) (coneWall (q'.2 0) .left) (S16RB.moveList a⁻¹ τ d) fun m => b m 0 :=
    ⟨X'.two, hD, hG _ hD, fun m hm => by show IsCrossing _ _ (b m 0); rw [hbx m hm]; exact hx m hm, X.good⟩
  obtain ⟨κ, θ, K⟩ := exists_clocks X
  obtain ⟨κ', θ', K'⟩ := exists_clocks X₂
  have g1 := glueList_of X C K (s := .right) (q := q) rfl (W := coneMid) (AB_pair .right .right (q.2 0)).symm
    fun p p' hp hp' => wall_order h hB .right .right hp hp'
  have g2 := glueList_of X₂ C K' (s := .right) (q := q') rfl (W := coneMid) (AB_pair .right .right (q'.2 0)).symm
    fun p p' hp hp' => wall_order h' hB' .right .right hp hp'
  exact last_step h h' ha (congrArg Prod.fst e1) g1 g2 rfl (fun _ _ => rfl) (hg _ (chain_of (A := coneMid) h.walls g1).symm) he

end MoT.S28C5
