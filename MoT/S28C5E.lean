import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S28C5A
import MoT.S28K1Def
import MoT.S13C0

/-!
# Piece 28.K2, part E: a curve in the plane from its parts in the pieces between its walls (deterministic)

* `deco_unique`: the chain of the pieces of a cut plane, each with its part of a curve, does not depend on the list.
* `RunShape`: what is used of the outward curve; `curve_back`: two such curves with the same parts, one list being the image of the other
  under `z ↦ b z`, are the image of each other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S13C0 MoT.S28K1

variable {γ : ℝ} {n : ℕ} {W : Side → Curve} {p p' : Piece}

/-- Two lists with a bijection of the entries, which keeps the objects and the order, are one chain. -/
theorem beads_congr {s t : RawChain (Dec hWin n)} (e : {m // (s m).isSome} ≃ {m // (t m).isSome})
    (h1 : ∀ m l g l' g', s m.1 = some (l, g) → t (e m).1 = some (l', g') → DBead.mk γ g = DBead.mk γ g')
    (h2 : ∀ m m', lab s m.1 < lab s m'.1 ↔ lab t (e m).1 < lab t (e m').1) : beads γ s = beads γ t := by
  have hs : ∀ (u : RawChain (Dec hWin n)) (m : ℕ), (u.map (DBead.mk γ) m).isSome ↔ (u m).isSome := fun u m => by simp [RawChain.map]
  have hl : ∀ (u : RawChain (Dec hWin n)) (m : ℕ) (hm : (u.map (DBead.mk γ) m).isSome),
      ∃ l g, u m = some (l, g) ∧ (u.map (DBead.mk γ) m).get hm = (l, DBead.mk γ g) ∧ lab u m = l := fun u m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    exact ⟨l, g, hg, by simp [RawChain.map, hg], by simp [lab, hg]⟩
  refine Quotient.sound ⟨(Equiv.subtypeEquivRight (hs s)).trans (e.trans (Equiv.subtypeEquivRight (hs t)).symm), fun m => ?_, fun m m' => ?_⟩
  · have hm := (hs s m.1).1 m.2
    obtain ⟨l, g, e1, e2, -⟩ := hl s m.1 m.2
    obtain ⟨l', g', e1', e2', -⟩ := hl t (e ⟨m.1, hm⟩).1 ((hs t _).2 (e ⟨m.1, hm⟩).2)
    exact (congrArg Prod.snd e2).trans ((h1 ⟨m.1, hm⟩ l g l' g' e1 e1').trans (congrArg Prod.snd e2').symm)
  · have e3 := h2 ⟨m.1, (hs s m.1).1 m.2⟩ ⟨m'.1, (hs s m'.1).1 m'.2⟩
    obtain ⟨l1, g1, -, a1, b1⟩ := hl s m.1 m.2
    obtain ⟨l2, g2, -, a2, b2⟩ := hl s m'.1 m'.2
    obtain ⟨l3, g3, -, a3, b3⟩ := hl t (e ⟨m.1, (hs s m.1).1 m.2⟩).1 ((hs t _).2 (e _).2)
    obtain ⟨l4, g4, -, a4, b4⟩ := hl t (e ⟨m'.1, (hs s m'.1).1 m'.2⟩).1 ((hs t _).2 (e _).2)
    rw [b1, b2, b3, b4] at e3
    show ((s.map (DBead.mk γ) m.1).get m.2).1 < ((s.map (DBead.mk γ) m'.1).get m'.2).1 ↔
      ((t.map (DBead.mk γ) (e ⟨m.1, _⟩).1).get _).1 < ((t.map (DBead.mk γ) (e ⟨m'.1, _⟩).1).get _).1
    rw [a1, a2, a3, a4]; exact e3

theorem pole_off : pole ∉ planeRegion := fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e

theorem piece_off {K : Region} (hK : pole ∉ K) (hp : IsPiece K W p) : pole ∉ p.U := fun h => by
  obtain ⟨z, -, e⟩ := hp.1
  rw [e] at h; exact hK (connectedComponentIn_subset _ _ h).1

/-- Two pieces with one domain, with their crossings, are the same decorated surface. -/
theorem same_deco (hW : GoodWalls W) (hp : IsPiece planeRegion W p) (hp' : IsPiece planeRegion W p') (hU : p.U = p'.U) {C : Curve}
    (hu : ∃! b, IsCrossing p C b) {b b' : Curve} (hb : IsCrossing p C b) (hb' : IsCrossing p' C b') (h : PlaneField) :
    DBead.mk γ (chg γ hWin (localCoord p.F) h, fun _ : Fin 1 => b) = DBead.mk γ (chg γ hWin (localCoord p'.F) h, fun _ => b') := by
  obtain ⟨α, hα, h1, h2, -, ea, eb⟩ := determined hW hp' hp hU.symm pole_off
  obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 (piece_off pole_off hp)
  have hc : Conf (localCoord p.F) hWin ⊤ := ⟨d1, b1.injOn, fun z _ => mem_univ _⟩
  -- the charts agree on the closed half-plane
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
  have hbb : b'.map (dilation α) = b := hu.unique hcr hb
  refine (DBead.mk_eq_iff γ _ _).2 ⟨α, hα, Prod.ext ?_ (funext fun _ => ?_)⟩
  · show _ = chg γ hWin (mulChart α) (chg γ hWin (localCoord p.F) h)
    rw [chg_comp γ hc (conf_mul_half hα)]
    exact chg_congr h fun z hz => congrArg value (h1 z hz)
  · show b' = b.map (atInfinity (mulChart (α : ℂ)⁻¹))
    rw [← hbb, ← Complex.ofReal_inv]
    show _ = (b'.map (dilation α)).map (dilation α⁻¹)
    rw [N73_1Fin.map_map_univ _ (N61_1.continuous_dilation hα.ne') (N61_1.continuous_dilation (inv_pos.2 hα).ne'), N61_1.dil_inv_comp hα.ne',
      N61_1.map_id_curve]

/-! ## The list does not matter -/

section list

variable {q : Dec ⊤ 1} {A : (Fin 1 → Curve) → Side → Curve} {d d' : CutData}

/-- An entry of a list of the pieces of one plane. -/
theorem entry (hd : d.Of γ planeRegion A (RawChain.single q)) {m : ℕ} (hm : (d.out m).isSome) :
    d.idx m = 0 ∧ IsPiece planeRegion (A q.2) (d.piece m) ∧ d.out m = some (lab d.out m, chg γ hWin (localCoord (d.piece m).F) q.1) := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, h1, h2, h3⟩ := hd.1 _ _ _ hg
  obtain ⟨h4, h5⟩ := single_eq h1
  subst h5
  exact ⟨h4, h2, by rw [hg, h3]; simp [lab, hg]⟩

theorem list_cover (hd : d.Of γ planeRegion A (RawChain.single q)) (hp : IsPiece planeRegion (A q.2) p) :
    ∃ m, (d.out m).isSome ∧ (d.piece m).U = p.U := by
  obtain ⟨m, h1, -, h2⟩ := hd.2.2.1 0 0 q.1 q.2 rfl p hp
  exact ⟨m, h1, h2⟩

theorem list_inj (hd : d.Of γ planeRegion A (RawChain.single q)) {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome)
    (hU : (d.piece m).U = (d.piece m').U) : m = m' := hd.2.1 m m' hm hm' ((entry hd hm).1.trans (entry hd hm').1.symm) hU

theorem list_order (hd : d.Of γ planeRegion A (RawChain.single q)) {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome) :
    lab d.out m < lab d.out m' ↔ (d.piece m).a .left < (d.piece m').a .left := by
  rw [hd.2.2.2 m m' hm hm', (entry hd hm).1, (entry hd hm').1]
  exact ⟨fun h => (h.resolve_left (lt_irrefl _)).2, fun h => Or.inr ⟨rfl, h⟩⟩

theorem lab_att {r : RawChain HField} {x : ℕ → Fin n → Curve} (m : ℕ) : lab (attach (r, x)) m = lab r m := by
  simp only [lab, attach, Option.map_map]
  cases r m <;> rfl

theorem occ_att {r : RawChain HField} {x : ℕ → Fin n → Curve} (m : ℕ) : (attach (r, x) m).isSome ↔ (r m).isSome := by simp [attach]

/-- **The chain of the pieces with the parts of a curve `C` in them does not depend on the list.** -/
theorem deco_unique (hW : GoodWalls (A q.2)) {C : Curve} (hu : ∀ p, IsPiece planeRegion (A q.2) p → ∃! b, IsCrossing p C b)
    (hd : d.Of γ planeRegion A (RawChain.single q)) (hd' : d'.Of γ planeRegion A (RawChain.single q)) {x x' : ℕ → Fin 1 → Curve}
    (h : ∀ m, (d.out m).isSome → IsCrossing (d.piece m) C (x m 0)) (h' : ∀ m, (d'.out m).isSome → IsCrossing (d'.piece m) C (x' m 0)) :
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
  let E : {k // (attach (d.out, x) k).isSome} ≃ {k // (attach (d'.out, x') k).isSome} :=
    (Equiv.subtypeEquivRight occ_att).trans (e.trans (Equiv.subtypeEquivRight occ_att).symm)
  refine beads_congr E (fun k l1 y l2 y' hk hk' => ?_) fun k k' => ?_
  · have k1 : (d.out k.1).isSome := (occ_att _).1 k.2
    have k2 : (d'.out (E k).1).isSome := (f ⟨k.1, k1⟩).2
    obtain ⟨-, p1, o1⟩ := entry hd k1
    obtain ⟨-, p2, o2⟩ := entry hd' k2
    have hU : (d.piece k.1).U = (d'.piece (E k).1).U := (hf ⟨k.1, k1⟩).symm
    have e1 : y = (chg γ hWin (localCoord (d.piece k.1).F) q.1, x k.1) := by
      simp only [attach, o1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk; exact hk.2.symm
    have e2 : y' = (chg γ hWin (localCoord (d'.piece (E k).1).F) q.1, x' (E k).1) := by
      have h3 : attach (d'.out, x') (E k).1 = some (lab d'.out (E k).1, chg γ hWin (localCoord (d'.piece (E k).1).F) q.1, x' (E k).1) := by
        show (d'.out (E k).1).map _ = _
        rw [o2]; rfl
      rw [h3] at hk'
      simp only [Option.some.injEq, Prod.mk.injEq] at hk'; exact hk'.2.symm
    have o : ∀ y : Fin 1 → Curve, y = fun _ => y 0 := fun y => funext fun i => by rw [Subsingleton.elim i 0]
    rw [e1, e2, o (x k.1), o (x' (E k).1)]
    exact same_deco hW p1 p2 hU (hu _ p1) (h _ k1) (h' _ k2) q.1
  · have k1 : (d.out k.1).isSome := (occ_att _).1 k.2
    have k2 : (d.out k'.1).isSome := (occ_att _).1 k'.2
    rw [lab_att, lab_att, lab_att, lab_att, list_order hd k1 k2]
    refine Iff.trans ?_ (list_order hd' (f ⟨k.1, k1⟩).2 (f ⟨k'.1, k2⟩).2).symm
    rw [ha, ha]

end list

/-! ## The curve from its parts -/

/-- What is used of the outward curve `c` (28.K1): `ConeCut`, good walls, and its blocks in the pieces between its walls are intervals, disjoint and dense. -/
structure RunShape (c : Curve) : Prop where
  cut : ConeCut c
  walls : GoodWalls (coneWall c)
  zero : c.run 0 = pt 0
  one : c.run 1 = pole
  through : ∀ p, IsPiece planeRegion (coneWall c) p → c.firstIn p.U < c.lastIn p.U
  apart : ∀ p p', IsPiece planeRegion (coneWall c) p → IsPiece planeRegion (coneWall c) p' → p.U ≠ p'.U →
    c.lastIn p.U ≤ c.firstIn p'.U ∨ c.lastIn p'.U ≤ c.firstIn p.U
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ p, IsPiece planeRegion (coneWall c) p ∧ (Ioo a b ∩ Ioo (c.firstIn p.U) (c.lastIn p.U)).Nonempty

/-- The times of a block. -/
theorem block_in {c : Curve} {U : Region} (h : c.firstIn U < c.lastIn U) : 0 ≤ c.firstIn U ∧ c.lastIn U ≤ 1 := by
  have hs : c.inRegion U ⊆ Icc 0 1 := fun t ht => ht.1
  have hne : (c.inRegion U).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    unfold Curve.firstIn Curve.lastIn at h
    rw [h0, Real.sInf_empty, Real.sSup_empty] at h
    exact lt_irrefl _ h
  exact ⟨le_csInf hne fun t ht => (hs ht).1, csSup_le hne fun t ht => (hs ht).2⟩

/-- **The curve `c'` is the image of `c` under a continuous map `M`**, if this holds for their parts in the pieces of two lists with the same
fields and labels. -/
theorem curve_back {q q' : Dec ⊤ 1} (h : RunShape (q.2 0)) (h' : RunShape (q'.2 0)) {M : SphereMap} (hM : Continuous M) {d d' : CutData}
    (hd : d.Of γ planeRegion coneMid (RawChain.single q)) (hd' : d'.Of γ planeRegion coneMid (RawChain.single q')) (ho : d'.out = d.out)
    (hb : ∀ m, (d.out m).isSome → ((q.2 0).inBlock (d.piece m).U).map M = (q'.2 0).inBlock (d'.piece m).U) : (q.2 0).map M = q'.2 0 := by
  let J := {m // (d.out m).isSome}
  have hp := fun j : J => (entry hd j.2).2.1
  have oc : ∀ j : J, (d'.out j.1).isSome := fun j => by rw [ho]; exact j.2
  have hp' := fun j : J => (entry hd' (oc j)).2.1
  have k := fun j => h.through _ (hp j)
  have k' := fun j => h'.through _ (hp' j)
  have key : ∀ i j : J, (q.2 0).lastIn (d.piece i.1).U ≤ (q.2 0).firstIn (d.piece j.1).U ↔ (q'.2 0).lastIn (d'.piece i.1).U ≤ (q'.2 0).firstIn (d'.piece j.1).U :=
    fun i j => by
      rw [← (h.cut.order _ _ (hp i) (hp j)).2, ← (h'.cut.order _ _ (hp' i) (hp' j)).2]
      have h1 := list_order hd i.2 j.2
      have h2 := list_order hd' (oc i) (oc j)
      rw [ho] at h2
      exact h1.symm.trans h2
  refine (join (f := M ∘ (q.2 0).run) (g := (q'.2 0).run) (s := fun j : J => (q.2 0).firstIn (d.piece j.1).U)
    (t := fun j => (q.2 0).lastIn (d.piece j.1).U) (s' := fun j => (q'.2 0).firstIn (d'.piece j.1).U)
    (t' := fun j => (q'.2 0).lastIn (d'.piece j.1).U) (hM.comp (N17_2Window.continuous_run _))
    (N17_2Window.continuous_run _) (fun j => (block_in (k j)).1) k (fun j => (block_in (k j)).2) (fun j => (block_in (k' j)).1) k'
    (fun j => (block_in (k' j)).2) (fun i j hij => ?_) (fun a b h0 h1 h2 => ?_) (fun a b h0 h1 h2 => ?_) (fun a b h0 h1 h2 => ?_)
    fun j => ?_).trans (N62_7Fin.ofFun_run _)
  · have hne : (d.piece i.1).U ≠ (d.piece j.1).U := fun e => hij (Subtype.ext (list_inj hd i.2 j.2 e))
    exact (h.apart _ _ (hp i) (hp j) hne).imp (fun h1 => ⟨h1, (key i j).1 h1⟩) fun h1 => ⟨h1, (key j i).1 h1⟩
  · obtain ⟨p, hq, hn⟩ := h.dense a b h0 h1 h2
    obtain ⟨m, hm, e⟩ := list_cover hd hq
    exact ⟨⟨m, hm⟩, by simpa only [e] using hn⟩
  · obtain ⟨p, hq, hn⟩ := h'.dense a b h0 h1 h2
    obtain ⟨m, hm, e⟩ := list_cover hd' hq
    exact ⟨⟨m, ho ▸ hm⟩, by simpa only [e] using hn⟩
  · refine run_moves (z := 1) ⟨zero_le_one, le_rfl⟩ ?_ h0 h1 h2
    rw [h'.zero, h'.one]; exact (OnePoint.coe_ne_infty (0 : ℂ)).symm
  · have h1 : Continuous fun u : ℝ => (q.2 0).run ((q.2 0).firstIn (d.piece j.1).U + ((q.2 0).lastIn (d.piece j.1).U - (q.2 0).firstIn (d.piece j.1).U) * u) :=
      (N17_2Window.continuous_run _).comp (by fun_prop)
    exact (N62_7Fin.map_ofFun h1.continuousOn (P := M) (hM.comp h1).continuousOn).symm.trans (hb j.1 j.2)

end MoT.S28C5
