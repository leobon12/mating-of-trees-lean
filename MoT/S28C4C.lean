import IGBlueprint.Lib.N11_4Rdm2Fms
import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N80_4FinChn
import IGBlueprint.Lib.N9_3_OneLaunch
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S28C3B
import MoT.ForTestWall
import MoT.S28K1Def
import MoT.S13C0D

/-!
# Piece 28.C4, part C: lists of pieces for walls which are functions of the curve; the crossing of a piece (deterministic)

* `of_map`, `of_congr`: the lists of a chain with the curves `f c` are the lists of the chain with the curves `c` and the walls `A ∘ f`.
* `no_entry`: between the ray and itself there is no piece.
* `read_crossing`, `crossing_unique`: the part of `c` in a piece between its walls is `pieceRead p c`, and nothing else.
* `middle_unique`: two middles of one chain are the same chain of decorated surfaces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1 MoT.S28C3 MoT.S13C0

variable {γ : ℝ} {K : Region} {V : Window} {n m : ℕ}

/-- Change of the curves of a bead. -/
def onCurves (f : (Fin n → Curve) → Fin m → Curve) (p : Dec V n) : Dec V m := (p.1, f p.2)

theorem map_some {X Y : Type} {f : X → Y} {r : RawChain X} {i : ℕ} {l : ℝ} {y : Y} :
    r.map f i = some (l, y) ↔ ∃ x, r i = some (l, x) ∧ f x = y := by
  unfold RawChain.map
  rcases r i with _ | ⟨l', x⟩
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨x, ⟨h1, rfl⟩, h2⟩, fun ⟨x', ⟨h1, h2⟩, h3⟩ => ⟨h1, h2 ▸ h3⟩⟩

theorem lab_map {X Y : Type} (f : X → Y) (r : RawChain X) (i : ℕ) : lab (r.map f) i = lab r i := by
  unfold lab RawChain.map; rcases r i with _ | ⟨l, x⟩ <;> rfl

/-- **The lists of the chain with other curves.** -/
theorem of_map (f : (Fin n → Curve) → Fin m → Curve) (A : (Fin m → Curve) → Side → Curve) (r : RawChain (Dec V n)) (d : CutData) :
    d.Of γ K A (r.map (onCurves f)) ↔ d.Of γ K (fun c => A (f c)) r := by
  unfold CutData.Of
  simp only [lab_map]
  refine and_congr (forall₃_congr fun k l' g => imp_congr_right fun _ => ?_) (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  · constructor
    · rintro ⟨l, h, c, h1, h2⟩
      obtain ⟨⟨h', c'⟩, h3, h4⟩ := map_some.1 h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact ⟨l, _, c', h3, h2⟩
    · rintro ⟨l, h, c, h1, h2⟩
      exact ⟨l, h, f c, map_some.2 ⟨_, h1, rfl⟩, h2⟩
  · constructor
    · exact fun H i l h c h1 p hp => H i l h (f c) (map_some.2 ⟨_, h1, rfl⟩) p hp
    · intro H i l h c h1 p hp
      obtain ⟨⟨h', c'⟩, h3, h4⟩ := map_some.1 h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact H i l _ c' h3 p hp

/-- Only the walls of the beads count. -/
theorem of_congr {A A' : (Fin n → Curve) → Side → Curve} {r : RawChain (Dec V n)} (h : ∀ i l g c, r i = some (l, g, c) → A c = A' c)
    {d : CutData} (hd : d.Of γ K A r) : d.Of γ K A' r := by
  refine ⟨fun k l' g hk => ?_, hd.2.1, fun i l g c hi p hp => hd.2.2.1 i l g c hi p (by rw [h i l g c hi]; exact hp), hd.2.2.2⟩
  obtain ⟨l, g', c, h1, h2, h3⟩ := hd.1 k l' g hk
  exact ⟨l, g', c, h1, by rw [← h _ _ _ _ h1]; exact h2, h3⟩

theorem of_iff {A A' : (Fin n → Curve) → Side → Curve} {r : RawChain (Dec V n)} (h : ∀ i l g c, r i = some (l, g, c) → A c = A' c)
    (d : CutData) : d.Of γ K A r ↔ d.Of γ K A' r :=
  ⟨of_congr h, of_congr fun i l g c hi => (h i l g c hi).symm⟩

/-- The same for chains cut. -/
theorem cut_eq_of {A : (Fin n → Curve) → Side → Curve} {A' : (Fin m → Curve) → Side → Curve} {r : RawChain (Dec V n)} {r' : RawChain (Dec V m)}
    (h : ∀ d : CutData, d.Of γ K A r ↔ d.Of γ K A' r') : cut γ K A r = cut γ K A' r' := by
  unfold cut
  have e : (fun d : CutData => d.Of γ K A r) = fun d => d.Of γ K A' r' := funext fun d => propext (h d)
  by_cases H : ∃ d : CutData, d.Of γ K A r
  · have H' : ∃ d : CutData, d.Of γ K A' r' := H.imp fun d => (h d).1
    rw [dite_eq_left H, dite_eq_left H']
    have : ∀ (p q : CutData → Prop) (hp : ∃ d, p d) (hq : ∃ d, q d), p = q → hp.choose = hq.choose := by rintro p q hp hq rfl; rfl
    rw [this _ _ H H' e]
  · rw [dite_eq_right H, dite_eq_right fun H' => H (H'.imp fun d => (h d).2)]

/-! ## Weight zero -/

/-- If the wall of side `s` is the ray, the exterior of this side has no entry. -/
theorem no_entry {r : RawChain (Dec hWin 1)} {s : Side} (h : ∀ i l g c, r i = some (l, g, c) → wall (c 0) s = rayCurve s) {d : CutData}
    (hd : d.Of γ half (extWalls s) r) (j : ℕ) : d.out j = none := by
  rcases e : d.out j with _ | ⟨l', g⟩
  · rfl
  · obtain ⟨l, g', c, h1, h2, -⟩ := hd.1 j l' g e
    have hw : extWalls s c = fun _ => rayCurve s := by
      funext t; unfold extWalls; split_ifs
      · rfl
      · exact h _ _ _ _ h1
    rw [hw] at h2
    exact (no_piece s _ h2).elim

/-! ## The crossing of a piece -/

variable {c : Curve} {p : Piece}

theorem closure_piece (h : WallShape c) (hp : IsPiece half (wall c) p) :
    ContinuousOn p.F (closure half) ∧ InjOn p.F (closure half) ∧ closure p.U = p.F '' closure half :=
  have hi := piece_inj h hp
  ⟨(hp.2 .left).1.1.2, hi, (N38_1Fin.frontier_strip (⟨(hp.2 .left).1, hi⟩ : StripChart p.F p.U _ _)).2.1⟩

theorem map_congr' {f g : SphereMap} {c : Curve} (h : ∀ z ∈ c.trace, f z = g z) : c.map f = c.map g :=
  N1_2.ofFun_congr fun t ht => h _ ⟨t, ht, rfl⟩

/-- **The part of `c` in a piece, in the chart.** -/
theorem read_crossing (h : WallShape c) (hp : IsPiece half (wall c) p) : S28K1.IsCrossing p c (pieceRead p c) := by
  obtain ⟨hF, hi, hcl⟩ := closure_piece h hp
  obtain ⟨-, t1, t2, hsub⟩ := h.through p hp
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hcc' : IsCompact (closure p.U) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn p.F (closure half)) (closure p.U) := by
    rw [hcl]; exact N14_1.continuousOn_inverseOn hcc hF hi
  have hspec : ∀ {y : Sph}, y ∈ closure p.U → InverseOn p.F (closure half) y ∈ closure half ∧
      p.F (InverseOn p.F (closure half) y) = y := fun hy => N14_1.inverseOn_spec (by rw [← hcl]; exact hy)
  have hback : ∀ x ∈ closure half, InverseOn p.F (closure half) (p.F x) = x := fun x hx => by
    obtain ⟨k1, k2⟩ := hspec (y := p.F x) (by rw [hcl]; exact mem_image_of_mem _ hx)
    exact hi k1 hx k2
  have hm : MapsTo (InverseOn p.F (closure half)) (closure p.U) (closure half) := fun y hy => (hspec hy).1
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := InverseOn p.F (closure half) ∘ (c.inBlock p.U).run)
    (hinv.comp (N17_2Window.continuous_run _).continuousOn fun t ht => hsub ⟨t, ht, rfl⟩)
  refine ⟨⟨hφ.start.trans ?_, hφ.finish.trans ?_, ?_⟩, ?_⟩
  · show InverseOn p.F (closure half) (c.inBlock p.U).start = pt 0
    rw [t1]; exact hback _ (by simpa [realPt] using N9_8.realPt_mem_closure_half 0)
  · show InverseOn p.F (closure half) (c.inBlock p.U).finish = pole
    rw [t2]; exact hback _ N34_4.OfChordMeas.pole_mem_cl
  · unfold pieceRead
    rw [N61_3Fin.map_trace (hinv.mono hsub)]
    rintro _ ⟨y, hy, rfl⟩; exact hm (hsub hy)
  · unfold pieceRead
    rw [N17_2Chart.map_map hcc' hcc hsub hinv hm hF]
    refine (map_congr' (g := id) fun z hz => (hspec (hsub hz)).2).trans ?_
    exact N61_1.map_id_curve _

/-- **There is no other crossing.** -/
theorem crossing_unique (h : WallShape c) (hp : IsPiece half (wall c) p) {b : Curve} (hb : S28K1.IsCrossing p c b) : b = pieceRead p c := by
  obtain ⟨hF, hi, hcl⟩ := closure_piece h hp
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hcc' : IsCompact (closure p.U) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn p.F (closure half)) (closure p.U) := by
    rw [hcl]; exact N14_1.continuousOn_inverseOn hcc hF hi
  unfold pieceRead
  rw [← hb.2, N17_2Chart.map_map hcc hcc' hb.1.2.2 hF (fun x hx => by rw [hcl]; exact mem_image_of_mem _ hx) hinv]
  refine ((map_congr' (g := id) fun z hz => ?_).trans (N61_1.map_id_curve _)).symm
  obtain ⟨k1, k2⟩ := N14_1.inverseOn_spec (f := p.F) (K := closure half) ⟨z, hb.1.2.2 hz, rfl⟩
  exact hi k1 (hb.1.2.2 hz) k2

/-! ## The middle is one chain of decorated surfaces -/

/-- Two lists with a bijection of the entries, which keeps the objects and the order, are one chain. -/
theorem beads_eq {s t : RawChain (Dec hWin n)} (e : {m // (s m).isSome} ≃ {m // (t m).isSome})
    (h1 : ∀ m l g l' g', s m.1 = some (l, g) → t (e m).1 = some (l', g') → DBead.mk γ g = DBead.mk γ g')
    (h2 : ∀ m m', lab s m.1 < lab s m'.1 ↔ lab t (e m).1 < lab t (e m').1) : beads γ s = beads γ t := by
  have hs : ∀ (u : RawChain (Dec hWin n)) (m : ℕ), (u.map (DBead.mk γ) m).isSome ↔ (u m).isSome := fun u m => by
    simp [RawChain.map]
  have hl : ∀ (u : RawChain (Dec hWin n)) (m : ℕ) (hm : (u.map (DBead.mk γ) m).isSome),
      ((u.map (DBead.mk γ) m).get hm).1 = lab u m := fun u m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    simp [RawChain.map, hg, lab]
  have hl2 : ∀ (u : RawChain (Dec hWin n)) (m : ℕ) (hm : (u.map (DBead.mk γ) m).isSome),
      ∃ l g, u m = some (l, g) ∧ ((u.map (DBead.mk γ) m).get hm).2 = DBead.mk γ g := fun u m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    exact ⟨l, g, hg, by simp [RawChain.map, hg]⟩
  refine Quotient.sound ⟨(Equiv.subtypeEquivRight (hs s)).trans (e.trans (Equiv.subtypeEquivRight (hs t)).symm),
    fun m => ?_, fun m m' => ?_⟩
  · have hm := (hs s m.1).1 m.2
    obtain ⟨l, g, e1, e2⟩ := hl2 s m.1 m.2
    obtain ⟨l', g', e1', e2'⟩ := hl2 t (e ⟨m.1, hm⟩).1 ((hs t _).2 (e ⟨m.1, hm⟩).2)
    exact e2.trans ((h1 ⟨m.1, hm⟩ l g l' g' e1 e1').trans e2'.symm)
  · have e3 := h2 ⟨m.1, (hs s m.1).1 m.2⟩ ⟨m'.1, (hs s m'.1).1 m'.2⟩
    rw [← hl s m.1 m.2, ← hl s m'.1 m'.2, ← hl t _ ((hs t _).2 (e ⟨m.1, _⟩).2), ← hl t _ ((hs t _).2 (e ⟨m'.1, _⟩).2)] at e3
    exact e3

theorem pole_half : pole ∉ half := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e

theorem dil_back {α : ℝ} (hα : 0 < α) (b : Curve) : (b.map (dilation α)).map (dilation α⁻¹) = b := by
  rw [N73_1Fin.map_map_univ _ (N61_1.continuous_dilation hα.ne') (N61_1.continuous_dilation (inv_pos.2 hα).ne'), N61_1.dil_inv_comp hα.ne',
    N61_1.map_id_curve]

/-- Two pieces with one domain, with their crossings, are the same decorated surface. -/
theorem same_deco (h : WallShape c) (hA : GoodWalls (wall c)) {p p' : Piece} (hp : IsPiece half (wall c) p) (hp' : IsPiece half (wall c) p')
    (hU : p.U = p'.U) {b b' : Curve} (hb : S28K1.IsCrossing p c b) (hb' : S28K1.IsCrossing p' c b') (g : HField) :
    DBead.mk γ (chg γ hWin (localCoord p.F) g, fun _ : Fin 1 => b) = DBead.mk γ (chg γ hWin (localCoord p'.F) g, fun _ => b') := by
  obtain ⟨α, hα, h1, h2, -, ea, eb⟩ := determined hA hp' hp hU.symm pole_half
  have hsub : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 (fun h => pole_half (hsub h))
  have hc : Conf (localCoord p.F) hWin hWin := ⟨d1, b1.injOn, fun z hz => by
    obtain ⟨w, hw, e⟩ := hsub (b1.mapsTo hz)
    exact OnePoint.coe_injective e ▸ hw⟩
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
  have hcr : S28K1.IsCrossing p c (b'.map (dilation α)) := by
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
      exact map_congr' fun z hz => (hF z (k3 hz)).symm
  have hbb : b'.map (dilation α) = b := (crossing_unique h hp hcr).trans (crossing_unique h hp hb).symm
  refine (DBead.mk_eq_iff γ _ _).2 ⟨α, hα, Prod.ext ?_ (funext fun _ => ?_)⟩
  · show _ = chg γ hWin (mulChart α) (chg γ hWin (localCoord p.F) g)
    rw [chg_comp γ hc (conf_mul_half hα)]
    exact MoT.S13C0.chg_congr g fun z hz => congrArg value (h1 z hz)
  · show b' = b.map (atInfinity (mulChart (α : ℂ)⁻¹))
    rw [← hbb, ← Complex.ofReal_inv]
    exact (dil_back hα b').symm

/-- **The middle does not depend on the list.** -/
theorem middle_unique {r m m' : RawChain (Dec hWin 1)} (h : ∀ i l g c, r i = some (l, g, c) → WallShape (c 0) ∧ GoodWalls (wall (c 0)))
    (hm : IsMiddle γ half midWalls r m) (hm' : IsMiddle γ half midWalls r m') : beads γ m = beads γ m' := by
  obtain ⟨d, hd, e1, e2⟩ := hm
  obtain ⟨d', hd', e1', e2'⟩ := hm'
  have ex : ∀ {d d' : CutData}, d.Of γ half midWalls r → d'.Of γ half midWalls r → ∀ m : {m // (d.out m).isSome},
      ∃ m' : {m // (d'.out m).isSome}, d'.idx m' = d.idx m ∧ (d'.piece m').U = (d.piece m).U := by
    intro d d' hd hd' m
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 m.2
    obtain ⟨l, h, c, h1, h2, -⟩ := hd.1 _ _ _ hg
    obtain ⟨m', h3, h4, h5⟩ := hd'.2.2.1 _ _ _ _ h1 _ h2
    exact ⟨⟨m', h3⟩, h4, h5⟩
  choose f hf1 hf2 using ex hd hd'
  choose g hg1 hg2 using ex hd' hd
  let e : {m // (d.out m).isSome} ≃ {m // (d'.out m).isSome} :=
    { toFun := f
      invFun := g
      left_inv := fun m => Subtype.ext (hd.2.1 _ _ (g (f m)).2 m.2 ((hg1 _).trans (hf1 _)) ((hg2 _).trans (hf2 _)))
      right_inv := fun m => Subtype.ext (hd'.2.1 _ _ (f (g m)).2 m.2 ((hf1 _).trans (hg1 _)) ((hf2 _).trans (hg2 _))) }
  have ha : ∀ m, (d'.piece (f m)).a = (d.piece m).a := by
    intro m
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 m.2
    obtain ⟨⟨l'', g'⟩, hg'⟩ := Option.isSome_iff_exists.1 (f m).2
    obtain ⟨l, k, c, h1, h2, -⟩ := hd.1 _ _ _ hg
    obtain ⟨l2, k', c', h1', h2', -⟩ := hd'.1 _ _ _ hg'
    rw [hf1, h1] at h1'
    simp only [Option.some.injEq, Prod.mk.injEq] at h1'
    obtain ⟨rfl, rfl, rfl⟩ := h1'
    obtain ⟨α, -, -, -, -, h3, -⟩ := determined (h _ _ _ _ h1).2 h2' h2 (hf2 m) pole_half
    exact h3
  have hs : ∀ {m : RawChain (Dec hWin 1)} {d : CutData}, forget m = d.out → ∀ k, (m k).isSome ↔ (d.out k).isSome := fun {m d} e k => by
    rw [← e]; simp [forget, RawChain.map]
  have hl : ∀ {m : RawChain (Dec hWin 1)} {d : CutData}, forget m = d.out → ∀ k, lab m k = lab d.out k := fun {m d} e k => by
    rw [← e]; exact (lab_map _ _ _).symm
  let E : {k // (m k).isSome} ≃ {k // (m' k).isSome} :=
    (Equiv.subtypeEquivRight (hs e1)).trans (e.trans (Equiv.subtypeEquivRight (hs e1')).symm)
  refine beads_eq E (fun k l1 x l2 x' hk hk' => ?_) fun k k' => ?_
  · obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := x'
    have h5 : d.out k.1 = some (l1, x1) := by rw [← e1]; exact map_some.2 ⟨_, hk, rfl⟩
    have h5' : d'.out (E k).1 = some (l2, y1) := by rw [← e1']; exact map_some.2 ⟨_, hk', rfl⟩
    obtain ⟨l, z, c, h1, h2, rfl⟩ := hd.1 _ _ _ h5
    obtain ⟨l', z', c', h1', h2', rfl⟩ := hd'.1 _ _ _ h5'
    have hk1 : (d.out k.1).isSome := (hs e1 k.1).1 k.2
    have j1 : d'.idx (E k).1 = d.idx k.1 := hf1 ⟨k.1, hk1⟩
    have j2 : (d'.piece (E k).1).U = (d.piece k.1).U := hf2 ⟨k.1, hk1⟩
    have c1 := e2 _ _ _ _ _ _ _ hk h1
    have c2 := e2' _ _ _ _ _ _ _ hk' h1'
    rw [j1, h1] at h1'
    simp only [Option.some.injEq, Prod.mk.injEq] at h1'
    obtain ⟨rfl, rfl, rfl⟩ := h1'
    obtain ⟨s1, s2⟩ := h _ _ _ _ h1
    have s3 := same_deco (γ := γ) s1 s2 h2 h2' j2.symm c1 c2 z
    have q : ∀ x : Fin 1 → Curve, x = fun _ => x 0 := fun x => funext fun i => by rw [Subsingleton.elim i 0]
    rw [q x2, q y2]; exact s3
  · have hk : (d.out k.1).isSome := (hs e1 k.1).1 k.2
    have hk' : (d.out k'.1).isSome := (hs e1 k'.1).1 k'.2
    rw [hl e1, hl e1, hl e1', hl e1', hd.2.2.2 _ _ hk hk', hd'.2.2.2 _ _ ((hs e1' _).1 (E k).2) ((hs e1' _).1 (E k').2)]
    show _ ↔ lab r (d'.idx (f ⟨k.1, hk⟩)) < lab r (d'.idx (f ⟨k'.1, hk'⟩)) ∨
      (d'.idx (f ⟨k.1, hk⟩) = d'.idx (f ⟨k'.1, hk'⟩) ∧ (d'.piece (f ⟨k.1, hk⟩)).a .left < (d'.piece (f ⟨k'.1, hk'⟩)).a .left)
    rw [hf1, hf1, ha, ha]

/-- **A middle exists** as soon as a list exists. -/
theorem middle_exists {r : RawChain (Dec hWin 1)} (h : ∀ i l g c, r i = some (l, g, c) → WallShape (c 0)) {d : CutData}
    (hd : d.Of γ half midWalls r) : ∃ m, IsMiddle γ half midWalls r m := by
  let cu : ℕ → Curve := fun k => ((r (d.idx k)).map fun x => x.2.2 0).getD default
  refine ⟨fun k => (d.out k).map fun q => (q.1, q.2, fun _ => pieceRead (d.piece k) (cu k)), d, hd, ?_, fun k l g b l' z c hk hr => ?_⟩
  · funext k
    show ((d.out k).map _).map _ = _
    rw [Option.map_map]; exact congrFun Option.map_id _
  · obtain ⟨⟨l1, g1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hk
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    obtain ⟨l2, z2, c2, h3, h4, -⟩ := hd.1 _ _ _ h1
    rw [h3] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    have e : cu k = c2 0 := by simp [cu, h3]
    rw [e]
    exact read_crossing (h _ _ _ _ h3) h4

end MoT.S28C4
