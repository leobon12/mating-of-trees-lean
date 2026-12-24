import MoT.Pf.S19_N1f
import MoT.Pf.S19_N1o
import MoT.Pf.S19_N19_8fill
import MoT.Pf.S19_N19_8g
import MoT.Sec19N3
import MoT.Pf.S19_N19_8f

/-!
# Joining, part I: `halfFields`

The chart of a block of a half in which the filling is seen is the chart of the piece between the two root walks up to a dilation (19.N19.8 (E)), so
the list of the blocks is a list of the pieces; its order is that of 19.N19.3 (`n19_3_order`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.JNH

open MoT.Sfc MoT.S19 MoT.Pf.S19_N1 MoT.Pf.S19_N19_8

variable {Ω : Type} [MeasurableSpace Ω]

theorem halfWalls_eq (γ : ℝ) (h : PlaneField) (η : Contour) (e : Side) :
    halfWalls e (rootWalls γ h η).2 = fun s => walk (γ ^ 2) η 0 (e.select s.opp s) := by
  funext s; cases e <;> cases s <;> rfl

/-- 17.2 and 18.1 at the time zero, for the pieces of 19.N19.1. -/
theorem root_good (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    RootGood γ P h ξ := ae_good_zero γ hγ P h ξ hC

theorem piece_charts (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    PieceCharts γ P h ξ := by
  have hc := MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC
  refine pieceCharts_of γ hγ P h ξ hC (root_good γ hγ P h ξ hC) ?_ ?_
  · filter_upwards [hc] with x hx using ⟨hx.1, hx.2.1, hx.2.2.1⟩
  · filter_upwards [hc] with x hx
    obtain ⟨-, -, -, -, -, τ, -, h0, hτ⟩ := hx
    exact ⟨τ, h0, hτ⟩

theorem pieces_apart' (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    PiecesApart γ P h ξ := by
  filter_upwards [root_good γ hγ P h ξ hC] with x hx
  obtain ⟨S, h0, G⟩ := hx
  intro η e p p' hp hp' _ _ hne s
  refine Pf.S19_N1o.disjoint_intervals (separated_walks G h0 (fun s => e.select s.opp s) fun s => by cases e <;> cases s <;> rfl) ?_ hp hp' hne s
  intro s t ht hc
  have : t ∈ (walk (γ ^ 2) η 0 (e.select s.opp s)).times pole := ⟨Ioo_subset_Icc_self ht, hc⟩
  rw [(G.ends 0 h0 (e.select s.opp s)).2.2] at this
  exact ht.2.ne this

/-- **19.N19.8 (E) without premises**: the chart of a block is the chart of the piece up to a dilation. -/
theorem marks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → BlockChart (outward η 0 e) p.U f b →
        ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half) :=
  n19_8_marks_of γ hγ P h ξ hC (pieces_of_charts (piece_charts γ hγ P h ξ hC)) (pieces_apart' γ hγ P h ξ hC)
    (block_stays γ hγ P h ξ hC) (Pf.S19_N19_8fill.n19_8_filling γ hγ P h ξ hC)

/-- A piece in another chart, the chart followed by a dilation. -/
theorem piece_dilate {A : Side → Curve} {p : Piece} (hp : IsPiece planeRegion A p) {f : SphereMap} {a : ℝ} (ha : 0 < a) {x y : Sph}
    (hf : ChordChart f p.U x y) (he : EqOn f (p.F ∘ dilation a) (closure half)) :
    IsPiece planeRegion A ⟨p.U, f, p.a, p.b, fun s r => p.u s (a * r)⟩ := by
  have hd : ∀ r : ℝ, f (realPt r) = p.F (realPt (a * r)) := fun r => by
    rw [he (realPt_mem_closure_half r)]
    exact congrArg p.F (MoT.Pf.S19_N19_4.dilation_realPt a r)
  have h0 : pt 0 = realPt 0 := rfl
  have hinf : (pole : Sph) ∈ closure half := Lib.N1_1.pole_mem_closure_half
  refine ⟨hp.1, fun s => ⟨⟨hf.1, ?_, ?_⟩, ?_⟩⟩
  · show f (pt 0) = _
    rw [h0, hd, mul_zero]; exact (hp.2 s).1.2.1
  · show f pole = _
    rw [he hinf]; exact (hp.2 s).1.2.2
  · obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := (hp.2 s).2
    refine ⟨r1, r2, r3, r4.comp (continuous_const.mul continuous_id).continuousOn fun r hr => mul_pos ha hr,
      fun r hr r' hr' hrr => r5 (mul_pos ha hr) (mul_pos ha hr') (mul_lt_mul_of_pos_left hrr ha), ?_, fun r hr => ?_⟩
    · rw [← r6]
      ext t
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨a * r, mul_pos ha hr, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r / a, div_pos hr ha, by show p.u s (a * (r / a)) = _; rw [mul_div_cancel₀ _ ha.ne']⟩
    · show f (realPt (s.sign * r)) = _
      rw [hd, show a * (s.sign * r) = s.sign * (a * r) by ring]
      exact r7 _ (mul_pos ha hr)

/-- **The fields of the blocks of a half are the chain of the half of the cut along the root walks.** -/
theorem halfFields : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (r : RawChain (Dec hWin 1)), IsHalf γ (h x) η 0 e r →
        plainBeads γ (forget r) = halfChain γ e (rootWalls γ (h x) η) := by
  intro Ω _ γ hγ P h ξ hC
  filter_upwards [root_good γ hγ P h ξ hC, piece_charts γ hγ P h ξ hC, marks γ hγ P h ξ hC, n19_3_order γ hγ P h ξ hC 0] with x hx hA hM hO
  obtain ⟨S, h0, G⟩ := hx
  intro η e r hr
  obtain ⟨V, hV1, hV2⟩ := hr
  have hw := halfWalls_eq γ (h x) η e
  -- the piece of a block, in the chart of the block
  have key : ∀ n, ∃ p : Piece, ∀ l q, r n = some (l, q) → p.U = V n ∧ IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p ∧
      q.1 = chg γ hWin (localCoord p.F) (h x) := by
    intro n
    cases hn : r n with
    | none => exact ⟨default, fun l q hq => by cases hq⟩
    | some z =>
      obtain ⟨l, q⟩ := z
      obtain ⟨k1, -, f, a, b, hf, hq, hs, hfin, htr, hmap⟩ := hV1 n l q hn
      obtain ⟨p, hp, hpU⟩ := (hA e (V n)).1 k1
      rw [hw] at hp
      rw [← hpU] at k1 hf hmap
      obtain ⟨c, hc, he⟩ := hM e p f (q.2 0) hp k1 ⟨⟨a, b, hf⟩, hs, hfin, htr, hmap⟩
      refine ⟨⟨p.U, f, p.a, p.b, fun s r => p.u s (c * r)⟩, fun l' q' hq' => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq')
      exact ⟨hpU, piece_dilate hp hc hf he, hq⟩
  choose p hp using key
  let d : CutData := ⟨fun _ => 0, p, forget r⟩
  have some_of : ∀ m, (d.out m).isSome → ∃ l q, r m = some (l, q) := fun m hm => by
    have : (r m).isSome := by
      have h1 : ((r m).map fun z => (z.1, Prod.fst z.2)).isSome := hm
      rwa [Option.isSome_map] at h1
    obtain ⟨⟨l, q⟩, e⟩ := Option.isSome_iff_exists.1 this
    exact ⟨l, q, e⟩
  have hd : d.Of γ planeRegion (halfWalls e) (RawChain.single (rootWalls γ (h x) η)) := by
    refine ⟨fun m l' g hg => ?_, fun m m' hm hm' _ hU => ?_, fun i l k c hi q hq => ?_, fun m m' hm hm' => ?_⟩
    · obtain ⟨l, q, hq⟩ := some_of m (by rw [hg]; rfl)
      have h1 : (r m).map (fun z => (z.1, Prod.fst z.2)) = some (l', g) := hg
      rw [hq] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
      obtain ⟨-, k2, k3⟩ := hp m _ _ hq
      exact ⟨0, h x, (rootWalls γ (h x) η).2, rfl, hw ▸ k2, k3⟩
    · obtain ⟨l, q, hq⟩ := some_of m hm
      obtain ⟨l', q', hq'⟩ := some_of m' hm'
      have e1 : V m = V m' := (hp m _ _ hq).1.symm.trans (hU.trans (hp m' _ _ hq').1)
      exact (hV2 _ (hV1 m _ _ hq).1).unique ⟨by rw [hq]; rfl, rfl⟩ ⟨by rw [hq']; rfl, e1.symm⟩
    · unfold RawChain.single at hi
      split_ifs at hi with h1
      have hqc : c = (rootWalls γ (h x) η).2 := (congrArg Prod.snd (Prod.mk.inj (Option.some.inj hi)).2).symm
      rw [hqc] at hq
      obtain ⟨m, ⟨hm, hVm⟩, -⟩ := hV2 q.U ((hA e q.U).2 ⟨q, hq, rfl⟩)
      obtain ⟨⟨l1, q1⟩, hq1⟩ := Option.isSome_iff_exists.1 hm
      refine ⟨m, ?_, h1.symm, (hp m _ _ hq1).1.trans hVm⟩
      show ((r m).map fun z => (z.1, Prod.fst z.2)).isSome
      rw [hq1]; rfl
    · obtain ⟨l, q, hq⟩ := some_of m hm
      obtain ⟨l', q', hq'⟩ := some_of m' hm'
      have lb : ∀ {k l q}, r k = some (l, q) → lab d.out k = l := fun {k l q} hk => by
        show (((r k).map fun z => (z.1, Prod.fst z.2)).map Prod.fst).getD 0 = l
        rw [hk]; rfl
      rw [lb hq, lb hq']
      obtain ⟨a1, a2, -⟩ := hp m _ _ hq
      obtain ⟨b1, b2, -⟩ := hp m' _ _ hq'
      obtain ⟨c1, c2, -⟩ := hV1 m _ _ hq
      obtain ⟨d1, d2, -⟩ := hV1 m' _ _ hq'
      have h3 : lab (RawChain.single (rootWalls γ (h x) η)) (d.idx m) < lab (RawChain.single (rootWalls γ (h x) η)) (d.idx m') ↔ False :=
        iff_false_intro (lt_irrefl _)
      rw [h3, false_or, c2, d2]
      by_cases hU : V m = V m'
      · have e1 : m = m' := (hV2 _ c1).unique ⟨by rw [hq]; rfl, rfl⟩ ⟨by rw [hq']; rfl, hU.symm⟩
        subst e1
        exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h.2 (lt_irrefl _)⟩
      · have := hO e (p m) (p m') a2 b2 (a1 ▸ c1) (b1 ▸ d1) (by rw [a1, b1]; exact hU)
        rw [a1, b1] at this
        exact ⟨fun h => ⟨rfl, this.2 h⟩, fun h => this.1 h.2⟩
  refine (cut_eq_of γ (halfWalls e) _ (fun i l k c hi => ?_) hd).symm
  unfold RawChain.single at hi
  split_ifs at hi
  have hqc : c = (rootWalls γ (h x) η).2 := (congrArg Prod.snd (Prod.mk.inj (Option.some.inj hi)).2).symm
  rw [hqc, hw]
  exact separated_walks G h0 (fun s => e.select s.opp s) fun s => by cases e <;> cases s <;> rfl

end MoT.JNH
