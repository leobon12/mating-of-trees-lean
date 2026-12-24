import MoT.Pf.S19_N19_8f
import MoT.Pf.S19_N1c
import MoT.Sec19N3
import MoT.Pf.S19_N19_3
import MoT.Pf.S19_N19_3w

/-!
# 19.N19.8, the clauses (N) and (E), from the earlier rows

The premises of `n19_8_banks_of` and `n19_8_marks_of` are obtained from the two facts `PieceCharts` and `WallOrder` of
19.N19.1 (the components of a half are the pieces of its walls; the pieces follow each other along each wall), from the
existence of a list of the pieces (`HalfCuts`, a clause of the statement `n19_1_pieces`) and from the typed statement
`n19_3_blocks`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_8

open MoT MoT.Sfc MoT.Pf.S19_N1
open MoT.S19 (BlockChart axisSet axisEnd rootWalls halfWalls IsHalfCut)
open MoT.Pf.S19_N19_4 (FillingFacts)

/-- A piece has no other intervals than any other piece with the same component. -/
lemma piece_sub {W : Side → Curve} {σ : Side → Side} (hσ : ∀ s, σ (σ s) = s) (hsep : Separated W) {p p' : Piece}
    (hp : IsPiece planeRegion (fun s => W (σ s)) p) (hp' : IsPiece planeRegion (fun s => W (σ s)) p')
    (hU : p'.U = p.U) (hpole : pole ∉ p.U) (j : Side) : Ioo (p.a j) (p.b j) ⊆ Ioo (p'.a j) (p'.b j) := by
  have hinj : ∀ s s', σ s = σ s' → s = s' := fun s s' h => by rw [← hσ s, h, hσ s']
  have h01 : ∀ (s : Side), ∀ v ∈ Icc (p'.a s) (p'.b s), v ∈ Icc (0 : ℝ) 1 := fun s v hv =>
    Icc_subset_Icc (piece_a_lt hp' s).1 (piece_a_lt hp' s).2.2 hv
  have h0 := piece_a_lt hp j
  have hlone : ∀ v ∈ Ioo (p.a j) (p.b j), Lone W (σ j) v → v ∈ Icc (p'.a j) (p'.b j) := by
    intro v hv hl
    have hv' : v ∈ p.u j '' Ioi 0 := by rw [(hp.2 j).2.2.2.2.2.2.1]; exact hv
    obtain ⟨x, hx, hxv⟩ := hv'
    have hr := piece_run hp j hx
    obtain ⟨χ⟩ := exists_change hpole (hp.2 .left).1 (hU ▸ (hp'.2 .left).1)
    have hX := realPt_mem_closure_half (j.sign * x)
    have hw : χ.M (realPt (j.sign * x)) ∈ closure half := χ.maps hX
    have he : p'.F (χ.M (realPt (j.sign * x))) = (W (σ j)).run v := by
      rw [← hxv, ← hr.1, χ.eq hX]; rfl
    generalize χ.M (realPt (j.sign * x)) = w at hw he
    by_cases hwh : w ∈ half
    · have hq : p'.F w ∈ p'.U := (hp'.2 j).1.1.1.2.2.1.mapsTo hwh
      refine absurd ?_ (piece_notMem_trace hσ hp' (σ j) hq)
      rw [he]
      exact ⟨v, ⟨h0.1.trans hv.1.le, hv.2.le.trans h0.2.2⟩, rfl⟩
    rcases cases_boundary hw hwh with rfl | rfl | ⟨s, y, hy, rfl⟩
    · rw [(hp'.2 j).1.2.2] at he
      have h1 := (hl (σ j) _ (h01 j _ (right_mem_Icc.2 (piece_a_lt hp' j).2.1.le)) he).2
      exact h1 ▸ right_mem_Icc.2 (piece_a_lt hp' j).2.1.le
    · rw [(hp'.2 j).1.2.1] at he
      have h1 := (hl (σ j) _ (h01 j _ (left_mem_Icc.2 (piece_a_lt hp' j).2.1.le)) he).2
      exact h1 ▸ left_mem_Icc.2 (piece_a_lt hp' j).2.1.le
    · rw [(piece_run hp' s hy).1] at he
      obtain ⟨hk, hv''⟩ := hl (σ s) _ (h01 s _ (Ioo_subset_Icc_self (piece_run hp' s hy).2)) he
      obtain rfl := hinj _ _ hk
      exact hv'' ▸ Ioo_subset_Icc_self (piece_run hp' s hy).2
  have hsub : Ioo (p.a j) (p.b j) ⊆ Icc (p'.a j) (p'.b j) := by
    intro t ht
    constructor
    · by_contra h
      have h1 : p.a j < min (p.b j) (p'.a j) := lt_min h0.2.1 (ht.1.trans (not_le.1 h))
      obtain ⟨v, hv, hl⟩ := exists_lone hsep (σ j) h0.1 h1 ((min_le_left _ _).trans h0.2.2)
      have h2 := hv.2.trans_le (min_le_right _ _)
      linarith [(hlone v ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩ hl).1]
    · by_contra h
      have h1 : max (p.a j) (p'.b j) < p.b j := max_lt h0.2.1 ((not_le.1 h).trans ht.2)
      obtain ⟨v, hv, hl⟩ := exists_lone hsep (σ j) (h0.1.trans (le_max_left _ _)) h1 h0.2.2
      have h2 := (le_max_right _ _).trans_lt hv.1
      linarith [(hlone v ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩ hl).2]
  have h := interior_maximal hsub isOpen_Ioo
  rwa [interior_Icc] at h

variable {Ω : Type} [MeasurableSpace Ω]

/-- 19.N19.1, `PieceCharts`, gives `PiecesOfBlocks`. -/
lemma pieces_of_charts {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hA : PieceCharts γ P h ξ) : PiecesOfBlocks γ P h ξ := by
  filter_upwards [hA] with x hx
  intro η e V hV
  have hw : halfWalls e (rootWalls γ (h x) η).2 = fun s => walk (γ ^ 2) η 0 (e.select s.opp s) := by
    funext s; cases e <;> cases s <;> rfl
  have := (hx e V).1 hV
  rwa [hw] at this

/-- 19.N19.1: each half has a list of its pieces. -/
def HalfCuts (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, ∀ e : Side, ∃ d, IsHalfCut γ (rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))) e d

/-- 19.N19.1, `WallOrder`, gives `PiecesApart`. -/
lemma pieces_apart (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hD : HalfCuts γ P h ξ)
    (hO : WallOrder γ P h ξ) : PiecesApart γ P h ξ := by
  filter_upwards [hO, hD, ae_good_ae γ hγ P h ξ hC] with x ho h1 hg
  intro η e p p' hp hp' hV hV' hne s
  obtain ⟨-, S, h0, -, G⟩ := hg.exists
  set sw : Side → Side := fun s => e.select s.opp s with hswdef
  set W : Side → Curve := fun i => walk (γ ^ 2) η 0 i with hW
  change IsPiece planeRegion (fun s => W (sw s)) p at hp
  change IsPiece planeRegion (fun s => W (sw s)) p' at hp'
  have hsw : ∀ s, sw (sw s) = s := fun s => by cases e <;> cases s <;> rfl
  have hsep : Separated W := separated_walks G h0 (fun s => s) (fun _ => rfl)
  obtain ⟨d, hd⟩ := h1 e
  have hw : halfWalls e (rootWalls γ (h x) η).2 = fun s => W (sw s) := by
    funext s; cases e <;> cases s <;> rfl
  have find : ∀ q : Piece, IsPiece planeRegion (fun s => W (sw s)) q → ∃ m, (d.out m).isSome ∧ (d.piece m).U = q.U := by
    intro q hq
    obtain ⟨m, hm, -, hU⟩ := hd.2.2.1 0 0 (h x) (rootWalls γ (h x) η).2 rfl q (hw ▸ hq)
    exact ⟨m, hm, hU⟩
  have chart : ∀ m, (d.out m).isSome → IsPiece planeRegion (fun s => W (sw s)) (d.piece m) := by
    intro m hm
    obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h', c, hr, hq, -⟩ := hd.1 m l' g hg'
    simp only [RawChain.single] at hr
    split_ifs at hr
    have h3 : (rootWalls γ (h x) η).2 = c := congrArg Prod.snd (Prod.mk.inj (Option.some.inj hr)).2
    rw [← hw, h3]
    exact hq
  have hpole : ∀ q : Piece, IsComp (onSphere (win (halfImage η 0 e))) q.U → pole ∉ q.U := by
    intro q hq hmem
    obtain ⟨w, -, hU⟩ := hq
    obtain ⟨v, -, hv⟩ := connectedComponentIn_subset _ _ (hU ▸ hmem)
    exact OnePoint.coe_ne_infty v hv
  obtain ⟨m, hm, hU⟩ := find p hp
  obtain ⟨m', hm', hU'⟩ := find p' hp'
  have hmm : m ≠ m' := fun h => hne (by rw [← hU, ← hU', h])
  have sub := piece_sub hsw hsep hp (chart m hm) hU (hpole p hV) s
  have sub' := piece_sub hsw hsep hp' (chart m' hm') hU' (hpole p' hV') s
  refine Set.disjoint_left.2 fun t ht ht' => ?_
  have a := sub ht
  have b := sub' ht'
  rcases (ho e d hd s).1 m m' hm hm' hmm with ⟨-, hle⟩ | ⟨-, hle⟩
  · linarith [a.2, b.1]
  · linarith [a.1, b.2]

/-- 19.N19.3 gives that the curve stays in the closed block between two visits. -/
lemma block_stays (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, BlockStays (quantumCurve γ (h x) (ξ x)) := by
  filter_upwards [MoT.Pf.S19_N19_3w.n19_3_blocks γ hγ P h ξ hC 0] with x hx
  intro e U hU s₁ s₂ s h1 h1U h2 h2U hs
  have h3 := ((hx e).1 U hU).2.1 s₁ ⟨h1, by rwa [zero_add]⟩ s₂ ⟨h2, by rwa [zero_add]⟩ s hs
  rwa [zero_add] at h3

/-- **19.N19.8 (N)**, with `PieceCharts`, `HalfCuts` and `WallOrder` of 19.N19.1 as premises. -/
theorem n19_8_banks_of_charts (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hA : PieceCharts γ P h ξ) (hD : HalfCuts γ P h ξ)
    (hO : WallOrder γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (y z : Sph), IsComp (onSphere (win (halfImage η 0 e))) V →
        ChordChart f V y z → ∀ (σ : Side) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ →
          ∃ r ∈ Ioo r₁ r₂, (∀ w ∈ closure half, f w = f (realPt (σ.sign * r)) → w = realPt (σ.sign * r)) ∧
            f (realPt (σ.sign * r)) ∉ closure (pt '' halfImage η 0 e \ closure V) :=
  n19_8_banks_of γ hγ P h ξ hC (pieces_of_charts hA) (pieces_apart γ hγ P h ξ hC hD hO)

/-- **19.N19.8 (E)**, with `PieceCharts`, `HalfCuts` and `WallOrder` of 19.N19.1 and the clause (F) as premises. -/
theorem n19_8_marks_of_charts (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hA : PieceCharts γ P h ξ) (hD : HalfCuts γ P h ξ)
    (hO : WallOrder γ P h ξ) (hF : FillingFacts γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → BlockChart (outward η 0 e) p.U f b →
        ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half) :=
  n19_8_marks_of γ hγ P h ξ hC (pieces_of_charts hA) (pieces_apart γ hγ P h ξ hC hD hO) (block_stays γ hγ P h ξ hC) hF

end MoT.Pf.S19_N19_8
