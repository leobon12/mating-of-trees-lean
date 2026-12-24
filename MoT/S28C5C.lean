import MoT.S28C5B
import MoT.S13R1G
import MoT.S28C5N
import MoT.Sk28Def

/-!
# Piece 28.C5, part C: the walls and the middle determine the curve, for whole chains (deterministic)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.Sk28 MoT.S28C1 MoT.S28C3 MoT.S28C4 MoT.S13C0 MoT.S13R1 MoT.S16RB

variable {γ : ℝ} {n : ℕ}

/-- The chain with the walls as curves: `f` gives the walls of a curve as the curves of a fan. -/
def onWalls (f : Curve → Fin n → Curve) (r : RawChain (Dec hWin 1)) : RawChain (Dec hWin n) := r.map (onCurves fun c => f (c 0))

/-- What is used of a bead with its curve: the shape of the walls, and that they are the walls of the sector `i` of the curves `f c`. -/
structure Neatly (f : Curve → Fin n → Curve) (i : Fin (n + 1)) (c : Curve) : Prop where
  shape : WallShape c
  good : GoodWalls (wall c)
  walls : MoT.walls i (f c) = wall c

theorem middle_spec {r : RawChain (Dec hWin 1)} (h : ∃ m, IsMiddle γ half midWalls r m) : IsMiddle γ half midWalls r (mid γ r) := by
  unfold mid middle; rw [dite_eq_left h]; exact h.choose_spec

/-- **The walls and the middle determine the curve.** If two chains are the same chain of surfaces with their walls, and their middles are
the same with the traversals, they are the same with their curves. -/
theorem walls_and_middle {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {r r' : RawChain (Dec hWin 1)}
    (hr : ∀ j l g c, r j = some (l, g, c) → Neatly f i (c 0)) (hr' : ∀ j l g c, r' j = some (l, g, c) → Neatly f i (c 0))
    (hm : ∃ m, IsMiddle γ half midWalls r m) (hm' : ∃ m, IsMiddle γ half midWalls r' m) (hg : IsGood γ (forget (mid γ r)))
    (hw : beads γ (onWalls f r) = beads γ (onWalls f r')) (hb : beads γ (mid γ r) = beads γ (mid γ r')) : beads γ r = beads γ r' := by
  obtain ⟨K⟩ := exists_lk hw
  obtain ⟨d, hd, e1, e2⟩ := middle_spec hm
  have sw : ∀ {u : RawChain (Dec hWin 1)}, (∀ j l g c, u j = some (l, g, c) → Neatly f i (c 0)) → ∀ d : CutData,
      d.Of γ half midWalls u ↔ d.Of γ half (MoT.walls i) (onWalls f u) := fun {u} hu d =>
    (of_iff (fun j l g c hj => (hu j l g c hj).walls.symm) d).trans (of_map (fun c => f (c 0)) (MoT.walls i) u d).symm
  -- the list of the pieces, moved to the other chain
  have hdw := (sw hr d).1 hd
  set d' := moveCut K i d with hd'
  have hdw' : d'.Of γ half (MoT.walls i) (onWalls f r') := moveCut_of K hdw
  have hd2 : d'.Of γ half midWalls r' := (sw hr' d').2 hdw'
  have sh' : ∀ j l g c, r' j = some (l, g, c) → WallShape (c 0) := fun j l g c h => (hr' j l g c h).shape
  obtain ⟨m', k1, k2⟩ := middle_on sh' hd2
  have h1 : beads γ m' = beads γ (mid γ r') :=
    middle_unique (fun j l g c h => ⟨(hr' j l g c h).shape, (hr' j l g c h).good⟩) ⟨d', hd2, k1, k2⟩ (middle_spec hm')
  -- so the crossings are the same curves in the charts
  have h2 : mid γ r = m' := rigid (e1.trans k1.symm) hg (hb.trans h1.symm)
  have hs : ∀ (u : RawChain (Dec hWin 1)) (m : ℕ), (u m).isSome ↔ (onWalls f u m).isSome := fun u m => by simp [onWalls, RawChain.map]
  have hl : ∀ (u : RawChain (Dec hWin 1)) (m : ℕ), lab (onWalls f u) m = lab u m := fun u m => S28C4.lab_map _ _ _
  let E : {m // (r m).isSome} ≃ {m // (r' m).isSome} :=
    (Equiv.subtypeEquivRight (hs r)).trans (K.e.trans (Equiv.subtypeEquivRight (hs r')).symm)
  refine beads_eq E (fun j l x l' x' hj hj' => ?_) fun j j' => ?_
  swap
  · have := K.ord ⟨j.1, (hs r _).1 j.2⟩ ⟨j'.1, (hs r _).1 j'.2⟩
    rwa [hl, hl, hl, hl] at this
  obtain ⟨g, c⟩ := x
  obtain ⟨g', c'⟩ := x'
  let jw : Oc (onWalls f r) := ⟨j.1, (hs r _).1 j.2⟩
  have ha := K.pos jw
  set a := K.a jw with hadef
  obtain ⟨l₁, h3⟩ := K.obj jw l (g, f (c 0)) (map_some.2 ⟨_, hj, rfl⟩)
  have h4 : onWalls f r' (K.e jw).1 = some (l', g', f (c' 0)) := map_some.2 ⟨_, hj', rfl⟩
  rw [h4] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, h5⟩ := h3
  have h6 : g' = chg γ hWin (mulChart (a : ℂ)) g := congrArg Prod.fst h5
  have h7 : f (c' 0) = fun s => (f (c 0) s).map (mul (a : ℂ)⁻¹) := congrArg Prod.snd h5
  have nc := hr _ _ _ _ hj
  have nc' := hr' _ _ _ _ hj'
  -- the pieces in this bead
  let J := {k // (d.out k).isSome ∧ d.idx k = j.1}
  have hidx : ∀ {k}, (d.out k).isSome → d.idx k = j.1 → d'.idx k = (E j).1 ∧ d'.piece k = movePc a (wall (c 0)) (d.piece k) := by
    intro k hk e
    have ho : (onWalls f r (d.idx k)).isSome := occ_of hdw hk
    have e3 : (⟨d.idx k, ho⟩ : Oc (onWalls f r)) = jw := Subtype.ext e
    refine ⟨(moveCut_idx K ho).trans (by rw [e3]; rfl), (moveCut_piece K ho).trans ?_⟩
    rw [e3, e, cvs_eq (show onWalls f r j.1 = some (l, g, f (c 0)) from map_some.2 ⟨_, hj, rfl⟩), nc.walls]
  have hpc : ∀ k : J, IsPiece half (wall (c 0)) (d.piece k.1) := fun k => by
    obtain ⟨⟨l2, g2⟩, h8⟩ := Option.isSome_iff_exists.1 k.2.1
    obtain ⟨l3, z, c3, h9, h10, -⟩ := hd.1 _ _ _ h8
    rw [k.2.2, hj] at h9
    simp only [Option.some.injEq, Prod.mk.injEq] at h9
    obtain ⟨rfl, rfl, rfl⟩ := h9
    exact h10
  have hout : ∀ k, (d'.out k).isSome ↔ (d.out k).isSome := fun k => Iff.rfl
  have hpc' : ∀ k : J, IsPiece half (wall (c' 0)) (d'.piece k.1) := fun k => by
    obtain ⟨⟨l2, g2⟩, h8⟩ := Option.isSome_iff_exists.1 k.2.1
    obtain ⟨l3, z, c3, h9, h10, -⟩ := hd2.1 _ _ _ (show d'.out k.1 = _ from h8)
    rw [(hidx k.2.1 k.2.2).1, hj'] at h9
    simp only [Option.some.injEq, Prod.mk.injEq] at h9
    obtain ⟨rfl, rfl, rfl⟩ := h9
    exact h10
  have hM : Continuous (mul (a : ℂ)⁻¹) := continuous_mulSph (inv_ne ha)
  have key : (c 0).map (mul (a : ℂ)⁻¹) = c' 0 := by
    refine join_curve nc.shape nc'.shape hM (p := fun k : J => d.piece k.1) (p' := fun k => d'.piece k.1) hpc hpc'
      (fun k k' hk h => hk (Subtype.ext (hd.2.1 _ _ k.2.1 k'.2.1 (k.2.2.trans k'.2.2.symm) h)))
      (fun k k' hk h => hk (Subtype.ext (hd2.2.1 _ _ k.2.1 k'.2.1 ((hidx k.2.1 k.2.2).1.trans (hidx k'.2.1 k'.2.2).1.symm) h)))
      (fun q hq => ?_) (fun q hq => ?_) (fun k k' => ?_) fun k => ?_
    · obtain ⟨m, h8, h9, h10⟩ := hd.2.2.1 _ _ _ _ hj q hq
      exact ⟨⟨m, h8, h9⟩, h10⟩
    · obtain ⟨m, h8, h9, h10⟩ := hd2.2.2.1 _ _ _ _ hj' q hq
      refine ⟨⟨m, h8, ?_⟩, h10⟩
      have ho : (onWalls f r (d.idx m)).isSome := occ_of hdw h8
      have h11 : K.e ⟨d.idx m, ho⟩ = K.e jw := Subtype.ext ((moveCut_idx K ho).symm.trans h9)
      exact congrArg Subtype.val (K.e.injective h11)
    · rw [(hidx k.2.1 k.2.2).2, (hidx k'.2.1 k'.2.2).2]
      exact (OrderIso.lt_iff_lt (tm _ _)).symm
    · -- the crossing
      have h8 : (mid γ r k.1).isSome := by
        have : (forget (mid γ r) k.1).isSome := by rw [e1]; exact k.2.1
        simpa [forget, RawChain.map] using this
      obtain ⟨⟨l2, g2, b⟩, h9⟩ := Option.isSome_iff_exists.1 h8
      have c1 := e2 k.1 l2 g2 b l g c h9 (by rw [k.2.2]; exact hj)
      have c2 := k2 k.1 l2 g2 b l' g' c' (by rw [← h2]; exact h9) (by rw [(hidx k.2.1 k.2.2).1]; exact hj')
      rw [← c1.2, ← c2.2, (hidx k.2.1 k.2.2).2]
      have hcc : IsCompact (closure half) := isClosed_closure.isCompact
      exact N17_2Chart.map_map hcc isCompact_univ c1.1.2.2 ((closure_piece nc.shape (hpc k)).1) (mapsTo_univ _ _) hM.continuousOn
  refine (DBead.mk_eq_iff γ _ _).2 ⟨a, ha, Prod.ext h6 (funext fun s => ?_)⟩
  rw [Subsingleton.elim s 0]
  exact key.symm

end MoT.S28C5
