import MoT.S28C5M
import MoT.S16C3A

/-!
# Piece 28.K2, part O: clause 3, the matching of background and middle

For `W > w` the seam along the left wall is that of the cut along the right wall and conversely (`seam_glue`), and matching does not depend on the
lists. For `W = w` the middle is the slit cone, whose two shores have equal lengths (16.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S16C3A
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S28K1 MoT.Sk28

variable {γ W : ℝ}

/-- The order of the pieces along either wall. -/
theorem wall_order {c : Curve} (h : RunShape c) (hB : Banks c) (s t : Side) {p p' : Piece}
    (hp : IsPiece planeRegion (AB t (coneWall c s) (coneWall c s.opp)) p) (hp' : IsPiece planeRegion (AB t (coneWall c s) (coneWall c s.opp)) p')
    (hl : p.a t < p'.a t) : p.a .left < p'.a .left := by
  have e : AB t (coneWall c s) (coneWall c s.opp) = if t = s then coneWall c else fun u => coneWall c u.opp := AB_pair s t c
  have key : p.a .left < p'.a .left ↔ p.a .right < p'.a .right := by
    rw [e] at hp hp'
    split_ifs at hp hp'
    · exact (h.cut.order p p' hp hp').1
    · exact hB.order p p' hp hp'
  cases t
  · exact hl
  · exact key.2 hl

/-- **The seam along the wall `s.opp`**, for any lists. -/
theorem seam_lists {q : Dec ⊤ 1} (s : Side) (h : RunShape (q.2 0)) (hB : Banks (q.2 0)) {d : CutData} {b : ℕ → Fin 1 → Curve} {e : Side → CutData}
    (C : CutBy γ q.1 (coneWall (q.2 0) s) (coneWall (q.2 0) s.opp) d b e) (X : Cfg γ q.1 (coneWall (q.2 0) s) (coneWall (q.2 0) s.opp) d fun m => b m 0)
    (hs : ∀ t r, plainBeads γ r = chain γ q.1 (AB t (coneWall (q.2 0) s) (coneWall (q.2 0) s.opp)) → ∀ m, (r m).isSome → S16C6.Scales γ (fieldAt r m))
    {A A' : (Fin 1 → Curve) → Side → Curve} (hA : A q.2 = AB .left (coneWall (q.2 0) s) (coneWall (q.2 0) s.opp))
    (hA' : A' q.2 = AB .right (coneWall (q.2 0) s) (coneWall (q.2 0) s.opp)) {f f' : CutData} (hf : f.Of γ planeRegion A (RawChain.single q))
    (hf' : f'.Of γ planeRegion A' (RawChain.single q)) : Matched γ f .right f' .left := by
  obtain ⟨κ, θ, K⟩ := exists_clocks X
  have w1 : S13C0.GoodWalls (A q.2) := hA ▸ X.two.walls _
  have w2 : S13C0.GoodWalls (A' q.2) := hA' ▸ X.two.walls _
  have g1 := glueList_of X C.cut K rfl hA fun p p' hp hp' => wall_order h hB s .left hp hp'
  have g2 := glueList_of X C.cut K rfl hA' fun p p' hp hp' => wall_order h hB s .right hp hp'
  exact matched_lists w1 w2 g1 hf g2 hf' (hs .left _ (by rw [← hA]; exact (chain_of w1 g1).symm)) (hs .right _ (by rw [← hA']; exact (chain_of w2 g2).symm))
    (seam_glue X C.cut K C.mat.seam)

/-- Clause 3 for `W > w`. -/
theorem seams (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ < W) : ∀ᵐ q ∂counterCone γ W, ∀ d e : CutData,
    d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → e.Of γ planeRegion coneMid (RawChain.single q) →
      ∀ s : Side, Matched γ d s e s.opp := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hw0 : 0 < midW γ := by
    have h1 : γ ^ 2 < 4 := by nlinarith [hγ'.1, hγ'.2]
    unfold midW; linarith
  have h1 := walls_cut hγ hW (sub_pos.2 hW) hw0 (by ring) .right ((banks_and_middle γ W hγ hW.le).2.2.1 hW)
  have h2 := walls_cut hγ hW hw0 (sub_pos.2 hW) (by ring) .left (swapped hγ hW)
  have T := to_curve hγ hW.le
  obtain ⟨_, k1⟩ := h1.2
  obtain ⟨_, k2⟩ := h2.2
  have s0 := scales_wedge hγ' hw0
  have s1 := scales_wedge hγ' (sub_pos.2 hW)
  filter_upwards [ae_curve hγ hW.le (ae_banks hγ hW.le), law_ae T k1, law_ae T k2,
    law_ae (law_trans T h1.1) (Measure.quasiMeasurePreserving_fst.ae s1), law_ae (law_trans T h1.1) (Measure.quasiMeasurePreserving_snd.ae s0),
    law_ae (law_trans T h2.1) (Measure.quasiMeasurePreserving_fst.ae s0), law_ae (law_trans T h2.1) (Measure.quasiMeasurePreserving_snd.ae s1)]
    with q ⟨h, hB, _⟩ ⟨d₁, b₁, e₁, C₁, X₁, _⟩ ⟨d₂, b₂, e₂, C₂, X₂, _⟩ a1 a2 a3 a4 d e hd he s
  have hB := hB hW
  have hd := (rest_lists h hB d).1 hd
  have R : coneRestWalls q.2 = fun u => coneWall (q.2 0) u.opp := rfl
  have M : coneMid q.2 = coneWall (q.2 0) := rfl
  cases s
  · refine matched_flip (seam_lists .left h hB C₂ X₂ (fun t => ?_) (A := coneMid) (A' := coneRestWalls) ?_ ?_ he hd)
    · cases t; exacts [a3, a4]
    · rw [M]; exact (AB_pair .left .left (q.2 0)).symm
    · rw [R]; exact (AB_pair .left .right (q.2 0)).symm
  · refine seam_lists .right h hB C₁ X₁ (fun t => ?_) (A := coneRestWalls) (A' := coneMid) ?_ ?_ hd he
    · cases t; exacts [a1, a2]
    · rw [R]; exact (AB_pair .right .left (q.2 0)).symm
    · rw [M]; exact (AB_pair .right .right (q.2 0)).symm

/-- Each wall with the field is a slit cone. -/
theorem to_slit (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) (s : Side) :
    HasLawOn (counterCone γ W) (fun q => ((q.1, fun _ => coneWall (q.2 0) s) : Dec ⊤ 1)) (coneSlit γ W) := by
  have := prob_curve hγ hW
  have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have hb := (banks_and_middle γ W hγ hW).2.1 s
  have h1 : HasLawOn (curveLaw γ W) (fun c (_ : Fin 1) => coneWall c s) (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) :=
    ⟨m1.comp_aemeasurable hb.1, by
      unfold oneCurve; rw [← hb.2]; exact (AEMeasurable.map_map_of_aemeasurable m1.aemeasurable hb.1).symm⟩
  have h2 : HasLawOn ((coneField γ W).prod (curveLaw γ W)) (fun y => ((y.1, fun _ => coneWall y.2 s) : Dec ⊤ 1)) (coneSlit γ W) := prod_law _ h1
  exact law_trans (to_curve hγ hW) h2

/-- The two shores of a slit are matched. -/
theorem shores_matched {q : Dec ⊤ 1} {d : CutData} (hd : IsSlitCut γ q d) (hL : Sk16.SlitLengths γ d) (hS : shoreLen γ d .left = shoreLen γ d .right) :
    Matched γ d .left d .right := by
  have ht : ∀ {m s x}, (d.out m).isSome → 0 < x → (d.piece m).u s x ∈ Ioo (0 : ℝ) 1 := fun {m s x} hm hx => by
    obtain ⟨-, h1, h2, h3⟩ := Sk16.piece_run hd hm s hx
    exact ⟨h2.trans_lt h1.1, h1.2.trans_le h3⟩
  have fin : ∀ {s m x}, (d.out m).isSome → 0 < x → bankPos γ d.out s m x < ⊤ := fun {s m x} hm hx => by
    rw [← hL.read s m x hm hx]; exact (hL.clock s).finite _ (ht hm hx)
  refine ⟨fun m x hm hx => fin hm hx, fun m x hm hx => fin hm hx, fun m m' x y hm hm' hx hy => ?_⟩
  rw [(entry hd hm).1, (entry hd hm').1, ← hL.read _ m x hm hx, ← hL.read _ m' y hm' hy, hS]
  refine ⟨fun h => by rw [h.2], fun h => ⟨rfl, (hL.clock .right).mono.injOn (ht hm hx) (ht hm' hy) (congrArg ENNReal.toReal h)⟩⟩

/-- **Clause 3.** -/
theorem clause_three (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) : ∀ᵐ q ∂counterCone γ W, ∀ d e : CutData,
    d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → e.Of γ planeRegion coneMid (RawChain.single q) →
      (midW γ < W → ∀ s : Side, Matched γ d s e s.opp) ∧ (W = midW γ → Matched γ e .left e .right) := by
  rcases hW.lt_or_eq with hlt | he
  · filter_upwards [seams hγ hlt] with q hq d e hd he using ⟨fun _ => hq d e hd he, fun h => absurd h hlt.ne'⟩
  · have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
    have hw0 : 0 < W := by
      have h1 : γ ^ 2 < 4 := by nlinarith [hγ'.1, hγ'.2]
      rw [← he]; unfold midW; linarith
    have T := to_slit hγ hW .left
    filter_upwards [ae_curve hγ hW (ae_banks hγ hW), law_ae T (shores hγ' hw0), law_ae T (S16C3B.clock hγ' hw0)] with q ⟨_, _, h⟩ a b d e hd h'
    refine ⟨fun h => absurd he h.ne, fun h1 => ?_⟩
    have h2 := (h h1).1
    have hs : IsSlitCut γ ((q.1, fun _ => coneWall (q.2 0) .left) : Dec ⊤ 1) e :=
      of_walls (n := 1) (n' := 1) (h := q.1) (v := q.2) (v' := fun _ => coneWall (q.2 0) .left) (A := coneMid) (A' := slitWalls) (by
        funext t; cases t
        · rfl
        · exact h2.symm) h'
    exact shores_matched hs (b e hs) (a e hs).1

end MoT.S28C5
