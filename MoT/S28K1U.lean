import MoT.S28K1S
import MoT.S28K1Q

/-!
# Piece 28.K1, proof, part 20: the left wall given the right wall

`chords_of_comp`: the component law of 77.1 (`pairComponents'`) says that the second path crosses the pieces of the slit plane of the
first one with independent chords. Then clause 3 of `banks_and_middle`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped Real

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N74_3Fin (prs pairStep)
open IGBlueprint.Lib.N77_1Fin (curveAt curveAt_eq canonical_eq)
open IGBlueprint.Lib.N77_2Fin (proper_deck heldLift' pairComponents' OrderedResampling')

theorem translate_zero (a : Passage) : a.translate 0 = a := by
  unfold Passage.translate; rw [N29_5Fin.deck_zero_comp]

/-- **The component law gives independent chords in the pieces.** -/
theorem chords_of_comp {P : PairParameters} (hk : 0 < P.q) {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents' P A M) : ChordsIn (fun _ => A) (chordal P.q P.word) M := by
  obtain ⟨h1, h2⟩ := N77_2Fin.laws_all hk h
  have h3 : ∀ᵐ B ∂M, orderedLifts (heldLift' A) (relativeLift (heldLift' A) B) (A, B) := h.2.2.2.mono fun B hB => hB.1
  set a := heldLift' A with ha
  obtain ⟨B₀, hB₀⟩ := h3.exists
  have hS := (mid_of hB₀).sec
  have la := hS.str.la
  have hA : pj a = A := hB₀.1.2
  have hw : wal a (a.translate 1) = fun _ => A := by
    funext s; cases s <;> [exact (pj_deck la 1).trans hA; exact hA]
  obtain ⟨ec, ic, cc⟩ := exists_clk hS.str.lc
  obtain ⟨ea, ia, ca⟩ := exists_clk la
  have key : ∀ p, IsPiece planeRegion (fun _ => A) p → ∃ l : Lens, l.incident a (a.translate 1) ∧ p.U = proj '' points l.dom ∧ ∃ r > 0,
      ∀ B, orderedLifts a (relativeLift a B) (A, B) →
        ∀ x, IsCrossing p B x ↔ x = (l.traversal (relativeLift a B).packedLine).map (dilation r) := fun p hp => by
    rw [← hw] at hp
    obtain ⟨l, hi, hU⟩ := piece_lens hS cc ca hp
    obtain ⟨r, hr, hx⟩ := cross_iff hS cc ca hp hi hU
    refine ⟨l, hi, hU, r, hr, fun B hB => ?_⟩
    have hM := mid_of hB
    have hq : l.crosses (relativeLift a B).packedLine := by
      obtain ⟨-, -, -, -, -, -, -, -, -, h5, -⟩ := hB.2.2 0
      rw [zero_add, translate_zero, translate_zero] at h5
      exact h5 l hi
    obtain ⟨S, S', hT⟩ := exists_tms hM.ab.lc hi.1 hq
    obtain ⟨eb, ib, cb⟩ := exists_clk hM.ab.lc
    obtain ⟨q1, q2, q3⟩ := trav_props hM hT hi cb
    rw [show pj (relativeLift a B) = B from hB.2.1.2] at q3
    exact hx B _ q1 q2 q3
  have ep : ∀ {p B x}, (∀ y, IsCrossing p B y ↔ y = x) → crossing p B = x := fun {p B x} h =>
    (h _).1 (Classical.epsilon_spec (p := IsCrossing p B) ⟨x, (h x).2 rfl⟩)
  have md : ∀ {r : ℝ}, 0 < r → Measurable fun c : Curve => c.map (dilation r) := fun hr =>
    N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')
  refine ⟨h3.mono fun B hB p hp => ?_, fun p hp => ?_, fun n p hp hinj => ?_⟩
  · obtain ⟨l, -, -, r, -, hx⟩ := key p hp
    exact ⟨_, (hx B hB _).2 rfl, fun y hy => (hx B hB y).1 hy⟩
  · obtain ⟨l, hi, -, r, hr, hx⟩ := key p hp
    obtain ⟨m1, m2⟩ := h1 l hi
    have e : crossing p =ᵐ[M] fun B => (l.traversal (relativeLift a B).packedLine).map (dilation r) := h3.mono fun B hB => ep (hx B hB)
    refine ⟨((md hr).comp_aemeasurable m1).congr e.symm, ?_⟩
    rw [Measure.map_congr e]
    refine ((AEMeasurable.map_map_of_aemeasurable (md hr).aemeasurable m1).symm).trans ?_
    rw [m2]
    exact N77_2Fin.adj_scale hk _ _ hr
  · choose l hi hU r hr hx using fun j => key (p j) (hp j)
    have h4 := h2 n l hi fun j j' he => hinj (by show (p j).U = (p j').U; rw [hU, hU]; exact congrArg (fun d => proj '' points d) he)
    refine iIndepFun.congr (fun j => (h3.mono fun B hB => (ep (hx j B hB)).symm)) (h4.comp (fun j c => c.map (dilation (r j))) fun j => md (hr j))

variable {K γ W : ℝ} {p : Seed}

/-- The pair of the walls has the conditional laws of 77.1 (the proof of `N74_3Fin.pairStep`). -/
theorem prs_cond (hp : p.sector K) (hr : π * p.σ < p.r) :
    Conditional ((wpField p.r).map (prs p)) Prod.fst Prod.snd (pairComponents' ⟨p.q, p.r, π * p.σ⟩) := by
  obtain ⟨hg, hk, hσ, hl, hq, -⟩ := N74_3Fin.nums hp
  have hr0 : 0 < p.r := N21_2.seed_r_pos hg
  have hπ := Real.pi_pos
  have rr : ∀ (x : WPField p.r) (a b : ℝ), (x.raise a).raise b = x.raise (a+b) := fun x a b => N74_3Fin.raise_raise hr0 x a b
  have e : canonicalPair ⟨p.q, p.r, π*p.σ⟩ p.b = (wpField p.r).map (prs p) := by
    rw [canonical_eq, N74_3Fin.seed_eq hp]
    have e1 : (PairParameters.mk p.q p.r (π*p.σ)).d/p.σ = π := by
      show π*p.σ/p.σ = π
      exact mul_div_cancel_right₀ _ hσ.ne'
    rw [e1]
    have hR := N29_1.measurable_modField_raise hr0 (π/2*p.σ)
    have hG : AEMeasurable (fun x : WPField p.r => ((curveAt p 0 x.rep, curveAt p π x.rep) : DirectedPair)) (wpField p.r) :=
      (N74_0Fin.curve_law hg hk _).1.prodMk (N74_0Fin.curve_law hg hk _).1
    have hw := N29_1.wpField_map_raise hg (π/2*p.σ)
    conv_lhs => rw [← hw]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hw]; exact hG) hR.aemeasurable]
    refine Measure.map_congr ?_
    have b0 := curveAt_eq hg hk 0
    have b1 := curveAt_eq hg hk π
    rw [← hw] at b0 b1
    filter_upwards [ae_of_ae_map hR.aemeasurable b0, ae_of_ae_map hR.aemeasurable b1, curveAt_eq hg hk (π/2), curveAt_eq hg hk (3*π/2)]
      with x a0 a1 a2 a3
    refine Prod.ext ?_ ?_
    · show curveAt p 0 (x.raise _).rep = curveAt p (π/2) x.rep
      rw [a0, a2, rr]; congr 3; ring
    · show curveAt p π (x.raise _).rep = curveAt p (3*π/2) x.rep
      rw [a1, a3, rr]; congr 3; ring
  rw [← e]
  exact (N77_1Fin.pairStep ⟨p.q, p.r, π*p.σ⟩ ⟨hq, by show 0 < π*p.σ; positivity, hr⟩ p.b).2.2.1

/-- **Clause 3.** -/
theorem clause3 (H : Prm γ W p) (hW : midW γ < W) : Conditional (curveLaw γ W) (fun c => coneWall c .right) (fun c => coneWall c .left)
    fun a ν => ChordsIn (fun _ => a) (adjLaw (γ ^ 2) (W - midW γ - 2) (midW γ - 2)) ν := by
  have hp := H.sec
  have := N40_4Fin.prob_wp hp
  have hP : N22_1Fin.StdAe (wpField p.r) := N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)
  have hr : π * p.σ < p.r := by rw [H.s, H.r]; exact mul_lt_mul_of_pos_right hW H.l
  obtain ⟨κ, h1, h2⟩ := prs_cond hp hr
  have hE := eta_law H
  set T : Curve → DirectedPair := fun c => (coneWall c .right, coneWall c .left) with hT
  have hprs : AEMeasurable (prs p) (wpField p.r) := (pairStep exchange74 _ p hp).1
  have e1 : (fun x => T (eta (dual (γ ^ 2)) p x)) =ᵐ[wpField p.r] prs p := (wall_eta H.nar hp).mono fun x hx => by
    show (coneWall _ _, coneWall _ _) = _
    rw [hx]; rfl
  have h3 : HasLawOn (curveLaw γ W) T ((wpField p.r).map (prs p)) := by
    rw [← hE.2]
    exact N77_1Fin.law_of_comp hP hE.1 ⟨hprs.congr e1.symm, Measure.map_congr e1⟩
  rw [← h3.2] at h1 h2
  refine ⟨κ, N73_1Fin.given_pull (P := curveLaw γ W) (f := T) h3.1 h1, ?_⟩
  have h4 : (curveLaw γ W).map (fun c => coneWall c .right) = ((curveLaw γ W).map T).map Prod.fst :=
    (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h3.1).symm
  rw [h4]
  filter_upwards [h2, h1.2.2.2.1] with A a1 a2
  have h5 := chords_of_comp (P := ⟨p.q, p.r, π * p.σ⟩) hp.2.2.1.1 a1
  have e2 : chordal p.q (PairParameters.word ⟨p.q, p.r, π * p.σ⟩) = adjLaw (γ ^ 2) (W - midW γ - 2) (midW γ - 2) := by
    show chordal p.q (Word.adjacent ((p.r - π * p.σ) / lam p.q - 2) (π * p.σ / lam p.q - 2)) = _
    rw [H.q, H.r, H.s, ← sub_mul, mul_div_cancel_right₀ _ H.l.ne', mul_div_cancel_right₀ _ H.l.ne']; rfl
  exact e2 ▸ h5

end MoT.S28K1
