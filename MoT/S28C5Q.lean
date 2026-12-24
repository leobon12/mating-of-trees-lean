import MoT.S28C5P
import MoT.S16C6

/-!
# Piece 28.K2, part Q: clause 4, background and middle determine the decorated sphere

Almost every sample lies in a set on which the two chains determine the sphere (`one_wall`, `two_walls`); a Borel map then exists (`recovers_of_inj`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S16C3A
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S28K1 MoT.Sk28
open MoT.S13R1 (IsGood)

variable {γ W : ℝ}

/-- The middle with its curves determines the chain between the walls. -/
theorem undress_mid {q q' : Dec ⊤ 1} (h : RunShape (q.2 0)) (h' : RunShape (q'.2 0)) (he : beads γ (coneMiddle γ q) = beads γ (coneMiddle γ q')) :
    chain γ q.1 (coneWall (q.2 0)) = chain γ q'.1 (coneWall (q'.2 0)) := by
  obtain ⟨g, -, hg⟩ := S13S2.plain_forget (γ := γ)
  have key : ∀ {q : Dec ⊤ 1}, RunShape (q.2 0) → chain γ q.1 (coneWall (q.2 0)) = g (beads γ (coneMiddle γ q)) := fun {q} h => by
    obtain ⟨m, hm⟩ := (S13C0.pieces_chain (γ := γ) (A := coneMid) open_plane Subset.rfl (S13C0.labelled_single q) fun i l k c e => by
      obtain ⟨-, rfl⟩ := S13C0.single_eq e; exact h.walls).1
    rw [middle_eq h hm (x := fun j _ => crossing (m.piece j) (q.2 0)) fun j hj => Classical.epsilon_spec (h.cut.cross _ (entry hm hj).2.1).exists,
      ← hg, Dc.forget_attach]
    exact chain_of (A := coneMid) h.walls hm
  rw [key h, key h', he]

/-- Every chain of beads of a wedge is good. -/
theorem good_wedge (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) : ∀ᵐ C ∂wedge γ W, ∀ r, plainBeads γ r = C → IsGood γ r :=
  good_of_law hγ hW (F := fun C => C) ⟨aemeasurable_id, Measure.map_id⟩

/-- **The two chains determine the sphere** on a set of full measure. -/
theorem determined_ae (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) : ∃ E : Set (Dec ⊤ 1), (∀ᵐ q ∂counterCone γ W, q ∈ E) ∧
    ∀ q ∈ E, ∀ q' ∈ E, (coneRest γ q, beads γ (coneMiddle γ q)) = (coneRest γ q', beads γ (coneMiddle γ q')) → DSphere.mk γ q = DSphere.mk γ q' := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hw : 0 < midW γ := by
    have h1 : γ ^ 2 < 4 := by nlinarith [hγ'.1, hγ'.2]
    unfold midW; linarith
  have hw0 : 0 < W := hw.trans_le hW
  have T := to_curve hγ hW
  obtain ⟨E₀, k1, k2⟩ := S16C6.determines hγ' hw0
  have hb := ae_curve hγ hW (ae_banks hγ hW)
  rcases hW.lt_or_eq with hlt | he
  · obtain ⟨-, Φ, hΦ⟩ := walls_cut hγ hlt (sub_pos.2 hlt) hw (by ring) .right ((banks_and_middle γ W hγ hW).2.2.1 hlt)
    refine ⟨{q | RunShape (q.2 0) ∧ Banks (q.2 0) ∧ (∃ d b e, IsCut γ (attach (d.out, b)) e ∧
        Cfg γ q.1 (coneWall (q.2 0) .right) (coneWall (q.2 0) .left) d (fun m => b m 0) ∧
        Φ (chain γ q.1 (fun t => coneWall (q.2 0) t.opp), chain γ q.1 (coneWall (q.2 0))) = beads γ (attach (d.out, b))) ∧
      ((q.1, fun _ => coneWall (q.2 0) .right) : Dec ⊤ 1) ∈ E₀ ∧
      (∀ D, IsSlitCut γ ((q.1, fun _ => coneWall (q.2 0) .right) : Dec ⊤ 1) D → Sk16.SlitGeometry (coneWall (q.2 0) .right) D) ∧
      (∀ r, plainBeads γ r = coneCut γ ((q.1, fun _ => coneWall (q.2 0) .right) : Dec ⊤ 1) → IsGood γ r) ∧
      ∀ r, plainBeads γ r = chain γ q.1 (coneWall (q.2 0)) → IsGood γ r}, ?_, ?_⟩
    · have S := to_slit hγ hW .right
      filter_upwards [hb, law_ae T hΦ, law_ae S k1, law_ae S (S16C4.incidences hγ' hw0),
        law_ae S (law_ae (Sk16.n16_C1 hγ' hw0) (good_wedge hγ' hw0)),
        law_ae (law_trans T (rest_mid_law hγ hlt)) (Measure.quasiMeasurePreserving_snd.ae (good_wedge hγ' hw))]
        with q a ⟨d, b, e, c1, c2, c3⟩ k g h1 h2
      refine ⟨a.1, a.2.1 hlt, ⟨d, b, e, c1.cut, c2, ?_⟩, k, g, h1, h2⟩
      rw [← c3, show AB .left (coneWall (q.2 0) .right) (coneWall (q.2 0) Side.right.opp) = _ from AB_pair .right .left (q.2 0),
        show AB .right (coneWall (q.2 0) .right) (coneWall (q.2 0) Side.right.opp) = _ from AB_pair .right .right (q.2 0)]
      rfl
    · rintro q ⟨h, hB, ⟨d, b, e, C, X, hd⟩, k, -, g, g'⟩ q' ⟨h', hB', ⟨d', b', e', -, X', hd'⟩, k', G, -, -⟩ hF
      have F1 := congrArg Prod.fst hF
      have F2 := congrArg Prod.snd hF
      have hbb : beads γ (attach (d.out, b)) = beads γ (attach (d'.out, b')) := by
        rw [← hd, ← hd', undress_mid h h' F2, ← rest_chain h hB, ← rest_chain h' hB']
        exact congrArg (fun x => Φ (x, _)) F1
      have s1 := (S13C0.coneCut_chain (γ := γ) ((q.1, fun _ => coneWall (q.2 0) .right) : Dec ⊤ 1) X.two.onceA).2 d X.slit
      have s2 := (S13C0.coneCut_chain (γ := γ) ((q'.1, fun _ => coneWall (q'.2 0) .right) : Dec ⊤ 1) X'.two.onceA).2 d' X'.slit
      have hS := k2 _ k _ k' (by
        rw [s1, s2]
        obtain ⟨u, -, hu⟩ := S13S2.plain_forget (γ := γ)
        have := congrArg u hbb
        rwa [← hu, ← hu, Dc.forget_attach, Dc.forget_attach] at this)
      exact two_walls h h' hB hB' C X X' hbb hS G (g _ s1.symm) g' F2
  · refine ⟨{q | RunShape (q.2 0) ∧ coneWall (q.2 0) .left = coneWall (q.2 0) .right ∧ ((q.1, fun _ => coneWall (q.2 0) .left) : Dec ⊤ 1) ∈ E₀ ∧
      ∀ r, plainBeads γ r = chain γ q.1 (coneWall (q.2 0)) → IsGood γ r}, ?_, ?_⟩
    · filter_upwards [hb, law_ae (to_slit hγ hW .left) k1, law_ae (law_trans T (mid_law hγ he.symm)) (good_wedge hγ' hw)] with q a b c
        using ⟨a.1, (a.2.2 he.symm).1, b, c⟩
    · rintro q ⟨h, w, k, g⟩ q' ⟨h', w', k', -⟩ hF
      have F2 := congrArg Prod.snd hF
      have s : ∀ {q : Dec ⊤ 1}, RunShape (q.2 0) → coneWall (q.2 0) .left = coneWall (q.2 0) .right →
          coneCut γ ((q.1, fun _ => coneWall (q.2 0) .left) : Dec ⊤ 1) = chain γ q.1 (coneWall (q.2 0)) := fun {q} h w => by
        have e1 : coneWall (q.2 0) = slitWalls fun _ => coneWall (q.2 0) .left := by
          funext t; cases t
          · rfl
          · exact w.symm
        have h4 := S13C0.coneCut_chain (γ := γ) ((q.1, fun _ => coneWall (q.2 0) .left) : Dec ⊤ 1) (h.walls.once .left)
        obtain ⟨d, hd⟩ := h4.1
        rw [h4.2 d hd, ← chain_of (γ := γ) (q := ((q.1, fun _ => coneWall (q.2 0) .left) : Dec ⊤ 1)) (A := slitWalls)
          (S13C0.goodWalls_slit (h.walls.once .left)) hd, ← e1]
      exact one_wall h h' w w' (k2 _ k _ k' (by rw [s h w, s h' w']; exact undress_mid h h' F2)) g F2

/-- **Clause 4.** -/
theorem clause_four (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    Recovers (counterCone γ W) (fun q => (coneRest γ q, beads γ (coneMiddle γ q))) (DSphere.mk γ) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hw : 0 < midW γ := by
    have h1 : γ ^ 2 < 4 := by nlinarith [hγ'.1, hγ'.2]
    unfold midW; linarith
  have := prob_curve hγ hW
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have : StandardBorelSpace (Option (ℝ × Dec hWin 1)) := Lib.N79_1Std.option_standard
  have : StandardBorelSpace (Option (ℝ × Dec hWin 0)) := Lib.N79_1Std.option_standard
  have : IsProbabilityMeasure (counterCone γ W) := by
    have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
    have : IsProbabilityMeasure (oneCurve (curveLaw γ W)) := (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
    exact inferInstanceAs (IsProbabilityMeasure ((coneField γ W).prod (oneCurve (curveLaw γ W))))
  obtain ⟨E, h1, h2⟩ := determined_ae hγ hW
  obtain ⟨Ψ₁, g₁, a1, a2⟩ := code_wedge hγ' (sub_nonneg.2 hW)
  obtain ⟨Ψ₂, b1, b2⟩ := code_deco hγ' hw (oneCurve (critical (dual (γ ^ 2))))
  have L := clause_one hγ hW
  refine recovers_of_inj (Ω := Dec ⊤ 1) (S := RawChain (Dec hWin 0) × RawChain (Dec hWin 1)) L.1 (DSphere.measurable_mk γ 1)
    (Ψ := fun x => (Ψ₁ x.1, Ψ₂ x.2)) (g := fun x => (g₁ x.1, beads γ x.2)) ((a1.comp measurable_fst).prodMk (b1.comp measurable_snd)) ?_ h1 h2
  have c2 : ∀ᵐ x ∂(critOut γ).map (beads γ), beads γ (Ψ₂ x) = x := b2
  filter_upwards [law_ae L (Measure.quasiMeasurePreserving_fst.ae a2), law_ae L (Measure.quasiMeasurePreserving_snd.ae c2)] with q x y
  exact Prod.ext x y

end MoT.S28C5
