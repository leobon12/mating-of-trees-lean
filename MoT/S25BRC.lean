import MoT.S25BRCA
import MoT.S25BRCB
import MoT.S19BRA
import MoT.S25BRB

/-!
# Bridge: 25.Fl2, `S25BRC.n25_Fl2_beads`

Text `38-flats` 19-23, 57-80.

Their form has no quantum time and speaks of one chart only. The time and the chart of the actual bead are
from 19.N19.3 (part B), the passage to the actual half is `S25BRB.n25_Fl2_transfer`.

`beads_of` has them as hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25BRC

open MoT.Sfc MoT.Sk25 MoT.Sec25Comp

/-- 25.Fl2 for the beads, from the four statements which are used. -/
theorem beads_of (hc : (∀ (K : ℝ) (hK : narrow K),
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c))) (ht : (∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ)
    (Q : HField → Prop) (hQ : ∀ᵐ g ∂noise γ, Q g),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ c : ℝ, 0 < c ∧ ∃ g, Q g ∧ readIn p = (pairedFill (bigK γ) g).map (dilation c))) (hlift : (∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∃ r, IsHalf γ (h x) η a e r) ∧
        ∀ V p, IsComp (MoT.SkB.openHalf η a e) V → MoT.Sfc.IsBlock γ (h x) (outward η a e) V p → ∃ F b, MoT.SkB.BeadLift γ (h x) η a e V p F b))
    (hread : (∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side),
    ∀ᵐ x ∂P, ∀ r V F b, MoT.SkB.HalfLift γ (h x) (quantumCurve γ (h x) (ξ x)) a e r V F b →
      MoT.SkB.HalfRead γ (h x) (quantumCurve γ (h x) (ξ x)) a e r V b)) : (∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ D, IsComp (openHalf η a) D → ∃ p, Sfc.IsBlock γ (h x) (outward η a .right) D p) ∧
      (∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ F o e β, BeadPath γ (h x) η a D p F o e β) ∧
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β →
        let A := readIn p
        let Γ := inChord p
        Γ.start = pt 0 ∧ Γ.finish = pole ∧ Γ.singleBirths ∧ frontier half ⊆ Γ.trace ∧ A.projectsTo half pole Γ ∧
        (∃ T, A.collapse half pole Γ T ∧ ∀ V ∈ Γ.faces, ∃ t, Γ.born V t ∧
          ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (A.firstIn V) (A.lastIn V)) ∧
        ∀ V ∈ Γ.faces, Sec25Comp.IsBlock β V ∧
          ∃ s φ u, IsSwallowed (bigK γ) Γ A V s φ u ∧ fillRoot β V = φ pole) := by
  intro γ Ω _ hγ P h ξ hC a
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨h0, hγ.2⟩
  have hk : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  filter_upwards [ht hγ P h ξ hC a _ (ae_good hc (bigK γ) (narrow_bigK hγ)), hlift γ hγ' P h ξ hC a .right, hread γ hγ' P h ξ hC a .right]
    with x h1 h2 h3
  intro η
  have R : Reads γ (h x) η a := ⟨h2, h3⟩
  refine ⟨fun D hD => ?_, fun D p hD hB => exists_path hk R hD hB, fun D p F o e β hb => ?_⟩
  · obtain ⟨r, V, hr, hall⟩ := h2.1
    obtain ⟨n, ⟨hn, rfl⟩, -⟩ := hall D hD
    obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
    exact ⟨p, (hr n l p hp).2.2⟩
  · obtain ⟨c, hc0, g, hQ, e1⟩ := h1 D p hb.bead.comp hb.bead.isBlock
    have hgood : Good (bigK γ) (readIn p) := by rw [e1]; exact hQ ⟨c, hc0.le⟩ hc0
    obtain ⟨-, g1, g2, g3, g4, g5, g6, g7⟩ := hgood
    refine ⟨g1, g2, g3, g4, g5, g6, fun V hV => ?_⟩
    obtain ⟨s, φ, u, hs⟩ := g7 V hV
    obtain ⟨k1, k2⟩ := block_of R hb (Lib.N49_3Fin.face_open hV) (fun z hz => (Lib.N49_3Fin.face_sub hV hz).1) hs.block
      (hs.start.trans hs.finish.symm)
    exact ⟨k1, s, φ, u, hs, k2.trans hs.finish⟩

/-- **25.Fl2, the beads**. -/
theorem n25_Fl2_beads : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ D, IsComp (openHalf η a) D → ∃ p, Sfc.IsBlock γ (h x) (outward η a .right) D p) ∧
      (∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ F o e β, BeadPath γ (h x) η a D p F o e β) ∧
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β →
        let A := readIn p
        let Γ := inChord p
        Γ.start = pt 0 ∧ Γ.finish = pole ∧ Γ.singleBirths ∧ frontier half ⊆ Γ.trace ∧ A.projectsTo half pole Γ ∧
        (∃ T, A.collapse half pole Γ T ∧ ∀ V ∈ Γ.faces, ∃ t, Γ.born V t ∧
          ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (A.firstIn V) (A.lastIn V)) ∧
        ∀ V ∈ Γ.faces, Sec25Comp.IsBlock β V ∧
          ∃ s φ u, IsSwallowed (bigK γ) Γ A V s φ u ∧ fillRoot β V = φ pole :=
  beads_of @MoT.S25BRA.n25_Fl2_chord @MoT.S25BRB.n25_Fl2_transfer @MoT.S19BRA.n19_3_lift @MoT.S19BRA.n19_3_read

end MoT.S25BRC
