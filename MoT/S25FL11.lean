import MoT.S25FL11B
import MoT.S25BRB

/-!
# Piece 25.Fl11: the side of a component from the order in which the chord visits two boundary points

Part A: the half-plane, from the nodes 60.4 and 64.1. Part B: all components of the critical chord, in every scale.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S25FL11

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp MoT.Sk25

open scoped Classical in
/-- **25.Fl11**, half-plane: `S25FL11.n25_Fl11`. -/
theorem n25_Fl11 : ∀ (K : ℝ) (hK : narrow K) (u : ℂ) (hu : u ∈ H),
    ∀ᵐ g ∂(criticalPair K).field K, let d := fusedAt K (criticalPair K) g u
      d.side.select (GoesCw d.past d.chart) (GoesCcw d.past d.chart) := fun K hK u hu =>
  ae_goes K (criticalPair K) u hK (MoT.Pf.S25_Fl1.profiles K hK).2.2.2 hu

open scoped Classical in
/-- 25.Fl11 for all beads, from 25.Fl2 (`_chord`, `_transfer`). -/
theorem beads_of (hc : (∀ (K : ℝ) (hK : narrow K),
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c))) (ht : (∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ)
    (Q : HField → Prop) (hQ : ∀ᵐ g ∂noise γ, Q g),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ c : ℝ, 0 < c ∧ ∃ g, Q g ∧ readIn p = (pairedFill (bigK γ) g).map (dilation c))) :
    (∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        ∃ s φ u, IsSwallowed (bigK γ) (inChord p) (readIn p) V s φ u ∧ GoesAs s (inChord p) V φ) := by
  intro γ Ω _ hγ P h ξ hC a
  have hK := narrow_bigK hγ
  have key : ∀ᵐ g ∂noise γ, ∀ c : ℝ, 0 < c → ∀ V ∈ (chordOf ((pairedFill (bigK γ) g).map (dilation c))).faces, ∃ s φ u,
      IsSwallowed (bigK γ) (chordOf ((pairedFill (bigK γ) g).map (dilation c))) ((pairedFill (bigK γ) g).map (dilation c)) V s φ u ∧
        GoesAs s (chordOf ((pairedFill (bigK γ) g).map (dilation c))) V φ := by
    filter_upwards [hc (bigK γ) hK, ae_comp (bigK γ) hK] with g h1 h2 c hc0 V hV
    rw [(h1 c hc0).2] at hV ⊢
    exact h2 ⟨c, hc0.le⟩ hc0 V hV
  filter_upwards [ht hγ P h ξ hC a _ key] with x hx
  intro η D p F o e β hb V hV
  obtain ⟨c, hc0, g, hQ, e1⟩ := hx D p hb.bead.comp hb.bead.isBlock
  unfold inChord at hV ⊢
  rw [e1] at hV ⊢
  exact hQ c hc0 V hV

open scoped Classical in
/-- **25.Fl11 for all components of all beads**: `S25FL11.n25_Fl11_beads`. -/
theorem n25_Fl11_beads : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        ∃ s φ u, IsSwallowed (bigK γ) (inChord p) (readIn p) V s φ u ∧ GoesAs s (inChord p) V φ :=
  beads_of @MoT.S25BRA.n25_Fl2_chord @MoT.S25BRB.n25_Fl2_transfer

end MoT.S25FL11
