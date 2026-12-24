import MoT.S25BRAC
import MoT.S25FL11
import MoT.S25FL3
import MoT.S25JB

/-!
# Section 25: Lemma 25.1 from the pieces

`38-flats.tex` 15-35; Proposition 25.2 is in `Sk25JoinB`. The text says the flats with the plane component `U_t`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk25

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

instance (γ : ℝ) : IsProbabilityMeasure (halfLaw γ) := by
  unfold halfLaw; infer_instance

/-- **Lemma 25.1** for the future half at the time `a`; `z` is any dense list of points of the half-plane.
1. The half (19.1) with its fillings replaced by the chords is the wedge with independent `SLE_K(δ_K;δ_K)`, directed inwards.
2. In every bead, in every chart: the chord visits the entire boundary; its components are born at different times; each has one filling interval of
   positive length, both ends at its root in its closed disk, and its block is a rooted filling, of the side round which the chord turns. The
   filling intervals are the interiors of the nondegenerate intervals of constancy.
3. The chord is null, an interval lasts the quantum area of its component.
4. Given the wedge and all chords the insertions are independent rooted fillings; the kernels use only root and side, functions of the chord. This is
   said for the model, which has the law of the half. -/
theorem thm25_1 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ)
    (z : SeedList) (hz : inHalf z) :
    (∃ r : Ω → RawChain (Dec hWin 1), AEMeasurable r P ∧ (∀ᵐ x ∂P, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a .right (r x)) ∧
      HasLawOn P (fun x => beads γ (r x)) (halfLaw γ) ∧
      HasLawOn P (fun x => beads γ (chorded (r x))) ((critWedge γ).map (beads γ))) ∧
    (∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ D, IsComp (openHalf η a) D → ∃ p F o e β, BeadPath γ (h x) η a D p F o e β) ∧
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β →
        let Γ := inChord p
        Γ.start = pt 0 ∧ Γ.finish = pole ∧ (readIn p).projectsTo half pole Γ ∧ frontier half ⊆ Γ.trace ∧ Γ.singleBirths ∧
        planeArea γ (h x) (pt ⁻¹' (F '' Γ.trace)) = 0 ∧
        (∀ V ∈ Γ.faces, Sec25Comp.IsBlock β V ∧
          planeArea γ (h x) (pt ⁻¹' (F '' V)) = ENNReal.ofReal (fillEnd β V - fillStart β V) ∧
          ∃ s φ u, IsSwallowed (bigK γ) Γ (readIn p) V s φ u ∧ GoesAs s Γ V φ ∧ fillRoot β V = φ pole) ∧
        ∀ u ∈ Ioo (o : ℝ) e, (∃ c d, (o : ℝ) ≤ c ∧ c < u ∧ u < d ∧ d ≤ e ∧ leftOver β c = leftOver β d) ↔
          ∃ V ∈ Γ.faces, u ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
    HasLawOn (modelLaw γ) (fun q => beads γ (modelHalf γ q)) (halfLaw γ) ∧
    (∀ᵐ q ∂modelLaw γ, chorded (modelHalf γ q) = attach (q.1, fun n _ => (modelChords γ q n).map exchange)) ∧
    (∀ w ∈ H, Recovers (noise γ) (graphPath (bigK γ) (criticalPair (bigK γ)))
      (fun g => (fusedAt (bigK γ) (criticalPair (bigK γ)) g w).code)) ∧
    Conditional (modelLaw γ) (fun q => (q.1, modelChords γ q)) id (fun c L => KernelBySide γ z c.2 L) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨l1, -, l3⟩ := MoT.S25BRA.n25_Fl2_law γ hγ
  refine ⟨?_, ?_, l1, l3, (MoT.S25BRA.n25_Fl2_kernel (bigK γ) (narrow_bigK hγ) z hz).1, MoT.S25BRA.n25_Fl2_chain γ hγ z hz⟩
  · obtain ⟨r, hr, hh, hl⟩ := MoT.SkB.prop19_1 γ hγ' P h ξ hC a
    obtain ⟨C, hC1, hC2, -, hC3⟩ := MoT.S25BRB.n25_Fl2_read hγ
    have hP := hC.prob
    have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
    have hlaw : P.map (fun x => beads γ (r .right x)) = halfLaw γ := by
      have := congrArg (Measure.map Prod.snd) hl
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hm _).prodMk (hm _))] at this
      rw [show (fun x => beads γ (r .right x)) = Prod.snd ∘ fun x => (beads γ (r .left x), beads γ (r .right x)) from rfl, this,
        ← Measure.snd, Measure.snd_prod]
    have hread : (fun x => C (beads γ (r .right x))) =ᵐ[P] fun x => beads γ (chorded (r .right x)) := by
      filter_upwards [hh, hC3 P h ξ hC a] with x h1 h2 using h2 _ (h1 .right)
    refine ⟨r .right, hr _, hh.mono fun x hx => hx .right, ⟨hm _, hlaw⟩, (hC1.comp_aemeasurable (hm _)).congr hread, ?_⟩
    rw [← Measure.map_congr hread, ← hC2, ← hlaw, AEMeasurable.map_map_of_aemeasurable hC1.aemeasurable (hm _)]
    rfl
  · filter_upwards [MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, MoT.S25FL3.flat_area hγ P h ξ hC a, MoT.S25J.n25_J1 hγ P h ξ hC a, MoT.S25FL11.n25_Fl11_beads hγ P h ξ hC a]
      with x h1 h2 h3 h4
    refine ⟨fun D hD => ?_, fun D p F o e β hb => ?_⟩
    · obtain ⟨p, hp⟩ := h1.1 D hD
      exact ⟨p, h1.2.1 D p hD hp⟩
    · obtain ⟨g1, g2, g3, g4, g5, -, g6⟩ := h1.2.2 D p F o e β hb
      refine ⟨g1, g2, g5, g4, g3, (h2 D p F o e β hb).1, fun V hV => ⟨(g6 V hV).1, ((h2 D p F o e β hb).2 V hV).2.1, ?_⟩,
        h3 D p F o e β hb⟩
      obtain ⟨s, φ, u, k1, k2⟩ := h4 D p F o e β hb V hV
      refine ⟨s, φ, u, k1, k2, ?_⟩
      obtain ⟨-, s', φ', u', k1', k2'⟩ := g6 V hV
      rw [k2', ← k1'.start, ← k1.start]

end MoT.Sk25
