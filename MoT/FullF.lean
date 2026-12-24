import MoT.Sk25Join
import MoT.S06P8R

/-!
# Theorem 25.1: the insertions are tied to the filling, and every chart of a bead has its path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp MoT.Sk25

variable {γ : ℝ}

/-- **The link between chord and filling.** In every bead of the model the components of the chord are those of the points of the list `z`, and the block of
the filling in the component of `z i` is the rooted filling of its field, in the chart of the component. -/
theorem components_filled (hγ : γ ∈ Ioo (√2) 2) (z : SeedList) (hz : inHalf z) :
    ∀ᵐ q ∂modelLaw γ, ∀ n, (modelChords γ q n).faces = range (fun i => (modelComp γ q n (z i)).cell) ∧
      ∀ i, IsBeadComp (modelChords γ q n) (pairedFill (bigK γ) (q.2 n)) (modelComp γ q n (z i)) := by
  have h := ae_isBeadComp (bigK γ) (narrow_bigK hγ) z hz
  refine ae_all_iff.2 fun n => ?_
  have h1 : ∀ᵐ f ∂(Measure.infinitePi fun _ : ℕ => noise γ),
      (graphPath (bigK γ) (criticalPair (bigK γ)) (f n)).faces = range (fun i => (fusedAt (bigK γ) (criticalPair (bigK γ)) (f n) (z i)).cell) ∧
      ∀ i, IsBeadComp (graphPath (bigK γ) (criticalPair (bigK γ)) (f n)) (pairedFill (bigK γ) (f n))
        (fusedAt (bigK γ) (criticalPair (bigK γ)) (f n) (z i)) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => noise γ) n).quasiMeasurePreserving.ae h
  exact Measure.quasiMeasurePreserving_snd.ae h1

/-- **The insertions, given the wedge and the chords.** For the fillings of all beads at once: the blocks of the filling in the components of the chords
are rooted fillings, of the side `s n i` and of the field `unsigned`, in the chart of the component; these fields are independent, with the laws
`rootLaw` of their sides. -/
theorem insertions (hγ : γ ∈ Ioo (√2) 2) (z : SeedList) (hz : inHalf z) :
    Conditional (modelLaw γ) (fun q => (q.1, modelChords γ q)) id fun c L => KernelBySide γ z c.2 L ∧
      ∀ᵐ q ∂L, ∀ n, modelChords γ q n = c.2 n ∧ (c.2 n).faces = range (fun i => (c.2 n).offCell (z i)) ∧ ∀ i,
        (pairedFill (bigK γ) (q.2 n)).inBlock ((c.2 n).offCell (z i)) =
          (rootFill (bigK γ) (modelComp γ q n (z i)).side (modelComp γ q n (z i)).unsigned).map (modelComp γ q n (z i)).chart ∧
        Extended (modelComp γ q n (z i)).chart half ((c.2 n).offCell (z i)) := by
  have : Nonempty (RawChain HField × (ℕ → HField)) := ⟨(fun _ => none, fun _ => 0)⟩
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have : StandardBorelSpace (RawChain HField) := S06P8.std_chain
  obtain ⟨K, hK, hR⟩ := MoT.S25BRA.n25_Fl2_chain γ hγ z hz
  refine ⟨K, hK, ?_⟩
  filter_upwards [hR, S27UC.given_fib hK, S27UC.given_ae hK (components_filled hγ z hz)] with c h1 h2 h3
  refine ⟨h1, ?_⟩
  obtain ⟨s, h4, -⟩ := h1
  filter_upwards [h2, h3, h4] with q e1 e2 e3 n
  have e : modelChords γ q n = c.2 n := congrFun (congrArg Prod.snd e1) n
  have hc : ∀ i, (modelComp γ q n (z i)).cell = (c.2 n).offCell (z i) := fun i => (e3 n i).2.1
  refine ⟨e, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [← e, (e2 n).1]; exact congrArg range (funext fun i => by rw [hc i, e])
  · rw [← hc i]; exact ((e2 n).2 i).filled
  · rw [← hc i]; exact ((e2 n).2 i).chart

/-- **Theorem 25.1, all claims**, for the future half at the time `a`; `z` is any dense list of points of the half-plane.
1. The half with its fillings replaced by the chords is the wedge with independent `SLE_K(δ_K; δ_K)`, directed inwards.
2. Every bead has charts, and in every chart: the chord visits the entire boundary; its components are born at different times; each has one filling
   interval of positive length, both ends at its root in its closed disk, and its block is a rooted filling. The filling intervals are the interiors of
   the nondegenerate intervals of constancy. The chord is null, an interval lasts the quantum area of its component.
3. The model has the law of the half, and its chords are those of 1.
4. Given the wedge and all chords, the filling in the components is made of independent rooted fillings, whose laws use only root and side. -/
theorem thm25_1 (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ)
    (z : SeedList) (hz : inHalf z) :
    (∃ r : Ω → RawChain (Dec hWin 1), AEMeasurable r P ∧ (∀ᵐ x ∂P, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a .right (r x)) ∧
      HasLawOn P (fun x => beads γ (r x)) (halfLaw γ) ∧
      HasLawOn P (fun x => beads γ (chorded (r x))) ((critWedge γ).map (beads γ))) ∧
    (∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ D, IsComp (openHalf η a) D → (∃ p, Sfc.IsBlock γ (h x) (outward η a .right) D p) ∧
        ∀ p, Sfc.IsBlock γ (h x) (outward η a .right) D p → ∃ F o e β, BeadPath γ (h x) η a D p F o e β) ∧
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
    Conditional (modelLaw γ) (fun q => (q.1, modelChords γ q)) id fun c L => KernelBySide γ z c.2 L ∧
      ∀ᵐ q ∂L, ∀ n, modelChords γ q n = c.2 n ∧ (c.2 n).faces = range (fun i => (c.2 n).offCell (z i)) ∧ ∀ i,
        (pairedFill (bigK γ) (q.2 n)).inBlock ((c.2 n).offCell (z i)) =
          (rootFill (bigK γ) (modelComp γ q n (z i)).side (modelComp γ q n (z i)).unsigned).map (modelComp γ q n (z i)).chart ∧
        Extended (modelComp γ q n (z i)).chart half ((c.2 n).offCell (z i)) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := Sk25.thm25_1 hγ P h ξ hC a z hz
  refine ⟨h1, ?_, h3, h4, h5, insertions hγ z hz⟩
  filter_upwards [h2, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a] with x k1 k2
  exact ⟨fun D hD => ⟨k2.1 D hD, fun p hp => k2.2.1 D p hD hp⟩, k1.2⟩

end MoT.Full
