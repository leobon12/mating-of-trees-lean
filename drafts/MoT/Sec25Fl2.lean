import MoT.Sec25Comp
import MoT.SfcCone
import MoT.SfcCurve
import MoT.SrfLaws

/-! # 25.Fl2: the chord and its insertions in the beads

Node Fl2 of `docs/reading/sections-25-26.md`; text 25.1 (`38-flats`, lemma `l:criticalchord`). `K = dual (γ ^ 2)`, `narrow K`
(that is `2 < γ² < 4`). In the chart of a bead (`(ℍ; closing = 0, opening = pole)`):

* the IG field `g` of a bead has the law `(criticalPair K).field K`;
* the filling read inwards is `pairedFill K g`; read outwards in `(ℍ; 0, ∞)` it is `outwardFill K g`;
* the chord `Γ` is `graphPath K (criticalPair K) g`; the data of the component with a seed `z i` are `fusedAt K (criticalPair K) g (z i)`.

The theorems, against the node:

* `chain`: given the wedges (field, walls, the two lists of bead fields) the fillings of the beads are those of independent IG
  fields. With the statements on one bead this gives the chords of the beads, independent of the wedge, and, since everything is
  a product over the beads, "given the wedge and all the chords".
* `chain_chords`: the chords of the actual beads. The charts of the beads can be chosen (`r`, with all of `chain`) such that each
  filling is `outwardFill K (G _)` for an IG field with the properties of `bead`; its chord is `graphPath K (criticalPair K) (G _)`.
  It is stated with `∃ r`, not for every `r`: `chain` does not fix the charts, and a property that holds almost surely in one
  chart need not hold after a dilation which depends on the sample.
* `chord_law`: the law of the chord.
* `bead`: (i) collapse, boundary, single births, and (ii), (iii): blocks, roots and charts (`chordInsertions` and `IsBeadComp`).
* `root_side_chart`: root, side and chart are functions of the chord (they are entries of `Fusion.code`).
* `fields_given_chord`, `blocks_given_chord`: (iv). Given the chord, the fields and the blocks in the charts of components
  in different faces are independent; each has a law which depends on the side only, the root being at `pole`.

No new word except `outwardFill` and `Separated`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sec25Fl2

open MoT MoT.Sfc MoT.Sec25Comp

/-- The filling of a bead read outwards, in `(ℍ; 0, ∞)`, from its IG field. -/
def outwardFill (K : ℝ) (g : HField) : Curve := (pairedFill K g).rev.map exchange

/-- The seeds `z (l j)` lie in different faces of the chord `c`. -/
def Separated (c : Curve) (z : SeedList) {n : ℕ} (l : Fin n → ℕ) : Prop :=
  Function.Injective fun j => connectedComponentIn (half \ c.trace) (pt (z (l j)))

theorem chain (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hK : narrow (dual (γ ^ 2))) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (C : Coupled γ P h ξ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (ξ x) 0 e (r e x)) ∧
      P.map (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) =
        ((P.map fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x))).prod
            (Measure.infinitePi fun _ : Side × ℕ =>
              (criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2)))).map
          fun q => (q.1.1, fun e =>
            beads γ (attach (q.1.2 e, fun n _ => outwardFill (dual (γ ^ 2)) (q.2 (e, n))))) := by
  sorry

theorem chain_chords (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hK : narrow (dual (γ ^ 2))) (z : SeedList) (hz : inHalf z) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (C : Coupled γ P h ξ) :
    ∃ (r : Side → Ω → RawChain (Dec hWin 1)) (G : Curve → HField), (∀ e, AEMeasurable (r e) P) ∧ Measurable G ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (ξ x) 0 e (r e x)) ∧
      P.map (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) =
        ((P.map fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x))).prod
            (Measure.infinitePi fun _ : Side × ℕ =>
              (criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2)))).map
          (fun q => (q.1.1, fun e =>
            beads γ (attach (q.1.2 e, fun n _ => outwardFill (dual (γ ^ 2)) (q.2 (e, n)))))) ∧
      ∀ᵐ x ∂P, ∀ e n l p, r e x n = some (l, p) →
        outwardFill (dual (γ ^ 2)) (G (p.2 0)) = p.2 0 ∧
        chordInsertions (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) (G (p.2 0)) z (pairedFill (dual (γ ^ 2)) (G (p.2 0))) ∧
        (∀ i, IsBeadComp (graphPath (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) (G (p.2 0)))
          (pairedFill (dual (γ ^ 2)) (G (p.2 0))) (fusedAt (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) (G (p.2 0)) (z i))) ∧
        ∀ V ∈ (graphPath (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) (G (p.2 0))).faces,
          IsBlock (readOutwards (pairedFill (dual (γ ^ 2)) (G (p.2 0)))) V := by
  sorry

theorem chord_law (K : ℝ) (hK : narrow K) :
    HasLawOn ((criticalPair K).field K) (graphPath K (criticalPair K)) (adjLaw K (crit K) (crit K)) := by
  sorry

theorem bead (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    ∀ᵐ g ∂(criticalPair K).field K,
      chordInsertions K (criticalPair K) g z (pairedFill K g) ∧
      (∀ i, IsBeadComp (graphPath K (criticalPair K) g) (pairedFill K g) (fusedAt K (criticalPair K) g (z i))) ∧
      ∀ V ∈ (graphPath K (criticalPair K) g).faces, IsBlock (readOutwards (pairedFill K g)) V := by
  sorry

theorem root_side_chart (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) (i : ℕ) :
    Recovers ((criticalPair K).field K) (graphPath K (criticalPair K))
      (fun g => (fusedAt K (criticalPair K) g (z i)).code) := by
  sorry

theorem fields_given_chord (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    ∃ σ : Curve → ℕ → Side, (∀ i, Measurable fun c => σ c i) ∧
      (∀ᵐ g ∂(criticalPair K).field K,
        ∀ i, (fusedAt K (criticalPair K) g (z i)).side = σ (graphPath K (criticalPair K) g) i) ∧
      Conditional ((criticalPair K).field K) (graphPath K (criticalPair K))
        (fun g i => (fusedAt K (criticalPair K) g (z i)).unsigned)
        (fun c μ => (∀ i, μ.map (fun x => x i) = (σ c i).rootLaw K) ∧
          ∀ (n : ℕ) (l : Fin n → ℕ), Separated c z l → iIndepFun (fun j x => x (l j)) μ) := by
  sorry

theorem blocks_given_chord (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    ∃ σ : Curve → ℕ → Side, (∀ i, Measurable fun c => σ c i) ∧
      (∀ᵐ g ∂(criticalPair K).field K,
        ∀ i, (fusedAt K (criticalPair K) g (z i)).side = σ (graphPath K (criticalPair K) g) i) ∧
      Conditional ((criticalPair K).field K) (graphPath K (criticalPair K))
        (fun g i => rootFill K (fusedAt K (criticalPair K) g (z i)).side (fusedAt K (criticalPair K) g (z i)).unsigned)
        (fun c μ => (∀ i, μ.map (fun x => x i) = ((σ c i).rootLaw K).map (rootFill K (σ c i))) ∧
          ∀ (n : ℕ) (l : Fin n → ℕ), Separated c z l → iIndepFun (fun j x => x (l j)) μ) := by
  sorry

end MoT.Sec25Fl2
