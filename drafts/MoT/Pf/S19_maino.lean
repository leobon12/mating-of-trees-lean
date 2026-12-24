/-
The clauses of Lemma 18.1, Proposition 19.1 and Lemma 19.2 which the assembly `MoT.Pf.S19_main` uses and which no typed
piece gives. Typed statements only, no proofs.

`η = quantumCurve γ (h x) (ξ x)` throughout.

(1) `jointWalkLength` (Lemma 18.1): the walk at time `t` has a common length for almost every pair of sample and time.
    From `goodWalks` one has it for almost every sample and then almost every time; the joint form needs that the set is
    null measurable.
(2) `coneBeads` (Proposition 19.1): the premise `ConeBeads` of 19.N19.1.
(3) `halfFields` (Proposition 19.1): the fields of the blocks of a half at time `0`, in their order, are the chain of the
    half of the cut along the two root walks.
(4) `decorationLaw` (Proposition 19.1): filling the beads by independent chords gives a law of chains which depends only
    on the law of the chains of fields.
(5) `halvesMove` (Proposition 19.1): the statement at time `0` gives the statement at time `t`, by Theorem 17.1.
(6) `readingMeasurable` (Lemma 19.2 for one bead): the reading of `n19_5_reading` can be chosen Borel.
-/
import MoT.SfcCone
import MoT.AncLen
import MoT.Pf.S18_N7m
import MoT.Pf.S19_N1

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology

namespace MoT.Pf.S19_main

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

theorem jointWalkLength (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (i : Side) :
    ∀ᵐ p ∂P.prod (volume : Measure ℝ),
      MoT.Pf.S18_N7m.HasWalkLength γ (h p.1) (quantumCurve γ (h p.1) (ξ p.1)) p.2 i := by
  sorry

theorem coneBeads (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    MoT.Pf.S19_N1.ConeBeads γ P fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x)) := by
  sorry

theorem halfFields (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (r : RawChain (Dec hWin 1)), IsHalf γ (h x) η 0 e r →
        plainBeads γ (forget r) = halfChain γ e (rootWalls γ (h x) η) := by
  sorry

theorem decorationLaw (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (W : ℝ) (hW : 0 < W) (ν : Measure (Side → RawChain HField))
    [IsProbabilityMeasure ν]
    (hν : ν.map (fun x => (plainBeads γ (x .left), plainBeads γ (x .right))) = (wedge γ W).prod (wedge γ W)) :
    (ν.prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
        (fun q => (beads γ (attach (q.1 .left, fun n => q.2 (.left, n))),
          beads γ (attach (q.1 .right, fun n => q.2 (.right, n))))) =
      (((rawDecorated γ W (fillLaw γ)).map (beads γ)).prod ((rawDecorated γ W (fillLaw γ)).map (beads γ))) := by
  sorry

theorem halvesMove (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ)
    (h171 : let η := fun x => quantumCurve γ (h x) (ξ x)
      let X := fun x => onSphere₁ γ (h x) (η x)
      let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
      AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y)
    (h0 : ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ)) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  sorry

theorem readingMeasurable (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ F : Side → Side → DBead γ 1 × ℝ → ℝ, (∀ e i, Measurable (F e i)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ r, IsHalf γ (h x) η a e r → ∀ (n : ℕ) (l : ℝ) (p : Dec hWin 1) (V : Region), r n = some (l, p) →
            IsComp (onSphere (win (halfImage η a e))) V → l = (outward η a e).firstIn V →
            IsBlock γ (h x) (outward η a e) V p →
            ∀ i : Side, ∀ᵐ q : ℝ, 0 < q → pt (η.η (a + e.sign * q)) ∈ V →
              increment γ (h x) η i a (a + e.sign * q) =
                F e i (DBead.mk γ p, filledIn γ (h x) η a e V q) -
                  (prefixLen γ (forget r) (e.select i.opp i) n).toReal := by
  sorry

end MoT.Pf.S19_main
