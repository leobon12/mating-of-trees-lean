/-
17.N17.7, typical times and fixed times: STATEMENT ONLY. The proofs are `sorry`.
Text: docs/reading/sections-17-20.md, node N17.7; paper/proof.tex, "Stationarity" (end of Section 17).

CONTENT. `h` is the field of the cone, `η` the contour in its quantum clock.
 * `dec h c` is the decorated field, `rooted γ h c t` the same seen from `c(t)` with the clock started at `t`
   (the pair whose class is the surface `Y` of `thm17_1`).
 * One time: a property of the path decorated surface (an event of `DSphere γ 1`, so invariant under similarity) holds at
   almost every time exactly if it holds at every fixed time. `t = 0` is included. It is enough that the event is measurable
   for the law of the surface at time 0, so analytic events are covered.
 * Two times: a property `G` of (decorated field, time difference `u`), invariant under similarity and under adding a
   constant to the field with the clock changed (`h + b` has the clock `e^{γb}·`), which holds at time 0 for almost every
   difference, holds for EVERY fixed time `s` and EVERY difference `u ≠ 0`. `u = 0` is excluded: scaling does not move it.
 * Tuples: all ordered pairs of distinct entries, for almost every tuple.
 * The map `(x, t) ↦ rooted` is jointly measurable, which every use of Fubini needs.
Countably many fixed times or pairs follow by a countable intersection.
The invariance under constants is asked almost surely only, at the pair `(h, η)`.

NOT HERE. Pairs of a spatial mark other than 0 and a time (18.N18.7).

INPUTS NOT YET PROVED. 17.N17.6 (`MoT.Sfc.thm17_1`), 17.N17.3 (`MoT.Sfc.quantum_clock`), 17.N17.2
(`MoT.Sfc.curveLaw_dilate`) and 4.L4 (`MoT.cone_shift`). The proof on the branch will be a reduction to them.
-/
import MoT.SfcCone

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.S17

open MoT.Sfc

/-- The field with the contour as its one curve: a representative of `onSphere₁ γ h c`. -/
def dec (h : PlaneField) (c : Contour) : Dec ⊤ 1 := (h, fun _ => loop c)

/-- The decorated field seen from `c(t)`, the clock started at `t`. -/
def rooted (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) : Dec ⊤ 1 := dec (rerootField γ h c t) (reroot c t)

/-- Joint measurability in the sample and the time. -/
theorem n17_7_meas {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    AEMeasurable (fun q : Ω × ℝ => rooted γ (h q.1) (η q.1) q.2) (P.prod volume) := by
  sorry

/-- **17.N17.7, one time.** At almost every time exactly if at every fixed time. -/
theorem n17_7_time {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (F : Set (DSphere γ 1)) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Y := fun (t : ℝ) x => DSphere.mk γ (rooted γ (h x) (η x) t)
    NullMeasurableSet F (P.map fun x => onSphere₁ γ (h x) (η x)) →
      ((∀ᵐ x ∂P, ∀ᵐ t : ℝ, Y t x ∈ F) ↔ ∀ t : ℝ, ∀ᵐ x ∂P, Y t x ∈ F) := by
  sorry

/-- **17.N17.7, two times.** A scale invariant property of the surface at one time and a time difference, which holds at time
0 for almost every difference, holds at every time for every difference other than 0. -/
theorem n17_7_pair {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (G : Set (Dec ⊤ 1 × ℝ)) (hG : MeasurableSet G)
    (hsim : ∀ a : ℂ, a ≠ 0 → ∀ (p : Dec ⊤ 1) (u : ℝ), (p, u) ∈ G ↔ (mulDec γ a p, u) ∈ G) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ b u : ℝ, ∀ᵐ x ∂P, ((dec (h x) (η x), u) ∈ G ↔
        (dec (shift (h x) b) (retime (η x) fun t => Real.exp (-γ * b) * t), Real.exp (γ * b) * u) ∈ G)) →
      (∀ᵐ x ∂P, ∀ᵐ u : ℝ, (dec (h x) (η x), u) ∈ G) →
        ∀ s u : ℝ, u ≠ 0 → ∀ᵐ x ∂P, (rooted γ (h x) (η x) s, u) ∈ G := by
  sorry

/-- **17.N17.7, tuples.** Under the same hypotheses, for almost every tuple of times all pairs of distinct entries have the
property. -/
theorem n17_7_tuple {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (G : Set (Dec ⊤ 1 × ℝ)) (hG : MeasurableSet G)
    (hsim : ∀ a : ℂ, a ≠ 0 → ∀ (p : Dec ⊤ 1) (u : ℝ), (p, u) ∈ G ↔ (mulDec γ a p, u) ∈ G) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ b u : ℝ, ∀ᵐ x ∂P, ((dec (h x) (η x), u) ∈ G ↔
        (dec (shift (h x) b) (retime (η x) fun t => Real.exp (-γ * b) * t), Real.exp (γ * b) * u) ∈ G)) →
      (∀ᵐ x ∂P, ∀ᵐ u : ℝ, (dec (h x) (η x), u) ∈ G) →
        ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ i j, i ≠ j → (rooted γ (h x) (η x) (s i), s j - s i) ∈ G := by
  sorry

end MoT.S17
