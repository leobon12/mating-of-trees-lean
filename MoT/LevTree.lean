import MoT.S27F10
import MoT.S27F9
import MoT.S27O3P

/-!
# Probabilistic words, part 5: the looptree of a path with upward jumps, its line, its circles, its contour relation;
Lemmas 27.1, 27.2 and the stable part of 27.5 of the text

The deterministic object is attached to every function `x : ℝ≥0 → ℝ`; `x` is thought right continuous with left limits, `x 0 = 0`,
without downward jumps. The random object is this construction applied to the path of a spectrally positive stable process.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ## Lemma 27.1 -/

variable {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- **Lemma 27.1.** For the stable process with upward jumps, `E e^{-λX_t} = e^{tλ^p}`, `1 < p < 2`, almost surely the looptree with its
line is a proper geodesic space with a continuous proper contour from `[0,∞)` onto it, and (vertical), (dloop), (zeroX) hold. -/
theorem lemma_27_1 (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, IsLooptreePath (path X ω) :=
  MoT.S27F9.lemma_27_1 hp hX

/-! ## Lemma 27.2 -/

/-- **Lemma 27.2.** The contour relation is the least closed equivalence relation on `[0,∞]` containing `(r, τ_r(0))` for all jumps
`r`; each such pair is a class of size two; on every jump circle, almost every point has just one contour time. -/
theorem lemma_27_2 (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P,
    IsClosed {q : OnePoint ℝ≥0 × OnePoint ℝ≥0 | contourRel (path X ω) q.1 q.2} ∧
    (∀ R : Setoid (OnePoint ℝ≥0), IsClosed {q : OnePoint ℝ≥0 × OnePoint ℝ≥0 | R q.1 q.2} →
      (∀ r ∈ jumps (path X ω), R r (circleTime (path X ω) r 0)) → contourRel (path X ω) ≤ R) ∧
    (∀ r ∈ jumps (path X ω), r ≠ circleTime (path X ω) r 0 ∧
      {t | contourRel (path X ω) r t} = {(r : OnePoint ℝ≥0), (circleTime (path X ω) r 0 : OnePoint ℝ≥0)}) ∧
    ∀ r ∈ jumps (path X ω), ∀ᵐ h ∂(volume : Measure ℝ).restrict (Icc 0 (jump (path X ω) r)),
      ∀ t, contour (path X ω) t = circlePt (path X ω) r h → t = circleTime (path X ω) r h :=
  MoT.S27F10.lemma_27_2 hp hX

/-- **Lemma 27.2**, prescribed times: the class of a fixed time `t > 0` is a singleton almost surely. -/
theorem lemma_27_2_time (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ ω ∂P, ∀ s, contour (path X ω) s = contour (path X ω) t → s = t :=
  MoT.Sk27.join27_2_time hp hX t ht

/-! ## Lemma 27.5: the stable part -/

/-- **Lemma 27.5**, the symmetry of the stable process which proves it. The jumps carry marks (the perimeters' disks with their roots)
which are independent given the process, with laws `K l`. Line coordinates, perimeters, marks and the matrix `M` have together the
same law as line coordinates, perimeters, marks and `-M`. The number 27.5 itself says that the two placements of the forested line have
the same law as beaded quantum surfaces; it follows, since the distances (dloop) of the points of the circles are functions of
these data which do not change under `M ↦ -M` with the circles reversed. -/
theorem lemma_27_5_stable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r))) :
    IdentDistrib
      (fun ω => ((fun i => (lineCoord (path X ω) (bandJump (path X ω) i), jump (path X ω) (bandJump (path X ω) i),
        D (bandJump (path X ω) i) ω)), fun i j => rootPos (path X ω) i j))
      (fun ω => ((fun i => (lineCoord (path X ω) (bandJump (path X ω) i), jump (path X ω) (bandJump (path X ω) i),
        D (bandJump (path X ω) i) ω)), fun i j => rootNeg (path X ω) i j)) P P :=
  MoT.S27O3.lemma_27_5_stable K hp hX D hD

end MoT.Lev
