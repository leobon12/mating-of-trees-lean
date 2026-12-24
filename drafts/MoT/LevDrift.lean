import MoT.LevBasic

/-!
# Probabilistic words, part 4: Brownian motion with drift conditioned to stay positive; Lemma 4.1 of the text (task LEV)

`P^d`: variance rate `v`, drift `d`. `R^{v,d}`, `d ≥ 0`: this motion from zero conditioned to stay positive, realized as in the text as
the norm of a three-dimensional Brownian motion of coordinate variance `v` with a fixed drift vector of length `d`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Law of `b + √v B_t + d t`. -/
def driftLaw (v d b : ℝ) : Measure C(ℝ≥0, ℝ) := wiener.map fun w => toC fun t => b + √v * w t + d * t

/-- Law of `R^{v,d}`: the norm of `(√v B¹_t + d t, √v B²_t, √v B³_t)`. -/
def condPosLaw (v d : ℝ) : Measure C(ℝ≥0, ℝ) :=
  (wiener.prod (wiener.prod wiener)).map fun w =>
    toC fun t => √((√v * w.1 t + d * t) ^ 2 + v * w.2.1 t ^ 2 + v * w.2.2 t ^ 2)

/-- First zero of a path. -/
def hitZero (x : ℝ≥0 → ℝ) : ℝ≥0 := sInf {t | x t = 0}

/-- Last visit to `b`. -/
def lastVisit (x : ℝ≥0 → ℝ) (b : ℝ) : ℝ≥0 := sSup {t | x t = b}

/-- Law of (lifetime, path) for `P^{-d}` from `b` stopped on first hitting zero. -/
def stoppedLaw (v d b : ℝ) : Measure (ℝ≥0 × C(ℝ≥0, ℝ)) :=
  (driftLaw v (-d) b).map fun x : C(ℝ≥0, ℝ) => (hitZero x, toC fun u => x (min u (hitZero x)))

/-- Law of (duration, path) for a Brownian bridge of variance rate `v` from zero to zero with the random duration of density
`d g_t(dt) = d (2πvt)^{-1/2} e^{-d²t/(2v)}`. -/
def bridgeLaw (v d : ℝ) : Measure (ℝ≥0 × C(ℝ≥0, ℝ)) :=
  ((leb.withDensity fun t => ENNReal.ofReal (d / √(2 * π * v * t) * Real.exp (-d ^ 2 * t / (2 * v)))).prod wiener).map fun q =>
    (q.1, toC fun u => √v * (q.2 (min u q.1) - (min u q.1 : ℝ≥0) / q.1 * q.2 q.1))

/-- **Lemma 4.1**, first part: the part of `R^{v,d}` up to its last visit to `b > 0`, read backwards, is `P^{-d}` from `b` stopped on
first hitting zero; the rest, less `b`, is an independent copy of `R^{v,d}`. The last visit exists. -/
theorem lemma_4_1_last {v d b : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hb : 0 < b) :
    (∀ᵐ x ∂condPosLaw v d, {t | x t = b}.Nonempty ∧ BddAbove {t | x t = b}) ∧
      (condPosLaw v d).map (fun x : C(ℝ≥0, ℝ) => ((lastVisit x b, toC fun u => x (lastVisit x b - u)), toC fun u => x (lastVisit x b + u) - b)) =
        (stoppedLaw v d b).prod (condPosLaw v d) := by
  sorry

/-- **Lemma 4.1**, second part: for `d > 0`, `P^d` from zero after its last zero is `R^{v,d}`, independent of the preceding path; this
has a random duration of density `d g_t(dt)` and is given its duration a Brownian bridge from zero to zero. -/
theorem lemma_4_1_zero {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    (∀ᵐ x ∂driftLaw v d 0, BddAbove {t | x t = 0}) ∧
      (driftLaw v d 0).map (fun x : C(ℝ≥0, ℝ) => ((lastVisit x 0, toC fun u => x (min u (lastVisit x 0))), toC fun u => x (lastVisit x 0 + u))) =
        (bridgeLaw v d).prod (condPosLaw v d) := by
  sorry

/-- The density of the last zero has total mass one: a test of the normalization. -/
theorem bridgeLaw_mass {v d : ℝ} (hv : 0 < v) (hd : 0 < d) : IsProbabilityMeasure (bridgeLaw v d) := by
  sorry

end MoT.Lev
