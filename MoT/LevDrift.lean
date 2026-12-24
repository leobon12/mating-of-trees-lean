import MoT.S04L2
import MoT.S04L3

/-!
# Probabilistic words, part 4: Brownian motion with drift conditioned to stay positive; Lemma 4.1 of the text

`P^d`: variance rate `v`, drift `d`. `R^{v,d}`, `d ≥ 0`: this motion from zero conditioned to stay positive, realized as in the text as
the norm of a three-dimensional Brownian motion of coordinate variance `v` with a fixed drift vector of length `d`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **Lemma 4.1**, first part: the part of `R^{v,d}` up to its last visit to `b > 0`, read backwards, is `P^{-d}` from `b` stopped on
first hitting zero; the rest, less `b`, is an independent copy of `R^{v,d}`. The last visit exists. -/
theorem lemma_4_1_last {v d b : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hb : 0 < b) :
    (∀ᵐ x ∂condPosLaw v d, {t | x t = b}.Nonempty ∧ BddAbove {t | x t = b}) ∧
      (condPosLaw v d).map (fun x : C(ℝ≥0, ℝ) => ((lastVisit x b, toC fun u => x (lastVisit x b - u)), toC fun u => x (lastVisit x b + u) - b)) =
        (stoppedLaw v d b).prod (condPosLaw v d) :=
  MoT.S04L2.last_passage hv hd hb

/-- **Lemma 4.1**, second part: for `d > 0`, `P^d` from zero after its last zero is `R^{v,d}`, independent of the preceding path; this
has a random duration of density `d g_t(dt)` and is given its duration a Brownian bridge from zero to zero. -/
theorem lemma_4_1_zero {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    (∀ᵐ x ∂driftLaw v d 0, BddAbove {t | x t = 0}) ∧
      (driftLaw v d 0).map (fun x : C(ℝ≥0, ℝ) => ((lastVisit x 0, toC fun u => x (min u (lastVisit x 0))), toC fun u => x (lastVisit x 0 + u))) =
        (bridgeLaw v d).prod (condPosLaw v d) :=
  MoT.S04L3.lemma_4_1_zero hv hd

end MoT.Lev
