/- Two more words of Section 23: the increments of the Brownian pair over an interval, and the record
of the interval together with these increments. The two instances make the values of a record a
standard Borel space, so that conditional laws of records exist. -/
import MoT.Sec23Words
import Mathlib.Topology.Compactification.OnePoint.Sphere

set_option autoImplicit false
noncomputable section

open Set

namespace MoT.Sec23

instance : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

instance : PolishSpace (OnePoint ℂ) :=
  (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
    (by simp)).isClosedEmbedding.polishSpace

/-- The increments of `z` over `[a, b]`: zero up to `a`, constant from `b` on. -/
def incr (a b : ℝ) (z : C(ℝ, ℝ × ℝ)) : C(ℝ, ℝ × ℝ) :=
  ⟨fun t => z (max a (min t b)) - z a, by fun_prop⟩

/-- The record of the interval `[a, b]`: the record of the curve and the increments of the pair. -/
def xRec {ι : Type*} (q : ι → ℝ) (a b : ℝ) (η : ℝ → ℂ) (z : C(ℝ, ℝ × ℝ)) :
    (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ) :=
  (intervalRec q a b η, incr a b z)

end MoT.Sec23
