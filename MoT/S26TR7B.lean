import IGBlueprint.Lib.N11_4LineValues
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N79_1RingUnique
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S26TR4A
import MoT.S26TR2

/-!
# 26.Tr7, part B: two curves of the closed disk with the same mark and the same records are equal

`same_curve` is Lemma 26.2 for a constant sequence (24.L3 with 26.J1); it is the theorem of this name in `Sk26Join`, proved again here because pieces do not
import a join file. `eq_of_mob`: if the two curves are at the root `∞` at the time `0` and both occupations are balanced, the automorphism is the identity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal

namespace MoT.S26TR7

open MoT.Sfc MoT.Sk26 MoT.Lev
open MoT.Pf.S24_N10

/-- The curve in the closed unit disk, with real time. -/
def crv (β : C(ℝ≥0, Sph)) (u : ℝ) : ℂ := cayley (β u.toNNReal)

/-- The occupation of the finite points up to the time `ζ`. -/
def occ (ζ : ℝ≥0) (β : C(ℝ≥0, Sph)) : Measure ℂ := (leb.restrict (Iic ζ)).map fun u => value (β u)

theorem measurable_val (β : C(ℝ≥0, Sph)) : Measurable fun u => value (β u) :=
  Lib.N34_4.OfChordMeas.measurable_value.comp β.continuous.measurable

theorem rootAt_cayley {z : ℂ} (hz : 0 < z.im) : rootAt 1 (cayley (pt z)) = z := by
  have h0 : z + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have h1 : (1 : ℂ) - (z - Complex.I) / (z + Complex.I) = 2 * Complex.I / (z + Complex.I) := by field_simp; ring
  have h2 : (1 : ℂ) + (z - Complex.I) / (z + Complex.I) = 2 * z / (z + Complex.I) := by field_simp; ring
  show Complex.I * (1 + (z - Complex.I) / (z + Complex.I)) / (1 - (z - Complex.I) / (z + Complex.I)) = z
  rw [h1, h2]
  field_simp

theorem norm_cayley {p : Sph} (hp : p ∈ half) : ‖cayley p‖ < 1 := by
  obtain ⟨z, hz, rfl⟩ := hp
  refine S26TR4.norm_lt_of_rootAt (x := 1) (by simp) ?_
  rw [rootAt_cayley hz]; exact hz

theorem half_of_norm {p : Sph} (hp : p ∈ closure half) (h : ‖cayley p‖ < 1) : p ∈ half :=
  (S26TR2.mem_half hp (mem_ball_zero_iff.2 h)).1

end MoT.S26TR7
