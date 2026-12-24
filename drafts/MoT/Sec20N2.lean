import MoT.SfcCone



/-!
# 20.N20.2: the landing time of a merger (statement on paper, no proof)

`docs/reading/sections-17-20.md`, node N20.2. The merger of the walks of colour `i` from the visits of two marks is visited
at a time `τ` which is a Borel function of the curve, and `τ` is the limit of nested intervals between visits of marks whose
joining paths pass through the merger.

The statement is made on the curve alone, in its own area time (`curveLaw`): `τ` does not see the field `h` of the lengths,
which is what N20.3 uses. For the quantum clock the same point and the same walks are read at the image of `τ` under the
change of clock. The marks are dense, so that their visit times are dense.

The last two clauses say which visit of the merger point is meant: the walk of `v (a q)` has joined that of `v n` before
the merger of the walks of `n` and `m`, and the walk of `v (b q)` joins that of `v n` at this merger, not before (positions on
the walk of `n`, no points: a walk from an interior time may pass a point twice).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.Sfc

/-- **20.N20.2.** -/
theorem n20_2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) (hz : DenseRange z) (n m : ℕ) (i : Side) :
    ∃ τ : Contour → ℝ, Measurable τ ∧ ∀ᵐ c ∂curveLaw γ,
      let v := fun q : ℕ => c.through (z q)
      let W := fun t : ℝ => walk (γ ^ 2) c t i
      let p := (W (v n)).run ((W (v n)).merger (W (v m))).1
      v n < v m →
        τ c ∈ Icc (v n) (v m) ∧ pt (c.η (τ c)) = p ∧
        ∃ a b : ℕ → ℕ, Monotone (fun q => v (a q)) ∧ Antitone (fun q => v (b q)) ∧
          (∀ q, v (a q) ∈ Icc (v n) (τ c) ∧ v (b q) ∈ Icc (τ c) (v m)) ∧
          Tendsto (fun q => v (a q)) atTop (𝓝 (τ c)) ∧ Tendsto (fun q => v (b q)) atTop (𝓝 (τ c)) ∧
          ∀ q, p ∈ ((W (v (a q))).joinPath (W (v (b q)))).trace ∧
            (v (a q) = v n ∨ ((W (v n)).merger (W (v (a q)))).1 < ((W (v n)).merger (W (v m))).1) ∧
            ((W (v n)).merger (W (v (b q)))).1 = ((W (v n)).merger (W (v m))).1 := by
  sorry

end MoT.Sfc
