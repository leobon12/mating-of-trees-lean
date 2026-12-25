import MoT.Num.N23_Root

/-! # Remark 1.12, last sentence: the analogue for Euclidean area

Observe the pair of Minkowski lengths of the filling in Lebesgue area time only at the multiples of `1/n`. As `n → ∞` the
conditional law of the curve modulo rotation given these observations becomes deterministic. The pair is that of
Proposition 23.6, which also gives its existence. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open IGBlueprint

namespace MoT.N23

/-- **The analogue of the mesh sentences of Remark 1.12.** It follows from `item_1_12_last`, which is the last sentence of
the remark (`area_of_last` in `N23_6Remark.lean`). For every pair `H` of Minkowski lengths and every bounded Borel function `f` of the
curve which does not change under rotations, there are Borel functions `g n` of the observations `(H(j/n))_{j ∈ ℤ}` whose mean
square distance to `f` tends to `0`: the mean conditional variance of `f` tends to `0`. -/
theorem n1_12_area (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (H : Contour → ℝ → ℝ × ℝ) (hH : IsContentPair γ H)
    (f : Contour → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ c, |f c| ≤ M) (hr : ∀ (θ : ℝ) (c : Contour), f (Sfc.rotate θ c) = f c) :
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun c => f c - g n fun j => H c (j / n)) 2 (Sfc.curveLaw γ)) atTop (𝓝 0) :=
  n1_12_area_root γ hγ H hH f hf hb hr

end MoT.N23
