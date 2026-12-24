import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# Words for piece 22.G8: the exterior charts and the vertical test (`31-comparison.tex` lines 34 to 82)

All fields are read in the strip `0 < Im z < π` by `z ↦ e^z`. With `h_*` on `ℍ` and a chart `g` of the remaining domain, the field
`G^* H_*` of the text (`G = log g(e^z)`, `H_*` the strip field of `h_*`) is `chg γ farStrip (fun z => g (e^z)) h_*`: indeed
`h_* ∘ g ∘ exp + Q log |(g ∘ exp)'|`, and `g ∘ exp = exp ∘ G`. It depends only on the values of `g` at `e^z`, `z ∈ farStrip`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real ContDiff

namespace MoT.Sec22

/-- The part `Re z > 1` of the strip `0 < Im z < π`. By `z ↦ e^z` it is the part `|z| > e` of `ℍ`. -/
def farStrip : Window :=
  ⟨{z | 1 < z.re ∧ 0 < z.im ∧ z.im < π}, (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))⟩

/-- A smooth probability density with support in `(0,1)`. -/
structure IsBump (ϕ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ϕ
  nonneg : ∀ x, 0 ≤ ϕ x
  supp : tsupport ϕ ⊆ Ioo 0 1
  mass : ∫ x, ϕ x = 1

/-- A smooth cutoff on `(0,π)`: `0` for `y ≤ 1/(n+1)` and `y ≥ π - 1/(n+1)`, and `1` for `2/(n+1) ≤ y ≤ π - 2/(n+1)`. -/
def edgeCut (n : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition ((n + 1) * y - 1) * Real.smoothTransition ((n + 1) * (π - y) - 1)

/-- The test `φ_T(x,y) = ϕ(x - T)/π` with an edge layer of width of order `1/n` removed. -/
def secTest (ϕ : ℝ → ℝ) (T : ℝ) (n : ℕ) : Test farStrip :=
  asTest farStrip fun z => ϕ (z.re - T) * edgeCut n z.im / π

/-- `l` is the pairing `(H, φ_T)` over the whole closed vertical section, `T ≥ 1`: "the limit computed from the open strip". It is determined
by the field `H` on the open strip (`SecPair.unique`). -/
def SecPair (ϕ : ℝ → ℝ) (T : ℝ) (H : Fld farStrip) (l : ℝ) : Prop :=
  Tendsto (fun n => H (secTest ϕ T n)) atTop (𝓝 l)

theorem SecPair.unique {ϕ : ℝ → ℝ} {T : ℝ} {H : Fld farStrip} {l l' : ℝ} (h : SecPair ϕ T H l) (h' : SecPair ϕ T H l') : l = l' :=
  tendsto_nhds_unique h h'

/-- **The exterior charts of scale `a`**: `g = a (φ - U)` with `φ` the hydrodynamic map of a connected half-plane hull `A` at `0` of diameter at
most one, and `|U| ≤ 8`. (The support interval of `φ⁻¹` contains `0` and has span at most `8`, `S22_G1h.hull_exterior`; the driver lies in it.) -/
def ExtChart (a : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ (A : Set ℂ) (φ : ℂ → ℂ) (U : ℝ), InteractingSLE.IsHPHull A ∧ IsConnected (closure A) ∧ (0 : ℂ) ∈ closure A ∧ Metric.diam A ≤ 1 ∧
    InteractingSLE.IsMapOut A φ ∧ |U| ≤ 8 ∧ EqOn g (fun z => a * (φ z - U)) (QuantumZipper.H \ A)

end MoT.Sec22
