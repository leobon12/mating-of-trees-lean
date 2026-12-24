import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import MoT.Sk26Exp

/-!
# Section 26, transfer: statements of 26.TrH and 26.Tr11 (proofs open)

Text `39-transfer.tex` 349-476. The coupling is
`Sk26.IsCoupling` (26.Tr9), for the colour `L`.

**Shorter than the text:** both disks are in centred charts with the root at `1`, so the automorphism of 24.L3 is the identity
(`Pf.S24_N10.chart_rigid`), and the curves themselves converge in probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26t

open MoT.Sfc MoT.Lev MoT.Sk26

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **All hypotheses of 24.L3** (`Pf.S24_L3.uniform_convergence`) but the convergence (M) of the areas, for the colour `L` and the root `1`: the
mark `e` of the selected gap, with size `l` and lifetime `ζ`, and the curve `α` of its component; the paths `e_n` and the curves `β_n`.
`below` is (E), `finite` is (N), `links` is (F), `ends` is (R); (M') is in `DiskCurve`. That the list is complete is `Ready.uniform` in the join. -/
structure Ready (M : ℕ) (ζ l : ℝ) (e : ℝ → ℝ × ℝ) (α : ℝ → ℂ) (σ τ un : ℕ → ℝ) (en : ℕ → ℝ → ℝ × ℝ) (β : ℕ → ℝ → ℂ) : Prop where
  pos : 0 < l
  path : ContinuousOn e (Icc 0 ζ)
  zero : e 0 = 0
  jump : e ζ = (l, 0)
  inside : ∀ c, ∀ s ∈ Ioo 0 ζ, 0 < coord c (e s)
  below : ∀ s ∈ Ioo 0 ζ, (∀ u ∈ Icc s ζ, coord .left (e s) ≤ coord .left (e u)) → coord .left (e s) < l
  curve : DiskCurve ζ 0 ζ α
  root : α 0 = 1 ∧ α ζ = 1
  null : volume {t ∈ Icc 0 ζ | ‖α t‖ = 1} = 0
  finite : ∀ x : ℂ, ‖x‖ = 1 → x ≠ 1 → {t ∈ Icc 0 ζ | α t = x}.Finite
  curves : ∀ n, DiskCurve ζ (σ n) (τ n) (β n)
  start : Tendsto σ atTop (𝓝 0)
  stop : Tendsto τ atTop (𝓝 ζ)
  window : Tendsto un atTop (𝓝 0)
  paths : ∀ n, ContinuousOn (en n) (Icc 0 ζ)
  same : ∀ n, EqOn (en n) e (Icc (un n) (ζ - un n))
  term : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (ζ - un n) ζ, dist (en n t) (e ζ) < ε
  links : ∀ n, FibreBound M (en n) (σ n) (τ n) (β n)
  ends : ∀ c d, 0 < c → c < d → d < ζ → ∀ᶠ n in atTop, EndsMatch ζ c d α (β n)

end MoT.Sk26t
