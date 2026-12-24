/- 23.C4, Statement 23.2: the third moments of the diameters of the pieces of a fine partition, measured in
units of the exterior capacity of `η [-T, T]`, have expectations which tend to zero.

`J = [-T, T]`. The `n`th partition has the points `t n 0 = -T ≤ … ≤ t n (N n) = T`; its intervals are
`[t n i, t n (i+1)]` and its mesh tends to zero. `η` is the coupled curve in quantum time, and `A_*` is
`capacity e T η`, the modulus of the leading coefficient of the exterior map of `η [-T, T]`
(`MoT.Sec23Words`); the times `e` have dense range and only choose the rotation
of that map, which `capacity` does not see. The first part says that each sum is measurable, so that the
second is a statement about expectations. -/
import MoT.SfcCone
import MoT.Sec23Words

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc MoT.Sec23
open scoped ENNReal

theorem c4_sum_cubes {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T)
    (e : ℕ → ℝ) (he : DenseRange e) (N : ℕ → ℕ) (t : (n : ℕ) → Fin (N n + 1) → ℝ)
    (hmono : ∀ n, Monotone (t n)) (h0 : ∀ n, t n 0 = -T) (h1 : ∀ n, t n (Fin.last (N n)) = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε) :
    let S : ℕ → Ω → ℝ := fun n x => ∑ i : Fin (N n),
      (Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (t n i.castSucc) (t n i.succ)) /
        capacity e T (quantumCurve γ (h x) (ξ x)).η) ^ 3
    (∀ n, AEMeasurable (S n) P) ∧ Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (S n x) ∂P) atTop (𝓝 0) := sorry
