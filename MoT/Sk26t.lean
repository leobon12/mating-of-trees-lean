import MoT.Sk26b
import MoT.Sk26tDef

/-!
# Section 26, transfer: statements of 26.Tr12 to 26.Tr16 (proofs open)

Text `39-transfer.tex` 16-49 (Theorem 26.1), 468-574. Setting: `2 < γ² < 4`, the actual sample `Sample`,
`η` the curve in quantum time, `z` the path of the future half at zero; the gaps are those of the ancestor-free set of `z`. Both colours are
stated at once; for the colour `R` use the mirror, `S26J3.n26_J3`. "For every timed disk `q` of the gap" is meant literally: there is one
(`S26DA.n26_D`) and not more (`S26DU.n26_D2`). 26.TrH and 26.Tr11 are in `Sk26ta`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26t

open MoT.Sfc MoT.Lev MoT.Sk26
open MoT.S02C9 (Mk)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **26.Tr12** (text 468-476). Under `ℚ_{m,1}` the pair (size `l` of the selected jump, its rooted disk) has the law
`(p-1) l^{-p} dl` on `l > 1` and, given `l`, the disk of perimeter `l` with one uniform root. The disk is read by the decoder. -/
theorem n26_Tr12 (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (j : Side) {Ψ : Mk → TDisk} (hΨ : Decodes γ P h ξ Ψ)
    {m : ℝ≥0} (hm : 0 < m) {N : Measure (Ω × ℝ≥0)}
    (hN : IsSelected P ℓ (futZ γ h ξ) j 1 m N) :
    let Z : Ω → ℝ≥0 → ℝ × ℝ := path (futZ γ h ξ)
    AEMeasurable (fun q : Ω × ℝ≥0 => gapMark (path ℓ q.1) (Z q.1) q.2) N ∧
    N.map (fun q => (jumpSize (path ℓ q.1) (Z q.1) j q.2, (Ψ (gapMark (path ℓ q.1) (Z q.1) q.2)).disk γ)) =
      (Sk24.sizeLaw (4 / γ ^ 2)).bind fun l => (For.rootedAt γ l).map fun d => (l, d) := by
  sorry

end MoT.Sk26t
