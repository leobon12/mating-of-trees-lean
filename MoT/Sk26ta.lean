import MoT.Sk26b
import MoT.Sk26tDef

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

section Coupled

variable {m : ℝ≥0 → Ω → ℝ≥0} {v₀ : ℝ≥0} {N : Measure (Ω × ℝ≥0)} {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}

/-- **26.Tr11, the curves** (text 385-476). On the coupling the curve of the tagged bead, in its centred chart with root `1`
and in the time of `e_n`, converges to the curve of the selected component uniformly on `[0,ζ]`, in probability. In particular both ends of
the bead, and the centred areas (the occupations of the curves), converge. Proof: along a subsequence of good events the centred areas
converge (24.N16, 24.N10) to a measure without atoms; 24.L3 gives `β_n → mob ∘ α`; the root and the medians pass to the limit, so `mob = 1`. -/
theorem n26_Tr11a (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) :
    let η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x)
    let Z := futZ γ h ξ
    ∀ θ > 0, Tendsto (fun n => Q {w | ∃ q q', IsSelDisk γ h η ℓ w q ∧ IsTagDisk γ h η m Z (R n) (w.2 n) q' ∧
      ∃ u ∈ Icc (0 : ℝ) (selMark ℓ Z w).2, θ ≤ ‖tagCurve m Z (R n) (w.2 n) q' u - q.curve u‖}) atTop (𝓝 0) := by
  sorry

/-- **26.Tr11, the boundary lengths** (text 410-425, 441-466). The boundary length of the tagged bead in units of `R_n`, in the
same chart, converges weakly to the boundary length of the selected component, in probability; and the total length of the latter is the
size `l` of the jump. Proof: in the limit law of 24.6 the length is a function of the centred area. Used by 26.Tr12 and 26.Tr13. -/
theorem n26_Tr11b (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) :
    let η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x)
    let Z := futZ γ h ξ
    (∀ᵐ w ∂Q, ∀ q, IsSelDisk γ h η ℓ w q →
      For.rootLen γ q.1 univ = ENNReal.ofReal (coord .left ((selMark ℓ Z w).1 (selMark ℓ Z w).2))) ∧
    ∀ φ : C(Sph, ℝ), ∀ θ > 0, Tendsto (fun n => Q {w | ∃ q q', IsSelDisk γ h η ℓ w q ∧ IsTagDisk γ h η m Z (R n) (w.2 n) q' ∧
      θ ≤ |∫ y, φ (realPt y) ∂For.rootLen γ q'.1 - ∫ y, φ (realPt y) ∂For.rootLen γ q.1|}) atTop (𝓝 0) := by
  sorry

end Coupled

end MoT.Sk26t
