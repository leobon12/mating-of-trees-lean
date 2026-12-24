import MoT.Sk22Join

/-! # Continuation of `SfcItems` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- **Item 1.9** (Theorem, "quantum cone / Brownian motion"). The covariance for `κ' ∈ (4, 8]`; invariance of the decorated
surface under a shift by the deterministic time `t`; the two intrinsic halves at time zero are independent wedges of weight
`2 - γ²/2`. Qualifications of the text: the halves are cut open along their banks (`IsHalf`), their closed images in the plane
need not have the topology of the wedge; they carry independent chordal space-filling curves. The first clause: the clock. -/
theorem item1_9 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (kappa' γ ∈ Ioc 4 8 → BrownianLengths γ) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      (∀ᵐ x ∂P, MeasureTime (planeArea γ (h x)) (η x) ∧ (η x).η 0 = 0) ∧
      (∀ t : ℝ, let X := fun x => onSphere₁ γ (h x) (η x)
        let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
        AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y) ∧
      ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
        (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (η x) 0 e (r e x)) ∧
        P.map (fun x => (plainBeads γ (forget (r .left x)), plainBeads γ (forget (r .right x)))) =
          (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) ∧
        P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) :=
  MoT.Sk22.join1_9 γ hγ

/-- **Item 1.10** (Remark): the covariance formula holds for all `κ' > 4`. -/
theorem item1_10 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : BrownianLengths γ :=
  MoT.Sk22.join1_10 γ hγ

end MoT.Sfc
