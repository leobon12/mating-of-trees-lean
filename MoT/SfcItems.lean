import MoT.Pf.SfcItem11s

/-!
# Items 1.9, 1.10, 1.11, 1.12 of Duplantier, Miller and Sheffield (statements)

`κ' = 16/γ²`. With the qualifications of the common text (`paper/README.md`, table and "Corrections and conventions").
-/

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

/-- **Item 1.11** (Theorem): in the setting of 1.9 the pair `(L, R)` determines the curve and the field up to a rotation about
the origin, when the scale of the embedding is fixed. Here the scale is that of `coneField`, read from the field. -/
theorem item1_11 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (lengthPair γ (h x) (η x))) := by
  sorry

/-- The qualification in 1.11 is needed: after an independent dilation by `1` or `2` the pair is unchanged, and it no longer
determines the curve up to a rotation. -/
theorem item1_11_scale (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : Ω → ℝ) (ha : Measurable a) (hi : IndepFun a (fun x => (h x, ξ x)) P)
    (h1 : P (a ⁻¹' {1}) = 1 / 2) (h2 : P (a ⁻¹' {2}) = 1 / 2) :
    let p := fun x => similar γ (a x) (h x, quantumCurve γ (h x) (ξ x))
    (∀ᵐ x ∂P, lengthPair γ (p x).1 (p x).2 = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) ∧
      ¬∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧
        ∀ᵐ x ∂P, ∃ θ : ℝ, (p x).2 = rotate θ (G (lengthPair γ (p x).1 (p x).2)) :=
  MoT.Pf.SfcItem11s.item1_11_scale γ hγ P h ξ hC a ha hi h1 h2

/-- **Item 1.12** (Remark), without its last sentence on the Euclidean analogue: the observations of
`(L, R)` at the times `j/n` are enough in the limit. For every bounded Borel test `f` of the decorated surface there are
functions of these observations with mean square distance to `f` tending to zero, that is, the mean conditional variance
tends to zero. The meshes need not be nested. -/
theorem item1_12_mesh (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (f : DSphere γ 1 → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => f (onSphere₁ γ (h x) (η x)) - g n fun j => Z x (j / n)) 2 P) atTop (𝓝 0) := by
  sorry

end MoT.Sfc
