import MoT.SfcInverse

/-!
# Items 1.9, 1.10, 1.11, 1.12 of Duplantier, Miller and Sheffield

`κ' = 16/γ²`. With the qualifications of the common text (`paper/README.md`, table and "Corrections and conventions").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- The parameter `κ' = 16/γ²` of the space-filling curve. -/
def kappa' (γ : ℝ) : ℝ := 16 / γ ^ 2

/-- (1.9) of the paper: up to a deterministic linear change of time (`t ↦ v t`, `v` depending on `γ` only), the pair of
boundary lengths is a two-sided Brownian motion, zero at zero, with `var L_t = var R_t = |t|` and
`cov(L_t, R_t) = -cos(4π/κ') |t|`. The pair is the continuous version of the net lengths of the two frontiers, for each fixed
time almost surely equal to them. -/
def BrownianLengths (γ : ℝ) : Prop :=
  ∃ v > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    BrownianPair 1 (-Real.cos (4 * π / kappa' γ)) (fun t x => Z x (v * t)) P ∧
      (∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x)) ∧
      ∀ t, ∀ᵐ x ∂P, ∀ i, coord i (Z x t) = increment γ (h x) (η x) i 0 t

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
        P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  sorry

/-- **Item 1.10** (Remark): the covariance formula holds for all `κ' > 4`. -/
theorem item1_10 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : BrownianLengths γ := by
  sorry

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
        ∀ᵐ x ∂P, ∃ θ : ℝ, (p x).2 = rotate θ (G (lengthPair γ (p x).1 (p x).2)) := by
  sorry

/-- **Item 1.12** (Remark), without its last sentence on the Euclidean analogue (left out by agreement, `docs/DIVISION.md`): the observations of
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

/-! ### First tests -/

theorem item1_9_range {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : kappa' γ ∈ Ioc 4 8 ↔ 2 ≤ γ ^ 2 := by
  have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  unfold kappa'
  constructor
  · rintro ⟨-, h⟩
    rw [div_le_iff₀ h0] at h; linarith
  · intro h
    exact ⟨by rw [lt_div_iff₀ h0]; linarith, by rw [div_le_iff₀ h0]; linarith⟩

/-- The correlation `-cos(4π/κ')` is `-cos(πγ²/4)` and lies strictly between `-1` and `1`. -/
theorem correlation_mem {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    -Real.cos (4 * π / kappa' γ) = -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (4 * π / kappa' γ) ∈ Ioo (-1 : ℝ) 1 := by
  have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have e : 4 * π / kappa' γ = π * γ ^ 2 / 4 := by unfold kappa'; field_simp; ring
  have hp := Real.pi_pos
  have a0 : 0 < π * γ ^ 2 / 4 := by positivity
  have a1 : π * γ ^ 2 / 4 < π := by nlinarith
  rw [e]
  refine ⟨rfl, ?_, ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl a1.le a0
    rw [Real.cos_zero] at this; linarith
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi a0.le le_rfl a1
    rw [Real.cos_pi] at this; linarith

/-- 1.10 and the other clauses contain 1.9. -/
theorem item1_9_of_1_10 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : kappa' γ ∈ Ioc 4 8 → BrownianLengths γ := fun _ => item1_10 γ hγ

end MoT.Sfc
