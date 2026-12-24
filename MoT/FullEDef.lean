import MoT.SfcItemsDef
import MoT.SfcInverseDef

/-!
# Items 1.9 to 1.12 for every embedding of the cone (words)

DMS state 1.9 to 1.12 for "a γ-quantum cone `(ℂ, h, 0, ∞)`", that is for any representative of the surface. `AnyCoupled` is this setting: only the
surface of `h` has the law of the cone. `Sfc.Coupled` is the case of the first-hit chart.

One clause has to be read with care. `Sfc.walk`, the frontier walk at a time, is read from the curve by a Borel map which is fixed for almost every curve of the
law `curveLaw γ` only. If the embedding depends on the field, the curve seen from a *fixed* quantum time need not avoid the exceptional null set of this map in
the given chart. So the clause at a fixed time is stated in almost every chart `z ↦ m z` of the surface (the lengths do not depend on the chart); at almost every
time it holds in the given chart too (`IsPair`), and at all times at once the frontiers are the walks of the tree (`AllTimes`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-- The setting of 1.9 with the cone in ANY embedding `(ℂ; 0, ∞)`: the surface of `h` has the law of the cone of weight `4 - γ²`, and the space-filling
curve is independent of the field. -/
structure AnyCoupled (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop where
  prob : IsProbabilityMeasure P
  meas : AEMeasurable h P
  field : HasLawOn P (fun x => DSphere.mk γ (h x, (Fin.elim0 : Fin 0 → Curve))) (cone γ (4 - γ ^ 2))
  curve : HasLawOn P ξ (curveLaw γ)
  indep : IndepFun h ξ P

/-- "`(L, R)` is defined for all `t`": for all pairs of times the two frontiers of one colour run together from the lengths `u` and `v` on, and `u - v` is the
increment of the length; at every time the two frontiers are the common boundary of past and future. -/
def AllTimes (η : Contour) (Z : ℝ → ℝ × ℝ) : Prop :=
  (∀ i s t, ∃ u ≥ 0, ∃ v ≥ 0, u - v = coord i (Z t) - coord i (Z s) ∧
      ∀ w ≥ 0, lengthWalk η.η (fun t => coord i (Z t)) t (u + w) = lengthWalk η.η (fun t => coord i (Z t)) s (v + w)) ∧
    ∀ t, Sfc.cut η t = ⋃ i, lengthWalk η.η (fun t => coord i (Z t)) t '' Ici 0

/-- (1.9) of the paper for every embedding, as `Sfc.BrownianLengths`; `v` stands before the space. The last two clauses: at each fixed time, in almost every chart
`z ↦ m z`; and for all times at once. -/
def BrownianLengthsAny (γ : ℝ) : Prop :=
  ∃ v > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    BrownianPair 1 (-Real.cos (4 * π / kappa' γ)) (fun t x => Z x (v * t)) P ∧
      (∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x)) ∧
      (∀ t, ∀ᵐ x ∂P, ∀ᵐ m : ℂ, ∀ i, coord i (Z x t) = increment γ (similar γ m (h x, η x)).1 (similar γ m (h x, η x)).2 i 0 t) ∧
      ∀ᵐ x ∂P, AllTimes (η x) (Z x)

/-- The other clauses of 1.9 for every embedding: the clock, the invariance under a shift by the time `t`, the two halves. -/
def StationaryHalvesAny (γ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ᵐ x ∂P, MeasureTime (planeArea γ (h x)) (η x) ∧ (η x).η 0 = 0 ∧ (η x).proper ∧ ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ x = retime (η x) τ) ∧
    (∀ t : ℝ, let X := fun x => onSphere₁ γ (h x) (η x)
      let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
      AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y) ∧
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (η x) 0 e (r e x)) ∧
      P.map (fun x => (plainBeads γ (forget (r .left x)), plainBeads γ (forget (r .right x)))) =
        (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ)

/-- 1.11 for every embedding: the pair of lengths determines field and curve up to a similarity which fixes `0` and `∞`, so the decorated surface, by Borel maps
which are chosen before the space. -/
def DeterminesAny (γ : ℝ) : Prop :=
  ∃ (G : (ℝ → ℝ × ℝ) → PlaneField × Contour) (S : (ℝ → ℝ × ℝ) → DSphere γ 1), Measurable G ∧ Measurable S ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      let Z := fun x => lengthPair γ (h x) (η x)
      ∀ᵐ x ∂P, (∃ a : ℂ, a ≠ 0 ∧ (h x, η x) = similar γ a (G (Z x))) ∧ onSphere₁ γ (h x) (η x) = S (Z x)

/-- 1.12 (without its last sentence) for every embedding: for each bounded Borel test `f` of the decorated surface one sequence of functions of the
observations at the times `j / n`, chosen before the space. -/
def MeshAny (γ : ℝ) : Prop :=
  ∀ f : DSphere γ 1 → ℝ, Measurable f → (∃ M, ∀ y, |f y| ≤ M) →
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        Tendsto (fun n : ℕ => eLpNorm (fun x => f (onSphere₁ γ (h x) (η x)) - g n fun j => Z x (j / n)) 2 P) atTop (𝓝 0)

theorem measurable_surf (γ : ℝ) : Measurable fun h : PlaneField => DSphere.mk γ (h, (Fin.elim0 : Fin 0 → Curve)) :=
  (DSphere.measurable_mk γ 0).comp (measurable_id.prodMk measurable_const)

/-- The first-hit chart is one of the embeddings. -/
theorem any_of_coupled {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) : AnyCoupled γ P h ξ where
  prob := hC.prob
  meas := hC.field.1
  field := ⟨(measurable_surf γ).comp_aemeasurable hC.field.1, by
    have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_surf γ).aemeasurable hC.field.1
    rw [hC.field.2] at h1
    exact h1.symm⟩
  curve := hC.curve
  indep := hC.indep

end MoT.Full
