import MoT.Anc3Def

/-!
# Section 3, what later sections take from the running text: the class of fields, splitting, comparison of Gaussian fields

* `anc_3_text_fields`, `anc_3_text_closed`: which fields are "locally a GFF plus a continuous function";
* `anc_3_text_split`, `anc_3_text_split_edge`: "split off the independent zero-boundary fields" (05:148-180; docs/reading/sections-03-06.md F2);
* `anc_3_text_shift`: a finite energy shift, with its density (05:633-645; docs/reading/sections-03-06.md F4 (a));
* `anc_3_text_equiv`: equivalence of local laws (05:645-656; docs/reading/sections-03-06.md F4 (b)). Used in 11.1, 14 to 17, 20.1, 23.1, 24.8, 24.10;
* `anc_3_text_campbell`: the rooted formula (3.4) `eq:camp` (docs/reading/sections-03-06.md A12). Used in 17.1, 18, 24.4;
* `anc_3_text_negLength`: negative moments of the length ("repeat the proof of 3.2", 30-gap 127-143; docs/reading/sections-03-06.md A9 (a)).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

variable {γ : ℝ}

/-- **The fields of the proof belong to the class.** Pinned free fields on `ℂ`, `ℍ` (any pin with continuous potential) and `𝔻` (smooth pin); the
lateral fields; thick wedges, beads and disks (all in `ℍ`, with the two open rays as free edges); cones and spheres, for which the GFF goes
through the marked point `0`. -/
theorem anc_3_text_fields (hγ : γ ∈ Ioo 0 2) :
    (∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ →
      LocGFF U (gaussField U (S03F1.pinKer K σ))) ∧
    (∀ σ : Measure ℂ, S03F1.IsPin hWin σ → LocGFFEdge hWin univ (gaussField hWin (S03F1.pinKer S03F1.kerH σ))) ∧
    (∀ (ρ : Test dWin) (μ : Measure (Fld dWin)), ∫ z, ρ z = 1 → IsGaussField dWin (S03F1.pinT S03F1.kerD ρ) μ → LocGFF dWin μ) ∧
    (LocGFF hWin (gaussField hWin latH) ∧ LocGFFEdge hWin {0}ᶜ (gaussField hWin latH)) ∧
    MarkedGFF ![0] (gaussField ⊤ latC) ∧
    (∀ W, γ ^ 2 / 2 ≤ W → LocGFF hWin (thickField γ W) ∧ LocGFFEdge hWin {0}ᶜ (thickField γ W)) ∧
    (∀ c, 0 < c → LocGFF hWin (beadMeasure γ c) ∧ LocGFFEdge hWin {0}ᶜ (beadMeasure γ c)) ∧
    ∀ W, 0 < W → MarkedGFF ![0] (coneField γ W) ∧ MarkedGFF ![0] (sphereField γ W) := by
  sorry

/-- **The class is stable** under random continuous additions, with any dependence, and under charts (also those which carry a flat edge
into the flat edge). For absolutely continuous changes of the law see `LocGFF.mono`. -/
theorem anc_3_text_closed (γ : ℝ) {U V : Window} {μ : Measure (Fld U)} :
    (∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U) (u : Ω → ℂ → ℝ), SFinite P → AEMeasurable h P →
      (∀ z, Measurable fun ω => u ω z) →
      ((∀ ω, ContinuousOn (u ω) (points U)) → LocGFF U (P.map h) → LocGFF U (P.map fun ω => h ω + regular U (u ω))) ∧
      ∀ J : Set ℝ, FlatEdge U J → (∀ ω, ContinuousOn (u ω) (points U ∪ onLine J)) → LocGFFEdge U J (P.map h) →
        LocGFFEdge U J (P.map fun ω => h ω + regular U (u ω))) ∧
    (∀ ψ : ℂ → ℂ, Conf ψ V U → LocGFF U μ → LocGFF V (μ.map (chg γ V ψ))) ∧
    ∀ (ψ : ℂ → ℂ) (I J : Set ℝ) (g : ℝ → ℝ), FlatEdge U J → EdgeChart ψ V U I J g → LocGFFEdge U J μ →
      LocGFFEdge V I (μ.map (chg γ V ψ)) := by
  sorry

/-- **Splitting off zero boundary fields** of finitely many disjoint disks, for the free field on `ℂ` or `ℍ` pinned off these disks: in each disk
the field is a zero boundary field plus a harmonic function; the zero boundary fields are independent of one another, and together
independent of the harmonic functions and of the field on the open exterior of the disks. -/
theorem anc_3_text_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ} (hU : S03F1.Flat U K)
    {σ : Measure ℂ} (hσ : S03F1.IsPin U σ) {h : Ω → Fld U} (hm : Measurable h) (hh : S03F1.IsGauss U (S03F1.pinKer K σ) P h)
    {n : ℕ} (z : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hz : ∀ i, Metric.closedBall (z i) (r i) ⊆ points U)
    (hd : Pairwise fun i j => Disjoint (Metric.closedBall (z i) (r i)) (Metric.closedBall (z j) (r j)))
    (h0 : σ (⋃ i, Metric.closedBall (z i) (r i)) = 0) :
    ∃ (Z : (i : Fin n) → Ω → Fld (ballW (z i) (r i))) (a : Fin n → Ω → ℂ → ℝ),
      (∀ i, GFF P (Z i) fun _ => 0) ∧ (∀ i, ∀ᵐ ω ∂P, Harmonic (Metric.ball (z i) (r i)) (a i ω) ∧
        restrictField (ballW (z i) (r i)) (h ω) = Z i ω + regular (ballW (z i) (r i)) (a i ω)) ∧
      iIndepFun Z P ∧
      IndepFun (fun ω i => Z i ω) (fun ω => (restrictField (win (points U \ ⋃ i, Metric.closedBall (z i) (r i))) (h ω),
        fun i => regular (ballW (z i) (r i)) (a i ω))) P := by
  sorry

/-- **The same at a free edge**: in a half-disk centered on the real line the free field on `ℍ`, pinned off the half-disk, is a mixed field `M`
plus a harmonic function which extends evenly to the whole disk (so it has normal derivative zero on the edge); `M` is independent of
this function and of the field on the open exterior. -/
theorem anc_3_text_split_edge {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {σ : Measure ℂ} (hσ : S03F1.IsPin hWin σ)
    {h : Ω → HField} (hm : Measurable h) (hh : S03F1.IsGauss hWin (S03F1.pinKer S03F1.kerH σ) P h) {x r : ℝ} (hr : 0 < r)
    (h0 : σ (Metric.closedBall (x : ℂ) r) = 0) :
    ∃ (M : Ω → Fld (halfBallW x r)) (a : Ω → ℂ → ℝ), Measurable M ∧
      (∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (Z : Ω' → Fld (ballW x r)), GFF P' Z (fun _ => 0) →
        P.map M = P'.map fun ω => S03F1.evenFld (halfBallW x r) (Z ω)) ∧
      (∀ᵐ ω ∂P, Harmonic (Metric.ball (x : ℂ) r) (a ω) ∧ (∀ z, a ω (star z) = a ω z) ∧
        restrictField (halfBallW x r) (h ω) = M ω + regular (halfBallW x r) (a ω)) ∧
      IndepFun M (fun ω => (restrictField (win (points hWin \ Metric.closedBall (x : ℂ) r)) (h ω),
        regular (halfBallW x r) (a ω))) P := by
  sorry

/-- **A finite energy shift** is an equivalent change of law, with the density `exp((h,f)_∇ - ‖f‖²/2)`, where `(h,f)_∇ = (h, -Δf/2π)` and
`‖f‖² = ∫ f (-Δf/2π) = (2π)⁻¹ ∫ |∇f|²`. For a smooth `f` with compact support in `U`: (1) the zero boundary field on a bounded set or on a part
of `ℍ`; (2) the pinned free field ("one shifts by the corresponding pinned representative"); (3), (4) the lateral fields, if `f` has mean zero
on all circles (semicircles) about `0`: "no radial change is made" (20.1). -/
theorem anc_3_text_shift :
    (∀ (U : Window), Bornology.IsBounded (points U) ∨ U ≤ hWin → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld U),
      GFF P Z (fun _ => 0) → ∀ f : Test U, (P.map fun ω => Z ω + regular U f) =
        weight (P.map Z) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2)) ∧
    (∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ → ∀ f : Test U,
      (gaussField U (S03F1.pinKer K σ)).map (fun h => h + regular U fun z => f z - ∫ w, f w ∂σ) =
        weight (gaussField U (S03F1.pinKer K σ)) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2)) ∧
    (∀ f : PlaneTest, (∀ r > 0, ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) = 0) →
      (gaussField ⊤ latC).map (fun h => h + regular ⊤ f) =
        weight (gaussField ⊤ latC) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2)) ∧
    ∀ f : HTest, (∀ r > 0, ∫ θ in (0 : ℝ)..π, f (circleMap 0 r θ) = 0) →
      (gaussField hWin latH).map (fun h => h + regular hWin f) =
        weight (gaussField hWin latH) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2) := by
  sorry

/-- `μ` and `ν` have the same null sets. -/
def EquivLaw {X : Type} [MeasurableSpace X] (μ ν : Measure X) : Prop := μ ≪ ν ∧ ν ≪ μ

/-- Smooth on `A` (up to the points of the boundary which belong to `A`). -/
def SmoothOn (f : ℂ → ℝ) (A : Set ℂ) : Prop := ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f A

/-- **Equivalence of local Gaussian laws** obtained by adding smooth functions to the same field: "a smooth function through the indicated edge
can be cut off near the artificial boundary and so gives an equivalent change of law there. The same argument conditional on an
independent harmonic function". The function `u(T)` depends on a random element `T` which is independent of the field `Z`; the statement is
about the joint law with `T`, so it holds given `T`. On a concentric smaller disk or half-disk, for
(1) the zero boundary field of a disk;
(2) the mixed field of a half-disk, `u` smooth up to the diameter, with any normal derivative;
(3) the zero boundary field of a half-disk, `u` smooth up to the diameter and zero on it ("for Dirichlet edges the difference of the two
local means must vanish along the common edge").
(4) The free field on `ℂ` or `ℍ` pinned off a disk is, on smaller disks, equivalent to the zero boundary field of the disk. -/
theorem anc_3_text_equiv :
    (∀ (Ω E : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace E) (P : Measure Ω) (T : Ω → E) (u : E → ℂ → ℝ) (r' r : ℝ), r' < r →
      AEMeasurable T P →
      (∀ (z : ℂ) (Z : Ω → Fld (ballW z r)), GFF P Z (fun _ => 0) → IndepFun Z T P → (∀ t, SmoothOn (u t) (Metric.ball z r)) →
        (Measurable fun t => regular (ballW z r) (u t)) →
        EquivLaw (P.map fun ω => (T ω, restrictField (ballW z r') (Z ω + regular (ballW z r) (u (T ω)))))
          (P.map fun ω => (T ω, restrictField (ballW z r') (Z ω)))) ∧
      (∀ (x : ℝ) (Z : Ω → Fld (ballW x r)), GFF P Z (fun _ => 0) → IndepFun Z T P →
        (∀ t, SmoothOn (u t) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im})) → (Measurable fun t => regular (halfBallW x r) (u t)) →
        EquivLaw (P.map fun ω => (T ω, restrictField (halfBallW x r')
            (S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u (T ω)))))
          (P.map fun ω => (T ω, restrictField (halfBallW x r') (S03F1.evenFld (halfBallW x r) (Z ω))))) ∧
      ∀ (x : ℝ) (Z : Ω → Fld (halfBallW x r)), GFF P Z (fun _ => 0) → IndepFun Z T P →
        (∀ t, SmoothOn (u t) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im})) → (∀ (t : E) (y : ℝ), |y - x| < r → u t y = 0) →
        (Measurable fun t => regular (halfBallW x r) (u t)) →
        EquivLaw (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) (u (T ω)))))
          (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω)))) ∧
    ∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ → ∀ (z : ℂ) (r' r : ℝ), r' < r →
      Metric.closedBall z r ⊆ points U → σ (Metric.closedBall z r) = 0 →
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z r)), GFF P Z (fun _ => 0) →
        EquivLaw ((gaussField U (S03F1.pinKer K σ)).map (restrictField (ballW z r')))
          (P.map fun ω => restrictField (ballW z r') (Z ω)) := by
  sorry

/-- **The rooted formula** (3.4) `eq:camp`, with a deterministic continuous mean `m` ("deterministic continuous additions weight the spatial
density by their Weyl factors"): under `P(dh) μ_h(dz)` the point `z` has the density `e^{λ m(z) + λ² R(z)/2}`, and given `z` the field is `h` plus
`λ` times the covariance with `z`; for the area (`λ = γ`) and for the length on a flat free edge (`λ = γ/2`; there the covariance is
`-2 log|w-z| + ...`, so that the insertion is `-γ log|w-z|` in both cases). An independent random element may be adjoined by Tonelli. -/
theorem anc_3_text_campbell (hγ : γ ∈ Ioo 0 2) :
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (m : ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) →
      (∀ z ∈ points U, ∀ w ∈ points U, g z w = g w z) → ContinuousOn m (points U) →
      IsGaussField U (bulkKer g) μ → LocGFF U μ → ∀ F : Fld U × ℂ → ℝ≥0∞, Measurable F →
        ∫⁻ h, ∫⁻ z, F (h + regular U m, z) ∂qArea γ (h + regular U m) ∂μ =
          ∫⁻ z in points U, ENNReal.ofReal (Real.exp (γ * m z + γ ^ 2 * g z z / 2)) *
            ∫⁻ h, F (h + regular U fun w => m w + γ * bulkKer g w z, z) ∂μ) ∧
    ∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (m : ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
      (∀ z ∈ points U, ∀ w ∈ points U, g z w = g w z) → ContinuousOn m (points U ∪ onLine J) →
      IsGaussField U (edgeKer g) μ → LocGFFEdge U J μ → ∀ F : Fld U × ℝ → ℝ≥0∞, Measurable F →
        ∫⁻ h, ∫⁻ x, F (h + regular U m, x) ∂edgeLen γ J (h + regular U m) ∂μ =
          ∫⁻ x in J, ENNReal.ofReal (Real.exp (γ / 2 * m x + (γ / 2) ^ 2 * g x x / 2)) *
            ∫⁻ h, F (h + regular U fun w => m w + γ / 2 * edgeKer g w x, x) ∂μ := by
  sorry

/-- **Negative moments of the length** of short intervals on a free edge, as in 3.2: for `K ⊆ J` compact and every `p > 0` there are `C, D, r₀`
with `E ν((x-r,x+r))^{-p} ≤ C r^{-D}`, `x ∈ K`, `0 < r < r₀`. In particular the length of the lateral field on a unit bank interval has all
negative moments (§22, `eq:xmoment`). -/
theorem anc_3_text_negLength (hγ : γ ∈ Ioo 0 2) (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)) (hJ : FlatEdge U J)
    (hg : Cont2 g (points U ∪ onLine J)) (hμ : IsGaussField U (edgeKer g) μ) (hl : LocGFFEdge U J μ) (K : Set ℝ) (hK : K ⊆ J)
    (hK' : IsCompact K) (p : ℝ) (hp : 0 < p) :
    ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ K, ∀ r ∈ Ioo 0 r₀,
      ∫⁻ h, edgeLen γ J h (Ioo (x - r) (x + r)) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D)) := by
  sorry

end MoT.Anc
