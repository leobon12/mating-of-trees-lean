import MoT.Sk03Def

/-!
# Section 3, open pieces: change of chart (3.A4), moments, mean and support (3.A5, 3.A6), sections (3.A8)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

open MoT.Anc

/-! ## 3.A4. Change of chart, simultaneously -/

/-- **3.A4 for the area** (05-field 352-365), without probability: for ONE good field and EVERY conformal `ψ : V → U` the new field is good
and its area is the image. The transported test differs from the test at `ψ z` of radius `|ψ'(z)| ε` by a bump of size `C ε` and
height `C/ε`, so the values differ by `O(ε^{1/2})`; `γ Q = 2 + k/2`; the change `s ↦ s - log|ψ'|` costs two end bands. With `ψ = id`:
the area is local. The window form alone is `S03A1B.area_window`. Suppliers: none open; the words of 3.A3. -/
theorem n3_A4a {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U V : Window} {h : Fld U} (H : AreaGood γ h) {ψ : ℂ → ℂ} (hψ : Conf ψ V U) :
    AreaGood γ (chg γ V ψ h) ∧
      ∀ B ⊆ points V, MeasurableSet B → qArea γ (chg γ V ψ h) B = qArea γ h (ψ '' B) := by
  sorry

/-- **3.A4 for the length**, for every chart which carries the flat edge `I` into the flat edge `J`. By reflection `ψ` is analytic across
`I`; its boundary values `g` are continuous, injective, with positive derivative. Suppliers: none open; the words of 3.A3; reflection
from `QuantumZipper` (`BasicsReflection.lean`). -/
theorem n3_A4b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U V : Window} {I J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h)
    {ψ : ℂ → ℂ} {g : ℝ → ℝ} (hψ : EdgeChart ψ V U I J g) :
    ContinuousOn g I ∧ InjOn g I ∧ EdgeGood γ I (chg γ V ψ h) ∧
      ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ h) B = edgeLen γ J h (g '' B) := by
  sorry

/-! ## 3.A5. Moments of small balls, mean, support -/

/-- **3.A5, moments of small balls** (05-field 253-285, `eq:smallpositive`): for the covariance `-log|z-w| + g` (at the edge
`-log|z-w| - log|z-w̄| + g`) with `g` continuous, `K` compact, and all orders `0 < q < q₀` with one `q₀ > 1`: the moment of order `q` of the
mass of a ball of radius `r` is at most `C r^{d q + (b/2) q (1-q)}`, for the approximants at every scale `e^{-s} ≤ r` and for the measure.
For `q > 1` this is the text's bound `d + p (d - b (1+p)/2)`, `q = 1 + p`. Suppliers: 3.A1b, 3.A2c, 3.A2d; Kahane's inequality
`LQGMetric.Kahane.kahane_convexity`. -/
theorem n3_A5a {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∃ q₀ : ℝ, 1 < q₀ ∧ ∀ q ∈ Ioo 0 q₀,
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) → IsGaussField U (bulkKer g) μ → LocGFF U μ →
      ∀ K ⊆ points U, IsCompact K → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 r₀,
        (∀ s, Real.exp (-s) ≤ r → ∫⁻ h, (∫⁻ w in Metric.ball z r, ENNReal.ofReal (areaDens γ h s w)) ^ q ∂μ ≤
          ENNReal.ofReal (C * r ^ areaExp γ q)) ∧
        ∫⁻ h, qArea γ h (Metric.ball z r) ^ q ∂μ ≤ ENNReal.ofReal (C * r ^ areaExp γ q)) ∧
    ∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
      IsGaussField U (edgeKer g) μ → LocGFFEdge U J μ → ∀ K ⊆ J, IsCompact K → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ K, ∀ r ∈ Ioo 0 r₀,
        (∀ s, Real.exp (-s) ≤ r → ∫⁻ h, (∫⁻ y in Ioo (x - r) (x + r), ENNReal.ofReal (edgeDens γ h s y)) ^ q ∂μ ≤
          ENNReal.ofReal (C * r ^ lenExp γ q)) ∧
        ∫⁻ h, edgeLen γ J h (Ioo (x - r) (x + r)) ^ q ∂μ ≤ ENNReal.ofReal (C * r ^ lenExp γ q) := by
  sorry

/-- **3.A5, the mean** (05-field 201-204, 285-287): the clauses "Mean" of `Anc.anc_3_1`. The mean of the approximant at `z` is
`exp((k/2) (g averaged twice around z))`, which tends to `e^{k g(z,z)/2}` locally uniformly; the moments above one give uniform
integrability. Suppliers: 3.A5a, 3.A2a, 3.A2b. -/
theorem n3_A5b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) → IsGaussField U (bulkKer g) μ → LocGFF U μ →
      ∀ B ⊆ points U, MeasurableSet B →
        ∫⁻ h, qArea γ h B ∂μ = ∫⁻ z in B, ENNReal.ofReal (Real.exp (γ ^ 2 * g z z / 2))) ∧
    ∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
      IsGaussField U (edgeKer g) μ → LocGFFEdge U J μ → ∀ B ⊆ J, MeasurableSet B →
        ∫⁻ h, edgeLen γ J h B ∂μ = ∫⁻ x in B, ENNReal.ofReal (Real.exp ((γ / 2) ^ 2 * g x x / 2)) := by
  sorry

/-- **3.A5, no atoms and full support** (05-field 203, 288-297), for every field of the class. Atoms: a grid and a moment above one.
Positivity: zero-one law for the coefficients in a smooth energy basis, for the local field of a cell; then 3.A2c, 3.A2d.
Suppliers: 3.A5a, 3.A5b, 3.A2a to 3.A2d; `QuantumZipper` `ZeroOneCM`. -/
theorem n3_A5c {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ᵐ h ∂μ, diffuseSupport (points U) (qArea γ h)) ∧
    ∀ (U : Window) (J : Set ℝ) (μ : Measure (Fld U)), FlatEdge U J → LocGFFEdge U J μ → ∀ᵐ h ∂μ, diffuseSupport J (edgeLen γ J h) := by
  sorry

/-! ## 3.A6. Fractional moments up to the edge -/

/-- **3.A6, compact sets which reach the edge** (05-field 211-215, 299-309): clause of `Anc.anc_3_1`. Boxes at height `2^{-j}`:
`E mass^p ≤ C 2^{-j f(p)}`, `f(p) - 1 = -(k p - 2)(p - 1/2) > 0` for `1/2 < p < min(1, 2/k)`; sum over `O(2^j)` boxes, then a smaller
exponent. Suppliers: 3.A5a, 3.A2a; `LQGMetric.Kahane.kahane_convexity`. -/
theorem n3_A6a {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 0 < q) (hq' : q < min 1 (2 / γ ^ 2)) (U : Window) (J : Set ℝ)
    (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)) (hJ : FlatEdge U J) (hg : Cont2 g (points U ∪ onLine J))
    (hμ : IsGaussField U (edgeKer g) μ) (hl : LocGFF U μ) (K : Set ℂ) (hK : K ⊆ points U ∪ onLine J) (hK' : IsCompact K) :
    ∫⁻ h, qArea γ h K ^ q ∂μ < ⊤ := by
  sorry

/-- **3.A6, unit bands of the lateral fields** (05-field 216-221, 310-313), uniformly in the position: area on the strip for
`0 < q < min(1, 2/k)`, area on the cylinder for `0 < q ≤ 1`, length on either bank in the mean. The position is removed by a dilation
(`S03F3.symm_half`, `symm_plane` and 3.A4a, 3.A4b); then 3.A6a and the mean 3.A5b. Suppliers: 3.F3, 3.S2b, 3.A2a to 3.A2d, 3.A4a, 3.A4b,
3.A5b, 3.A6a. -/
theorem n3_A6b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ q : ℝ, 0 < q → q < min 1 (2 / γ ^ 2) → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
      ∫⁻ Y, qArea γ (latField γ Y) (band x) ^ q ∂gaussField hWin latH ≤ C) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
      ∫⁻ Y, planeArea γ (latField γ Y) (band x) ^ q ∂gaussField ⊤ latC ≤ C) ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (s : Side) (x : ℝ),
      ∫⁻ Y, bankLen γ (latField γ Y) s (Icc (Real.exp x) (Real.exp (x + 1))) ∂gaussField hWin latH ≤ C := by
  sorry

/-! ## 3.A8. Sections -/

/-- **3.A8** (05-field 371-392): first half of `Anc.anc_3_2`. A section with positive mass has positive mass in some cell of the cover. The
area has no atoms, so inside this ONE cell there are two disjoint rational disks in both of which the section has positive mass. (Nothing
is known of the joint law in two different cells.) Split off the independent zero boundary fields `Z₁, Z₂` of the two disks. Each charges at
most countably many sections, and no fixed section by the mean; so the two countable sets are disjoint almost surely. Continuous additions do
not change which sections are charged (3.A2c). Suppliers: 3.F2, 3.A2a, 3.A2c, 3.A5b, 3.A5c. -/
theorem n3_A8 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (U : Window) (μ : Measure (Fld U)) (hμ : LocGFF U μ) :
    (∀ᵐ h ∂μ, ∀ c : ℝ, qArea γ h {z | z.re = c} = 0) ∧
    ∀ z₀ : ℂ, ∀ᵐ h ∂μ, ∀ r : ℝ, qArea γ h (Metric.sphere z₀ r) = 0 := by
  sorry

end MoT.Sk03
