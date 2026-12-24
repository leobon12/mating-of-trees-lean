import MoT.Sk03Def
import MoT.Anc_3_text

/-!
# Section 3, open pieces: negative moments (3.A9), the field from its area (3.A10), rooted formula (3.A12), and four pieces of the join

`n3_J1` to `n3_J4` are not rows of the map: they are the long steps between the rows and the numbered results.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

open MoT.Anc

/-! ## 3.A9. Negative moments -/

/-- **3.A9, the central mass of a cell** (05-field 394-416): zero boundary field on a disk, area of the concentric half; mixed field on a
half-disk, length of the middle half of the diameter; all negative moments. For the area the library has the square:
`LQGMetric.lintegral_qAreaMeasureOn_ball_rpow_lt_top_of_neg`; the text's recursion `F(t) ≤ C e^{-ct²} + F(3t/4)²` gives both.
Suppliers: 3.F2, 3.A2a to 3.A2d, 3.A4a, 3.A4b, 3.A5c. -/
theorem n3_A9a {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : ℝ} (hp : 0 < p) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) :
    (∀ (z : ℂ) (r : ℝ) (Z : Ω → Fld (ballW z r)), 0 < r → GFF P Z (fun _ => 0) →
      ∫⁻ ω, qArea γ (Z ω) (Metric.ball z (r / 2)) ^ (-p) ∂P < ⊤) ∧
    ∀ (x r : ℝ) (Z : Ω → Fld (ballW x r)), 0 < r → GFF P Z (fun _ => 0) →
      ∫⁻ ω, edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) (Z ω)) (Ioo (x - r / 2) (x + r / 2)) ^ (-p) ∂P < ⊤ := by
  sorry

/-- **3.A9, small balls and short intervals** (05-field 375-383, 416-424): second half of `Anc.anc_3_2`, and `Anc.anc_3_text_negLength`, for
every continuous `g`. Shortest proof: on `B_r(z)` the covariance is at most that of the zero boundary field of `B_{2r}(z)` plus the
constant `log(1/r) + C`, so Kahane's inequality for the convex function `y ↦ (y + δ)^{-p}`, `δ → 0`, compares with a constant Gaussian
factor times the mass in 3.A9a, scaled by 3.A4. Then no harmonic function is needed. Suppliers: 3.A9a, 3.A2a, 3.A2b, 3.A4a, 3.A4b, 3.A1b;
`LQGMetric.Kahane.kahane_convexity`. -/
theorem n3_A9b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : ℝ} (hp : 0 < p) :
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) → IsGaussField U (bulkKer g) μ → LocGFF U μ →
      ∀ K ⊆ points U, IsCompact K → ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 r₀,
        ∫⁻ h, qArea γ h (Metric.ball z r) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D))) ∧
    ∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
      IsGaussField U (edgeKer g) μ → LocGFFEdge U J μ → ∀ K ⊆ J, IsCompact K → ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ K, ∀ r ∈ Ioo 0 r₀,
        ∫⁻ h, edgeLen γ J h (Ioo (x - r) (x + r)) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D)) := by
  sorry

/-! ## 3.A10. The field is read from its area -/

/-- **3.A10, the core** (05-field 427-470): for the zero boundary field `Z` of a disk, `∫ φ(w) (γ⁻¹ log μ(B_ε(w)) - e_ε(w)) dw → (Z, φ)` in `L²`,
where `e_ε` is a deterministic function, the same for every such `Z` (the mean of `γ⁻¹ log μ(B_ε(w))`; put `e_ε(w) = 0` where `B_{2ε}(w)` leaves
the disk). Second moments of `D_ε` bounded, covariances off the diagonal → 0. Suppliers: 3.F2, 3.A2a, 3.A2c, 3.A4a, 3.A5a, 3.A5c, 3.A9a, 3.A9b. -/
theorem n3_A10a {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ e : ℝ → ℂ → ℝ, (∀ ε > 0, Measurable (e ε) ∧ ∃ C, ∀ w, |e ε w| ≤ C) ∧
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z r)), GFF P Z (fun _ => 0) →
        ∀ φ : Test (ballW z r), Tendsto (fun ε => eLpNorm (fun ω =>
          (∫ w, φ w * (γ⁻¹ * Real.log (qArea γ (Z ω) (Metric.ball w ε)).toReal - e ε w)) - Z ω φ) 2 P) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- **3.A10, the rule** (05-field 471-480): on every open `V` there is ONE Borel rule which gives back the field from its area. It is stated
for a measurable family of charts `ψ_g : V → U` and almost every `g`; one point `g` and `ψ = id` is the rule in one chart. (For an
s-finite `μ` the family follows from one chart by Fubini and 3.S2d. For general `μ` use Fubini on each cell of `U`: whether the limit on a
rational disk `b` of `V` fails depends only on the field in a cell which contains `ψ_g(b)`, and there the law is dominated by a probability
measure.) Rational disks with 3.A10a along one deterministic subsequence, 3.A2c for the additions, a partition of unity.
Suppliers: 3.A10a, 3.S2a, 3.S2d, 3.A2m, 3.A2a, 3.A2c, 3.A4a, 5.M6. -/
theorem n3_A10b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (V : Window) : ∃ Rec : Measure ℂ → Fld V, Measurable Rec ∧
    ∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ (Γ : Type) (_ : MeasurableSpace Γ) (ν : Measure Γ) (_ : SFinite ν)
      (ψ : Γ → ℂ → ℂ), (∀ g, Conf (ψ g) V U) → (∀ z ∈ points V, Measurable fun g => ψ g z) →
        ∀ᵐ h ∂μ, ∀ᵐ g ∂ν, Rec (qArea γ (chg γ V (ψ g) h)) = chg γ V (ψ g) h := by
  sorry

/-- **3.A10, the rule for marked fields** on the plane (05-field 481-491), one rule for all positions of the marks; the input is the area off
the marks with the marks. Stated for a measurable family of similarities and almost every one of them. At a mark use tests cut off at
radius `2^{-j}`: the discarded Gaussian pairings are `O(2^{-3j/2})` by 3.A3, and the addition is locally integrable.
Suppliers: 3.A10b (its proof, off the marks), 3.S2d, 3.A3, 5.M6. -/
theorem n3_A10c {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (n : ℕ) : ∃ Rec : (Fin n → ℂ) × Measure ℂ → PlaneField, Measurable Rec ∧
    ∀ (p : Fin n → ℂ) (μ : Measure PlaneField), MarkedGFF p μ → ∀ (Γ : Type) (_ : MeasurableSpace Γ) (ν : Measure Γ) (_ : SFinite ν)
      (a b : Γ → ℂ), Measurable a → Measurable b → (∀ g, a g ≠ 0) →
        ∀ᵐ h ∂μ, ∀ᵐ g ∂ν, Rec (markedArea γ (backMarks (a g) (b g) p) (chg γ ⊤ (simil (a g) (b g)) h)) =
          chg γ ⊤ (simil (a g) (b g)) h := by
  sorry

/-! ## 3.A12. The rooted formula -/

/-- **3.A12** (05-field 526-546, `eq:camp`): `Anc.anc_3_text_campbell`, area and length, with the symmetric `g`. Gaussian tilt of the
approximants, uniform integrability from 3.A5a, monotone class. Suppliers: 3.A1b, 3.A2a to 3.A2d, 3.A2m, 3.A5a, 3.A5b; patterns
`QuantumZipper.PalmArea.palm_formula_area_free`, `QuantumZipper.PalmFree.palm_formula_free`. -/
theorem n3_A12 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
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

/-! ## Pieces of the join -/

/-- **3.J1, shift by a smooth function with compact support, with its density written by the field** (05-field 510-517):
`Anc.anc_3_text_shift`. `S03F4.law_field` gives the law; what is left is that `X = h(-Δf/2π)` is the pairing `(h, f)_∇`, that is
`∬ K(z,w) (-Δf/2π)(z) ψ(w) = ∫ f ψ` for the four kernels (pinned: minus `∫ f dσ ∫ ψ`; lateral: `log max(|z|,|w|)` is minus the potential of
the circle of radius `|w|`, so its pairing is an average of `f` over that circle, which is zero). Suppliers: 3.F1, 3.F3 (`exists_latH`,
`exists_latC`), 3.F4 (`law_field`, `IsDir`). -/
theorem n3_J1 : type_of% anc_3_text_shift := by
  sorry

/-- **3.J2, local equivalence at a Dirichlet edge** (05-field 521-524 "for Dirichlet edges the difference of the two local means must vanish
along the common edge"): clause (3) of `Anc.anc_3_text_equiv`. 3.F4 has disks (zero boundary) and half-disks (mixed field) only. Cut `u` off
near the half-circle; the result is Lipschitz with zero trace on the whole boundary, so its odd extension has finite energy in the double.
Suppliers: 3.F4 (its parts B, C, H, I). -/
theorem n3_J2 (Ω E : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace E) (P : Measure Ω) (T : Ω → E) (u : E → ℂ → ℝ) (r' r : ℝ)
    (hr : r' < r) (hT : AEMeasurable T P) (x : ℝ) (Z : Ω → Fld (halfBallW x r)) (hZ : GFF P Z (fun _ => 0)) (hi : IndepFun Z T P)
    (hu : ∀ t, SmoothOn (u t) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im})) (h0 : ∀ (t : E) (y : ℝ), |y - x| < r → u t y = 0)
    (hm : Measurable fun t => regular (halfBallW x r) (u t)) :
    EquivLaw (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) (u (T ω)))))
      (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω))) := by
  sorry

/-- **3.J3, all automorphic charts at once** (05-field 493-506), without a law on the fields: the automorphisms of `ℍ`, `𝔻`, the strip are a
measurable family `ψ_g` with a measure `ν` whose null sets are kept by composition; so from a rule `R` which works in almost every chart of a
good field one gets a rule `R'` which works in EVERY chart. `Γ` = real 2×2 matrices of positive determinant with Lebesgue measure
(composition with a fixed matrix is linear and invertible), carried to `U` by a fixed conformal map onto `ℍ`. `R' m` is the point which carries
the law under a probability `ν' ~ ν` of `g ↦ (ψ_g⁻¹)`-chart of `R (ψ_g⁻¹ m)`. For the measurability in `(g, m)` make `m` zero unless it is finite on
compact sets. Suppliers: 3.A11 (`exists_pick` and the pattern of `all_charts`), 3.A4a, 5.M6 (`measurable_chg_family`). -/
theorem n3_J3 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (U : Window) (hU : U = hWin ∨ U = dWin ∨ U = stripWin) :
    ∃ (Γ : Type) (_ : MeasurableSpace Γ) (ν : Measure Γ) (_ : SFinite ν) (ψ : Γ → ℂ → ℂ),
      (∀ g, Conf (ψ g) U U) ∧ (∀ z ∈ points U, Measurable fun g => ψ g z) ∧
      ∀ R : Measure ℂ → Fld U, Measurable R → ∃ R' : Measure ℂ → Fld U, Measurable R' ∧
        ∀ h : Fld U, AreaGood γ h → (∀ᵐ g ∂ν, R (qArea γ (chg γ U (ψ g) h)) = chg γ U (ψ g) h) →
          ∀ ψ' : ℂ → ℂ, ConfOnto ψ' U U → R' (qArea γ (chg γ U ψ' h)) = chg γ U ψ' h := by
  sorry

/-- **3.J4, all similarities at once**, the same for marked fields on the plane; the family is `z ↦ a z + b`, `(a, b) ∈ ℂ²` with Lebesgue
measure, `a ≠ 0`. Suppliers: 3.A11, 3.A4a, 5.M6. -/
theorem n3_J4 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (n : ℕ) (R : (Fin n → ℂ) × Measure ℂ → PlaneField) (hR : Measurable R) :
    ∃ R' : (Fin n → ℂ) × Measure ℂ → PlaneField, Measurable R' ∧
      ∀ (p : Fin n → ℂ) (h : PlaneField), AreaGood γ (restrictField (offMarks p) h) →
        (∀ᵐ q : {q : ℂ × ℂ // q.1 ≠ 0} ∂(volume.comap Subtype.val),
          R (markedArea γ (backMarks q.1.1 q.1.2 p) (chg γ ⊤ (simil q.1.1 q.1.2) h)) = chg γ ⊤ (simil q.1.1 q.1.2) h) →
        ∀ a b : ℂ, a ≠ 0 → R' (markedArea γ (backMarks a b p) (chg γ ⊤ (simil a b) h)) = chg γ ⊤ (simil a b) h := by
  sorry

end MoT.Sk03
