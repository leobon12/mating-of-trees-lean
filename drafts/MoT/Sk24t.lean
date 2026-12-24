import MoT.Sk24tDef
import MoT.S33P1M
import MoT.ZipCut

/-!
# Section 24, second part: the open pieces of 24.4 and 24.5

Text: `35-tagfield.tex`. Report: docs/reading/section-24.md (N8, N9a, N9b). `b = γ/2`, `d = Q - γ` (`dDr`), `c = (k-2)/γ` (`cDr`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk24t

open MoT.Anc MoT.For

/-- **24.N8** = Lemma 24.4 (`35-tagfield.tex` 8-112; report of Section 24 N8). Row of group A, written here because N9a and N12 need its exact form.
Bead of any drift magnitude `a > 0`, one more point `t` from the length of the lower edge (the right bank, the positive ray), and the tag moved to
`e^v` by a dilation: the field is `G - a|Re ·| + b K(·,v) + u` with `u` from `e^{(b-a)u} du`. The factor `e^{b(b-a)|v|}` is `w₀(v)` of the text;
the constant `C` is the same for all `v`, and `v = 0` is included. (`C = 1/a` by 24.N7.) The two old ends are `0` and `∞` on both sides.
Second part: for each `v` the sample has finite positive bank lengths and area, without atoms and with full support, also at the tag.
Suppliers: 24.N7, 3.F3, 3.A5, 3.A12, 4.C1, 4.L6. -/
theorem n8 {γ a : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) :
    (∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ (v : ℝ) (F : HField → ℝ≥0∞), Measurable F →
      ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (atTag γ v (h, t)) ∂qLen γ h ∂beadMeasure γ a =
        C * ENNReal.ofReal (Real.exp (γ / 2 * (γ / 2 - a) * |v|)) *
          ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) * ∫⁻ G, F (tagFld γ a v G u) ∂freeH) ∧
    ∀ v : ℝ, ∀ᵐ G ∂freeH, (∀ s, 0 < bankTotal γ (tagFld γ a v G 0) s ∧ bankTotal γ (tagFld γ a v G 0) s < ⊤) ∧
      0 < qArea γ (tagFld γ a v G 0) univ ∧ qArea γ (tagFld γ a v G 0) univ < ⊤ ∧
      diffuseSupport {0}ᶜ (qLen γ (tagFld γ a v G 0)) ∧ diffuseSupport (points hWin) (qArea γ (tagFld γ a v G 0)) := by
  sorry

/-- **24.N9a** (`35-tagfield.tex` 120-162; report of Section 24 N9a). A disk of `n_{(d)}` with its two marks `0, ∞` and a third point `x` from the length of the whole
boundary: the measure on surfaces with three marked points is invariant under all permutations of the points. Here are the three transpositions; each
is written with the chart in which the new first two marks are `0, ∞`. (1) second and third: marks `(0, x, ∞)`, chart `markChart 0 x`, the old `∞` is at
`-1/x`; (2) first and second: `(∞, 0, x)`, chart `-1/z`; (3) first and third: `(x, ∞, 0)`, chart `z + x`. `F` must not depend on the chart.
Both sides are infinite in general (values in `[0,∞]`).
Suppliers: 24.N8 (`a = d`, `v = 0`), 3.F1, 3.A4, 3.A12, 4.C1, 4.C3. -/
theorem n9a {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (F : HField × ℝ → ℝ≥0∞) (hF : Measurable F) (hF' : ChartFree γ F) :
    ∫⁻ h, ∫⁻ x, F (h, x) ∂qLen γ h ∂diskField γ 2 =
      ∫⁻ h, ∫⁻ x, F (chg γ hWin (S33P1.markChart 0 x) h, -x⁻¹) ∂qLen γ h ∂diskField γ 2 ∧
    ∫⁻ h, ∫⁻ x, F (h, x) ∂qLen γ h ∂diskField γ 2 =
      ∫⁻ h, ∫⁻ x, F (chg γ hWin (fun z => -1 / z) h, -x⁻¹) ∂qLen γ h ∂diskField γ 2 ∧
    ∫⁻ h, ∫⁻ x, F (h, x) ∂qLen γ h ∂diskField γ 2 =
      ∫⁻ h, ∫⁻ x, F (chg γ hWin (affChart 1 x) h, -x) ∂qLen γ h ∂diskField γ 2 := by
  sorry

/-- **24.N9b** (`35-tagfield.tex` 114-119, 164-202; report of Section 24 N9b): the resampling identity for the two marks, for the measure `n_{(d)}` and for the disk of
every perimeter `l > 0`. `markChart p q` carries `0, ∞` to the points `p, q` of the boundary.
Suppliers: 24.N9a, 4.C3. -/
theorem n9b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (F : Bead γ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ h, F (Bead.of γ h) ∂diskField γ 2 =
      ∫⁻ h, (qLen γ h univ)⁻¹ ^ 2 * ∫⁻ q, ∫⁻ p, F (Bead.of γ (chg γ hWin (S33P1.markChart p q) h)) ∂qLen γ h ∂qLen γ h ∂diskField γ 2 ∧
    ∀ l : ℝ, 0 < l → ∫⁻ h, F (Bead.of γ h) ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ ^ 2 * ∫⁻ q, ∫⁻ p, F (Bead.of γ (chg γ hWin (S33P1.markChart p q) h)) ∂qLen γ h ∂qLen γ h ∂diskAt γ 2 l := by
  sorry

end MoT.Sk24t
