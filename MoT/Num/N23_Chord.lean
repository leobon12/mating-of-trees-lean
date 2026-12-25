import MoT.Num.N23_ChordDef
import MoT.Num.N23_C1
import MoT.Num.N23_C3Q8
import MoT.Num.N23_C4
import MoT.Num.N23_C4Bridge
import MoT.Num.N23_ContRoot

/-! # The content of the chord, in the form which 23.5 uses

For the ordinary chordal `SLE_k` in `ℍ` from `0` to `∞`, `k = γ² ∈ (0,4)`. These two statements are **part** of what
G. Lawler and M. Rezaei prove in *Minkowski content and natural parameterization for the Schramm-Loewner evolution*
(Ann. Probab. 43 (2015), arXiv 1211.4146v2), Theorems 1.1 and 3.1, together with the rule for the contents under a conformal map.

`chord_content` is proved in this form if it is proved here. **Of Theorems 1.1 and 3.1 it contains:**
* almost surely every compact interval of times away from the two ends of the curve has a `d`-content, and these contents are
  the masses of one measure which charges every nondegenerate interval (1.1, first two points) and has no atoms (the
  continuity in the third point). The times are those of the curve as a `Curve`, `0 < s ≤ t < 1`, not capacity times.

**Besides these it states:**
* a bound `E μ(Γ)² ≤ C 2^{-dn} ∫_Γ G` for every dyadic square `Γ` of side `2^{-n}` at height at least its side, with one `C`.
  This is a weaker form of their Lemma 3.5, which bounds the upper content `Z(Γ) ≥ μ(Γ)`; it uses Theorem 3.1 too;
* that the measure depends on the curve in a Borel way and sits on the times in `(0,1)`.

**It does not contain:**
* the range `4 ≤ κ < 8`;
* the content of the initial pieces `γ(0,t]` and its finiteness there;
* the second equality `Cont_d(γ_t) - Cont_d(γ_s) = Cont_d(γ(s,t] ∩ H_s)`;
* the Hölder continuity of `t ↦ Cont_d(γ_t)`, with one exponent on every `[0,t₀]`;
* for bounded domains `D` in `ℍ` with piecewise smooth boundary, `E Cont_d(γ ∩ D) = G(D)` and
  `E Cont_d(γ ∩ D)² = G²(D)`, with the one-point and two-point Green functions, and the formula for the conditional
  expectation given `γ_t`;
* Theorem 3.1's limit `μ(Γ) = lim J_r(Γ)` in `L²` and almost surely, the equality `Cont_d(γ ∩ Γ) = μ(Γ)` on dyadic squares,
  the vanishing content near their edges, the identities `E μ(Γ) = ∫_Γ G`, `E μ(Γ)² = ∫∫_{Γ²} G(z,w)`, and
  `E Z(Γ)² < ∞` for the upper content;
* the first moment bound `E Z(Γ) ≤ C ∫_Γ G` of Lemma 3.5.

`content_change_of_chart` is not one of their theorems: the paper states the rule for conformal maps in a remark of its
introduction, without proof, and for the curve itself. The statement here is deterministic, and more general. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

/-- **The content of the chord.** There is a Borel choice `m` of a measure on the times of the curve which, for almost every
chord, is its natural occupation measure; its image in the plane satisfies the second moment bound on the dyadic squares
at height at least their side. -/
theorem chord_content (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ m : Curve → Measure ℝ, Measurable m ∧
      (∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, IsContentMeasure (dim γ) A (m A)) ∧
      ∃ C : ℝ≥0, ∀ (n j : ℤ) (k : ℕ), 0 < k →
        ∫⁻ A, ((m A).map (point A) (dyadicSquare n j k)) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
          C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) *
            ∫⁻ z in dyadicSquare n j k, ENNReal.ofReal (green γ z) := by
  have hκ : γ ^ 2 ∈ Ioo (0 : ℝ) 4 := ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩
  obtain ⟨c, C, β, hc, hC, hβ, h⟩ := one_point_domain hκ
  exact chord_content_of_pairStep γ hγ (pairStep_of_half hγ (chord_decorrelation_half hκ ⟨hc, hC, hβ, h⟩))

/-- **Change of chart.** For a simple arc whose compact subarcs have `d`-contents given by a measure `m` without atoms, the
image under a conformal map `f` of a neighbourhood of the arc has the contents given by `|f'|^d m`. Nothing random. -/
theorem content_change_of_chart {d : ℝ} (hd : d ∈ Ioo 1 2) {a b : ℝ} {c : ℝ → ℂ} (hc : ContinuousOn c (Icc a b))
    (hi : InjOn c (Icc a b)) (m : Measure ℝ) (hm : ∀ t, m {t} = 0) (hfin : m (Icc a b) ≠ ∞)
    (hcont : ∀ s t, a ≤ s → s ≤ t → t ≤ b → HasContent d (c '' Icc s t) (m (Icc s t)))
    {U : Set ℂ} (hU : IsOpen U) (hcU : MapsTo c (Icc a b) U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U) :
    ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      HasContent d ((f ∘ c) '' Icc s t) (∫⁻ u in Icc s t, ENNReal.ofReal (‖deriv f (c u)‖ ^ d) ∂m) := by
  exact Piece.content_change_of_chart hd hc hi m hm hfin hcont hU hcU hf hfi

end MoT.N23
