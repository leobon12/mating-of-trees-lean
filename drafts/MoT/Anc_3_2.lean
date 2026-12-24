import MoT.Anc3Def

/-!
# Lemma 3.2 of the text (`l:localmass`, `05-field.tex` lines 398 to 411): sections and small balls
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Lemma 3.2.** *Sections.* For a law `μ` of fields which are locally a GFF plus a continuous function: almost surely ALL vertical sections
have area zero (in the strip these are the sections `{x} × (0,π)`; the domain may be any open set), and for each fixed point `z₀` almost
surely ALL circles about `z₀` have area zero. As the continuous function is arbitrary, "continuous changes of the field" are included.

*Small balls.* If the covariance is `-log|z-w| + g` with `g` continuous (pinned fields, and lateral fields off `0`: "the basic Gaussian
fields, also lateral fields on bands of fixed width"), then for `K` compact in the open domain and every `p > 0` there are `C, D, r₀` with
`E μ(B_r(z))^{-p} ≤ C r^{-D}` for `z ∈ K`, `0 < r < r₀`. (`0^{-p} = ∞`, so this contains that the area is positive.) The lateral estimate on a
band anywhere, uniformly, follows by `anc_3_text_symm`.

The class of fields is the repair G1 of report docs/reading/sections-03-06.md. -/
theorem anc_3_2 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ →
      (∀ᵐ h ∂μ, ∀ c : ℝ, qArea γ h {z | z.re = c} = 0) ∧
      ∀ z₀ : ℂ, ∀ᵐ h ∂μ, ∀ r : ℝ, qArea γ h (Metric.sphere z₀ r) = 0) ∧
    ∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) → IsGaussField U (bulkKer g) μ → LocGFF U μ →
      ∀ K ⊆ points U, IsCompact K → ∀ p : ℝ, 0 < p → ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 r₀,
        ∫⁻ h, qArea γ h (Metric.ball z r) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D)) := by
  sorry

end MoT.Anc
