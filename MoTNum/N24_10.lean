import MoTNum.N24_10Def

/-!
# 24.10: no thin intervals when the ends merge, and tightness of the tagged curves. OPEN

`paper/proof.tex`, lines 12564 to 12696 (label `l:coalesce`). The two assertions `n24_10_thin` and `n24_10_tight`, each with a plan of the proof, and the
whole statement `n24_10`, which is proved from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint BoundedContinuousFunction
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk24t MoT.Sk26 MoT.Sk26t

/-- **24.10, first assertion.** `K = 16/γ² ∈ (4, 8)`, `o` a point of the unit circle, `δ > 0`. There is a neighbourhood of `o` (its size `η` depends on `δ` only) so that the probability that the
unweighted filling from `a` to `b` has a closed interval image of diameter at least `δ` without a disk of radius `r` tends to `0` as `r ↓ 0`, uniformly for all distinct ends `a`, `b` in the
neighbourhood.

TO BE PROVED from 24.9 (about 500 lines): (1) the covering by finitely many pairs of caps off `o`, a thin interval gives a thin record in one of them, 150; (2) the restriction laws near `o` are
absolutely continuous with respect to one of two fixed references with densities bounded in `L²` (Cameron and Martin, `C¹` bounds on the difference of the means), 200; (3) the
rule of 24.9 transports the event, 80; (4) for a fixed reference the probability tends to `0`: compactness of the time and the open-ball property, 70. -/
theorem n24_10_thin (K : ℝ) (hK : K ∈ Ioo (4 : ℝ) 8) (o : ℂ) (ho : ‖o‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ E : DiskHost, E.Valid → ‖E.a - o‖ < η → ‖E.b - o‖ < η →
      (Word.bare.field K) {g | ThinInterval (E.fill K g) δ r} ≤ ε := by
  sorry

variable {Ω : Type} [MeasurableSpace Ω]

/-- **24.10, second assertion: the tagged curves are tight.** `2 < γ² < 4`; `P°( · | Y > R)` is `expLaw P m Z R` with the local time `m` of the simultaneous minima, as in 24.6 and in Section 26.
For every chart function `H` of 24.6 and every `ε > 0` there is a compact set of pairs (curve, duration) which has, for all large `R`, all but `ε` of the mass; and almost every experiment has its curve.

TO BE PROVED. By the text, from `n24_10_thin` and 24.6 (about 450 lines): the curve given the field is the filling of 24.8 in the disk, independent of the
field, 150; the areas of finitely many disks stay away from `0`, 100; modulus of continuity and Arzelà and Ascoli, 200. In the finished library the same is there for the chart of Section 26 (median chart, root at
`∞`) along some sequence of scales: `S26TR11.n26_Tr11a` with `S26TR9.n26_Tr9`. This gives a second way without 24.7 to 24.9: the coupling for a subsequence of any given sequence of scales
(`S26TR9.exists_good` holds for all large `R`; the proofs of `S26TR9D.exists_coupling` and `n26_Tr9` again with `R` chosen in the sequence, 250), tightness from convergence along subsequences, 150, and the
comparison of the two charts, 200. -/
theorem n24_10_tight (γ σ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (ℓ m : ℝ≥0 → Ω → ℝ≥0) (hS : Sample γ σ P h ξ ℓ)
    (hm : MinClock γ P (futZ γ h ξ) m) (H : HField → ℝ) (hH : DiskChart γ H) :
    let IsC := IsTaggedCurve γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) H
    (∀ R : ℝ, 0 < R → ∀ᵐ q ∂Sk26.expLaw P m (futZ γ h ξ) R, ∃! y : C(ℝ≥0, ℂ) × ℝ, IsC R q y.1 y.2) ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set (C(ℝ≥0, ℂ) × ℝ), IsCompact S ∧ ∃ R₀ : ℝ, ∀ R ≥ R₀,
      Sk26.expLaw P m (futZ γ h ξ) R {q | ∃ y : C(ℝ≥0, ℂ) × ℝ, IsC R q y.1 y.2 ∧ y ∉ S} ≤ ε := by
  sorry

/-- **24.10.** Both assertions; `K = 16/γ²`. -/
theorem n24_10 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    (∀ o : ℂ, ‖o‖ = 1 → ∀ δ : ℝ, 0 < δ → ∃ η > 0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ E : DiskHost, E.Valid → ‖E.a - o‖ < η → ‖E.b - o‖ < η →
      (Word.bare.field (Sk25.bigK γ)) {g | ThinInterval (E.fill (Sk25.bigK γ) g) δ r} ≤ ε) ∧
    (∃ H, DiskChart γ H) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (σ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (ℓ m : ℝ≥0 → Ω → ℝ≥0), Sample γ σ P h ξ ℓ →
      MinClock γ P (futZ γ h ξ) m → ∀ H : HField → ℝ, DiskChart γ H →
      let IsC := IsTaggedCurve γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) H
      (∀ R : ℝ, 0 < R → ∀ᵐ q ∂Sk26.expLaw P m (futZ γ h ξ) R, ∃! y : C(ℝ≥0, ℂ) × ℝ, IsC R q y.1 y.2) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set (C(ℝ≥0, ℂ) × ℝ), IsCompact S ∧ ∃ R₀ : ℝ, ∀ R ≥ R₀,
        Sk26.expLaw P m (futZ γ h ξ) R {q | ∃ y : C(ℝ≥0, ℂ) × ℝ, IsC R q y.1 y.2 ∧ y ∉ S} ≤ ε :=
  ⟨fun o ho δ hδ => n24_10_thin _ (Sk25.narrow_bigK hγ) o ho δ hδ, exists_diskChart hγ,
    fun σ P h ξ ℓ m hS hm H hH => n24_10_tight γ σ hγ P h ξ ℓ m hS hm H hH⟩

end MoT.Num
