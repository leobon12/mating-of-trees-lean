import MoT.Num.N24_10Modulus

/-!
# 24.10: no thin intervals when the ends merge, and tightness of the tagged curves

`paper/proof.tex`, lines 12564 to 12696 (label `l:coalesce`). The proof is not the one of the text: 24.7 to 24.9 are not used.

First assertion (`n24_10_thin`): if the two ends are far apart, compactness of the charts and of the time gives the bound. If they are near to each other, the branch of
the filling towards the centre is cut at a short time at which its two marks are far apart; the rest is again a filling, and a thin interval survives
the cut. The bound holds for all pairs of ends, not only near `o`.

Second assertion (`n24_10_tight`): the first one, for all scales at once, says that a large step of the tagged curve covers one of finitely many small disks. By 24.6 their
areas are at least a constant times `R²`, and the time is the area, so a large step takes time. This gives the modulus of continuity, the total area gives the
duration, and the theorem of Arzelà and Ascoli the compact set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib BoundedContinuousFunction
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open N24_10
open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk24t MoT.Sk26 MoT.Sk26t

set_option linter.unusedVariables false in -- `ho` is not used in the proof
/-- **24.10, first assertion.** `K = 16/γ² ∈ (4, 8)`, `o` a point of the unit circle, `δ > 0`. There is a neighbourhood of `o` (its size `η` depends on `δ` only) so that the probability that the
unweighted filling from `a` to `b` has a closed interval image of diameter at least `δ` without a disk of radius `r` tends to `0` as `r ↓ 0`, uniformly for all distinct ends `a`, `b` in the
neighbourhood. -/
theorem n24_10_thin (K : ℝ) (hK : K ∈ Ioo (4 : ℝ) 8) (o : ℂ) (ho : ‖o‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ E : DiskHost, E.Valid → ‖E.a - o‖ < η → ‖E.b - o‖ < η →
      (Word.bare.field K) {g | ThinInterval (E.fill K g) δ r} ≤ ε := by
  -- the bound holds for all pairs of ends, so any `η` will do
  refine ⟨1, one_pos, fun _ hε => ?_⟩
  obtain ⟨r₀, h0, h⟩ := thin_all hK hδ hε
  exact ⟨r₀, h0, fun r hr E hE _ _ => (measure_mono fun g hg => thin_mono le_rfl hr.2.le hg).trans (h E hE)⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- **24.10, second assertion: the tagged curves are tight.** `2 < γ² < 4`; `P°( · | Y > R)` is `expLaw P m Z R` with the local time `m` of the simultaneous minima, as in 24.6 and in Section 26.
For every chart function `H` of 24.6 and every `ε > 0` there is a compact set of pairs (curve, duration) which has, for all large `R`, all but `ε` of the mass; and almost every experiment has its curve. -/
theorem n24_10_tight (γ σ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (ℓ m : ℝ≥0 → Ω → ℝ≥0) (hS : Sample γ σ P h ξ ℓ)
    (hm : MinClock γ P (futZ γ h ξ) m) (H : HField → ℝ) (hH : DiskChart γ H) :
    let IsC := IsTaggedCurve γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) H
    (∀ R : ℝ, 0 < R → ∀ᵐ q ∂Sk26.expLaw P m (futZ γ h ξ) R, ∃! y : C(ℝ≥0, ℂ) × ℝ, IsC R q y.1 y.2) ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set (C(ℝ≥0, ℂ) × ℝ), IsCompact S ∧ ∃ R₀ : ℝ, ∀ R ≥ R₀,
      Sk26.expLaw P m (futZ γ h ξ) R {q | ∃ y : C(ℝ≥0, ℂ) × ℝ, IsC R q y.1 y.2 ∧ y ∉ S} ≤ ε := by
  intro IsC
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have hK : dual (γ ^ 2) ∈ Ioo (4 : ℝ) 8 := Sk25.narrow_bigK hγ
  obtain ⟨Q, X, S, hT⟩ := exists_tagged hγ hS hm
  have hae : ∀ R, Sk26.expLaw P m (futZ γ h ξ) R {q | ¬ Tagged γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) q (X q)} = 0 := fun R => by
    obtain ⟨C, -, hC⟩ := S.low R
    have := hC R le_rfl {q | ¬ Tagged γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) q (X q)}
    rw [ae_iff.1 hT, mul_zero] at this
    exact le_antisymm this zero_le
  refine ⟨fun R hR => (ae_iff.2 (hae R)).mono fun q T => curve_unique T hR, fun ε hε => ?_⟩
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨e, he, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε2.ne' ℕ
  have hmod := fun n : ℕ => mod_ev (h := h) (η := fun x => quantumCurve γ (h x) (ξ x)) (m := m) (Z := futZ γ h ξ) hγ S hK hH
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) (he n)
  choose κ hκ hκe using hmod
  obtain ⟨D, hD⟩ := dur_ev (h := h) (η := fun x => quantumCurve γ (h x) (ξ x)) (m := m) (Z := futZ γ h ξ) hγ S hH hε2
  refine ⟨Mod κ ×ˢ Icc 0 D, (isCompact_Mod hκ).prod isCompact_Icc, 1, fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hsub : {q | ∃ y : C(ℝ≥0, ℂ) × ℝ, IsC R q y.1 y.2 ∧ y ∉ Mod κ ×ˢ Icc 0 D} ⊆
      {q | ¬ Tagged γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) q (X q)} ∪
      ({q | Tagged γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) q (X q) ∧ ∃ (c : C(ℝ≥0, ℂ)) (d : ℝ), IsC R q c d ∧ D < d} ∪
      ⋃ n : ℕ, {q | Tagged γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) q (X q) ∧ ∃ (c : C(ℝ≥0, ℂ)) (d : ℝ), IsC R q c d ∧
        ¬ ∀ u v : ℝ≥0, dist u v ≤ κ n → dist (c u) (c v) ≤ 1 / ((n : ℝ) + 1)}) := by
    rintro q ⟨⟨c, d⟩, hc, hy⟩
    by_cases T : Tagged γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) q (X q)
    · refine Or.inr ?_
      by_contra hn
      simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
      obtain ⟨h1, h2⟩ := hn
      obtain ⟨a1, a2, -⟩ := dur_eq hγ' T hR0 hc
      refine hy ⟨⟨a1, fun n => ?_⟩, a2, not_lt.1 fun h3 => h1 ⟨T, c, d, hc, h3⟩⟩
      by_contra h3
      exact h2 n ⟨T, c, d, hc, h3⟩
    · exact Or.inl T
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hae R, zero_add]
  refine (measure_union_le _ _).trans ((add_le_add (hD R hR) ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun n => hκe n R hR).trans hsum.le))).trans ?_)
  rw [ENNReal.add_halves]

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
