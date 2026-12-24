import MoT.SfcInverse
import MoT.SrfGroup

/-!
# 23.T9 (statement, no proof)

23.T9: the two-sided pair determines field and curve on the cone up to rotation, in the chart of
`coneField` (part (i)), and after the dilation which gives `η [-1, 1]` capacity one (part (ii)).

Reading: `docs/reading/section-23.md`, T9. Text: Theorem 23.3, first part.

Already typed and not repeated: `item1_11` (`drafts/MoT/SfcItems.lean`) and the first two clauses of
`thm23_3` (`drafts/MoT/SfcInverse.lean`). There the function may depend on the probability space and the
angle of rotation is only said to exist. Here one Borel function serves every coupling, and the rotation is
the one of the node: `u = conj η(1) / |η(1)|`, which turns `η(1)` to the positive axis; so the turned pair
is itself determined by `Z`. The first test below gives back the first clause of `thm23_3`.

The words are `Coupled`, `quantumCurve`, `lengthPair`, `similar`, `HasCap` of `drafts/MoT`; no new word.
`similar γ u (h, η)` is `(h (u⁻¹ ·) + Q log |u⁻¹|, u η)`, and the logarithm is zero for `|u| = 1`. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open IGBlueprint MoT MoT.Sfc

namespace MoT.Sec23

/-- Part (i): the pair turned so that `η(1) > 0` is one Borel function of the pair of lengths. -/
theorem t23_9 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, (η x).η 1 ≠ 0 ∧
          similar γ ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ)) (h x, η x) = Φ (Z x) := by
  sorry

/-- Part (ii): the same after the dilation which gives `η [-1, 1]` capacity one. -/
theorem t23_9_cap (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, ∃ r : ℝ, HasCap ((η x).interval (-1) 1) r ∧
          similar γ (((r⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ))) (h x, η x) =
            Φ (Z x) := by
  sorry

/-! ### Test: part (i) gives the first clause of `thm23_3` -/

private theorem similar_similar (γ : ℝ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (p : PlaneField × Contour) :
    similar γ a (similar γ b p) = similar γ (b * a) p := by
  refine Prod.ext ?_ ?_
  · show chg γ ⊤ (mulChart a⁻¹) (chg γ ⊤ (mulChart b⁻¹) p.1) = chg γ ⊤ (mulChart (b * a)⁻¹) p.1
    rw [chg_comp γ (conf_mul_plane (inv_ne_zero hb)) (conf_mul_plane (inv_ne_zero ha))]
    congr 1
    funext z
    show b⁻¹ * (a⁻¹ * z) = (b * a)⁻¹ * z
    rw [mul_inv, mul_assoc]
  · show dilate a (dilate b p.2) = dilate (b * a) p.2
    simp [dilate, mul_assoc, mul_comm]

private theorem similar_one (γ : ℝ) (p : PlaneField × Contour) : similar γ 1 p = p := by
  refine Prod.ext ?_ ?_
  · show chg γ ⊤ (fun z => (1 : ℂ)⁻¹ * z) p.1 = p.1
    have : (fun z : ℂ => (1 : ℂ)⁻¹ * z) = id := by funext z; simp
    rw [this, chg_id]
  · show dilate 1 p.2 = p.2
    simp [dilate]

example (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    ∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (Z x)) := by
  intro η Z
  obtain ⟨Φ, hΦ, H⟩ := t23_9 γ hγ
  refine ⟨Φ, hΦ, (H P h ξ hC).mono fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hx
  set u : ℂ := (starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ) with hu
  have hn : ‖u‖ = 1 := by
    rw [hu, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h1)]
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have hc : cis u⁻¹.arg = u⁻¹ := by
    have := Complex.norm_mul_exp_arg_mul_I u⁻¹
    rw [norm_inv, hn, inv_one, Complex.ofReal_one, one_mul] at this
    simpa [cis] using this
  refine ⟨u⁻¹.arg, ?_⟩
  rw [hc, ← (show similar γ u (h x, η x) = Φ (Z x) from h2), similar_similar γ (inv_ne_zero h0) h0,
    mul_inv_cancel₀ h0, similar_one]

end MoT.Sec23
