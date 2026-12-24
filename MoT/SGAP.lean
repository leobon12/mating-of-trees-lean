import MoT.S32L5A
import MoT.Pf.S27_F1e

/-!
# Two general facts without owner: the easy parts

* `isAsymStable_of_isPosStable`: the direction of `SGAP.isAsymStable_iff` from the Laplace exponent, which all users need.

The whole equivalence `SGAP.isAsymStable_iff` is in `MoT.SGAPC`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.SGAP

open MoT.Lev

open scoped Classical in
/-- **The gaps are exactly the intervals `(T_{v-}, T_v)`**, and the label of the gap `(a,b)` is `ℓ_b`. -/
theorem isGap_iff : ∀ {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) (a b : ℝ≥0),
    IsGap F a b ↔ ℓ b ∈ gapLabels ℓ ∧ a = invL ℓ (ℓ b) ∧ b = invR ℓ (ℓ b) := fun h h0 a b => S32L5.gap_iff h h0 a b

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **From the Laplace exponent `c q^p` to the words of the paper**: scaling, only upward jumps, not zero. -/
theorem isAsymStable_of_isPosStable {p c : ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c) {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsPosStable p c X P) : IsAsymStable p X P where
  toIsLevy := hX.toIsLevy
  scale t ht := by
    have hp0 : p ≠ 0 := by linarith [hp.1]
    have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
    have hr : (0 : ℝ) < (t : ℝ) ^ (-1 / p) := Real.rpow_pos_of_pos ht' _
    have e : ∀ l : ℝ, (fun ω => Real.exp (-l * ((t : ℝ) ^ (-1 / p) * X t ω))) =
        fun ω => Real.exp (-(l * (t : ℝ) ^ (-1 / p)) * X t ω) := fun l => by funext ω; congr 1; ring
    refine Pf.S27_F1.identDistrib_of_laplace ((hX.meas t).const_mul _) (hX.meas 1) (fun l hl => ?_)
      (Pf.S27_F1.integrable_laplace hX 1) fun l hl => ?_
    · rw [e]; exact Pf.S27_F1.integrable_laplace hX t _ (mul_nonneg hl hr.le)
    · rw [e, hX.laplace t _ (mul_nonneg hl hr.le), hX.laplace 1 l hl, Real.mul_rpow hl hr.le, ← Real.rpow_mul ht'.le,
        div_mul_cancel₀ _ hp0, Real.rpow_neg_one, NNReal.coe_one]
      congr 1
      field_simp
  jumps := by
    obtain ⟨N, -, -, hae⟩ := Pf.S27_F1.stable_jumps hX hp hc
    exact hae.mono fun ω h => h.2.1
  nontriv h := by
    have h1 := hX.laplace 1 1 zero_le_one
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (h.mono fun ω hω => by simp [hω])] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, NNReal.coe_one, Real.one_rpow] at h1
    exact hc.ne' (Real.exp_eq_one_iff c |>.1 h1.symm)

end MoT.SGAP
