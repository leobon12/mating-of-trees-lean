import MoT.S24N5AH
import MoT.S24N5AI

/-!
# 24.N5a, part J: the law before the limit in the coordinates `(x,l)`

`mass_Dn`: the integral of `Dn` over the reference space is `U`. `full`: under the tilted record potential the data `(X, Y/R)`, `T/R²`, window have the
density `Fn R` with respect to `dx dl ⊗ Mt` on `x > 0`, `l > 1`, up to a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sk24
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.S02C10B MoT.Pf.S02_C3 MoT.Pf.S02_C2i MoT.Pf.S02_C0

lemma mass_Dn {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) {u v : ℝ≥0} (hu : 0 < u) (huv : u < v) {z : ℂ} (hz : z ∈ Lev.sector (angle ρ)) :
    ∫⁻ m, Dn (angle ρ) u v m z ∂Mt (angle ρ) u v = ENNReal.ofReal (potDens (expo ρ) z) := by
  have hθ := angle_mem hρ
  have hm : Measurable fun m : ℝ≥0 × PathC => Dn (angle ρ) u v m z := (measurable_Dn _ u v).comp measurable_prodMk_right
  have he : Measurable fun t : ℝ => ENNReal.ofReal (entrance (expo ρ) t z) :=
    ((S24N17.measurable_entrance₂ (expo ρ)).comp measurable_prodMk_right).ennreal_ofReal
  have he' : Measurable fun t : ℝ≥0 => ENNReal.ofReal (entrance (expo ρ) t z) := he.comp measurable_coe_nnreal_real
  have e1 : ∀ t ∈ Iic v, Dn (angle ρ) u v (t, 0) z = ENNReal.ofReal (entrance (expo ρ) t z) := fun t ht => by
    rw [Dn, ite_eq_right (not_lt.2 (show t ≤ v from ht))]; rfl
  have e2 : ∀ t ∈ Ioi v, ∫⁻ w, Dn (angle ρ) u v (t, w) z ∂pathM (angle ρ) u (v - u) = ENNReal.ofReal (entrance (expo ρ) t z) := fun t ht => by
    have hg : Measurable fun y => ENNReal.ofReal (coneKernel (angle ρ) ((t - v : ℝ≥0) : ℝ) y z) :=
      ((measurable_ker (angle ρ) ((t - v : ℝ≥0) : ℝ)).comp measurable_prodMk_right).ennreal_ofReal
    have a1 : ∀ w : PathC, Dn (angle ρ) u v (t, w) z = ENNReal.ofReal (coneKernel (angle ρ) ((t - v : ℝ≥0) : ℝ) (w (v - u)) z) := fun w => by
      rw [Dn, ite_eq_left (show v < t from ht), NNReal.coe_sub (le_of_lt ht)]
    simp only [a1]
    refine (lintegral_pathM hθ u (v - u) (hg.comp (measurable_evalC (v - u)))).symm.trans ((end_dens hθ hu (tsub_pos_of_lt huv) hg).trans ?_)
    rw [add_tsub_cancel_of_le huv.le]
    refine (lint_semigroup hθ (NNReal.coe_pos.2 (hu.trans huv)) (NNReal.coe_pos.2 (tsub_pos_of_lt ht)) hz).trans ?_
    rw [NNReal.coe_sub (le_of_lt ht), add_sub_cancel]; rfl
  rw [lint_Mt _ hu hθ hm, setLIntegral_congr_fun measurableSet_Iic e1, setLIntegral_congr_fun measurableSet_Ioi e2, ← compl_Iic,
    lintegral_add_compl _ measurableSet_Iic, Pf.S02_B3.lintegral_leb he', ← Pf.S02_Entr.lintegral_entrance hρ hz]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [Real.coe_toNNReal t (le_of_lt ht)]

/-- The density before the limit in the coordinates `x = X`, `l = Y/R`. -/
def Fn (σ ρ : ℝ) (u v R : ℝ≥0) (q : (ℝ × ℝ) × (ℝ≥0 × PathC)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-q.1.1) * q.1.2) * (ENNReal.ofReal (R : ℝ) * Dn (angle ρ) u v q.2 (whiten σ ρ (q.1.1 / R, q.1.2)))

lemma measurable_Fn (σ ρ : ℝ) (u v R : ℝ≥0) : Measurable (Fn σ ρ u v R) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × (ℝ≥0 × PathC) => (q.2, whiten σ ρ (q.1.1 / R, q.1.2)) :=
    measurable_snd.prodMk ((continuous_whiten σ ρ).measurable.comp ((measurable_fst.fst.div_const _).prodMk measurable_fst.snd))
  exact (((Real.measurable_exp.comp measurable_fst.fst.neg).mul measurable_fst.snd).ennreal_ofReal).mul
    (((measurable_Dn (angle ρ) u v).comp h1).const_mul _)

lemma measurable_tilt (R : ℝ) : Measurable (tilt R) := by
  unfold tilt
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

/-- The region `x > 0`, `l > 1`. -/
abbrev Qr : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 1

/-- The reference measure. -/
def Mref (θ : ℝ) (u v : ℝ≥0) : Measure ((ℝ × ℝ) × (ℝ≥0 × PathC)) := (volume.restrict Qr).prod (Mt θ u v)

lemma sFinite_Mt {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {u : ℝ≥0} (hu : 0 < u) (v : ℝ≥0) : SFinite (Mt θ u v) := by
  have := isFinite_pathM hθ hu (v - u)
  unfold Mt; infer_instance

section Pot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {E : Ω → Set ℝ≥0} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {C : ℝ≥0} {u v R : ℝ≥0}

/-- The data before the limit: `(X, Y/R)`, the time `T/R²`, the window. -/
def preD (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (u v R : ℝ≥0) (q : Ω × ℝ≥0) : (ℝ × ℝ) × (ℝ≥0 × PathC) :=
  ((bankX Z q, bankY Z q / R), (q.2 / R ^ 2, lastW u v (scaledPath σ ρ Z R q) (q.2 / R ^ 2)))

/-- **The law before the limit** in the coordinates `(x,l)`. -/
theorem full (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hℓ : IsLocalTime 𝓕 E Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    (hC : 0 < C) (h3 : HasN3 P σ ρ Z ℓ C) (hu : 0 < u) (huv : u < v) (hR : 0 < R) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ Ψ : (ℝ × ℝ) × (ℝ≥0 × PathC) → ℝ≥0∞, Measurable Ψ →
      ∫⁻ q, tilt R (Z q.2 q.1) * Ψ (preD σ ρ Z u v R q) ∂recPot P ℓ = K * ∫⁻ q, Fn σ ρ u v R q * Ψ q ∂Mref (angle ρ) u v := by
  have hθ := angle_mem hρ
  have hR' : (0 : ℝ) < R := hR
  have := sFinite_Mt hθ hu v
  obtain ⟨c, hc0, hct, hc⟩ := lint_whiten hσ hρ hR'
  have hK0 : Kc (expo ρ) R ≠ 0 := by
    unfold Kc
    refine mul_ne_zero (ENNReal.coe_ne_zero.2 (by positivity)) (mul_ne_zero ?_ ?_) <;>
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hKt : Kc (expo ρ) R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine ⟨C * (Kc (expo ρ) R * c), mul_ne_zero (ENNReal.coe_ne_zero.2 hC.ne') (mul_ne_zero hK0 hc0),
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hKt hct), fun Ψ hΨ => ?_⟩
  have hun := measurable_unwhiten σ ρ
  set F : ℂ × (ℝ≥0 × PathC) → ℝ≥0∞ := fun x => tilt R (-(R * (unwhiten σ ρ x.1).1), -(R * (unwhiten σ ρ x.1).2)) *
    Ψ ((R * (unwhiten σ ρ x.1).1, (unwhiten σ ρ x.1).2), x.2) with hF
  have hFm : Measurable F := by
    have h1 := (hun.comp (measurable_fst : Measurable fun x : ℂ × (ℝ≥0 × PathC) => x.1)).fst
    have h2 := (hun.comp (measurable_fst : Measurable fun x : ℂ × (ℝ≥0 × PathC) => x.1)).snd
    exact ((measurable_tilt R).comp ((h1.const_mul _).neg.prodMk (h2.const_mul _).neg)).mul (hΨ.comp (((h1.const_mul _).prodMk h2).prodMk measurable_snd))
  have h := prelim hρ hℓ hZ h𝓕 h3 hu huv hR hFm
  have h0 : MeasurableSet {q : Ω × ℝ≥0 | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have e1 : ∫⁻ q, tilt R (Z q.2 q.1) * Ψ (preD σ ρ Z u v R q) ∂recPot P ℓ =
      ∫⁻ q in {q : Ω × ℝ≥0 | 0 < q.2}, F (whiten σ ρ (-Z q.2 q.1) / (R : ℝ), (q.2 / R ^ 2, lastW u v (scaledPath σ ρ Z R q) (q.2 / R ^ 2))) ∂recPot P ℓ := by
    rw [← lintegral_indicator h0]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good hℓ hZ] with q hq
    by_cases ht : 0 < q.2
    · rw [indicator_of_mem (show q ∈ {q : Ω × ℝ≥0 | 0 < q.2} from ht), hF]
      have a1 : whiten σ ρ (-Z q.2 q.1) / (R : ℝ) = whiten σ ρ (-(Z q.2 q.1).1 / R, -(Z q.2 q.1).2 / R) := by
        have := (whitenL σ ρ).map_smul (R : ℝ)⁻¹ (-Z q.2 q.1)
        change whiten σ ρ ((R : ℝ)⁻¹ • -Z q.2 q.1) = (R : ℝ)⁻¹ • whiten σ ρ (-Z q.2 q.1) at this
        rw [Complex.real_smul, Complex.ofReal_inv] at this
        rw [div_eq_inv_mul, ← this]
        refine congrArg _ (Prod.ext ?_ ?_)
        · exact inv_mul_eq_div _ _
        · exact inv_mul_eq_div _ _
      simp only
      rw [a1, unwhiten_whiten hσ hρ]
      simp only
      rw [mul_div_cancel₀ _ hR'.ne', mul_div_cancel₀ _ hR'.ne', neg_neg, neg_neg]
      rfl
    · have ht0 : q.2 = 0 := le_antisymm (not_lt.1 ht) zero_le
      rw [indicator_of_notMem (show q ∉ {q : Ω × ℝ≥0 | 0 < q.2} from ht), ht0, hq.2, tilt, ite_eq_right (by simp), zero_mul]
  rw [e1, h, mul_assoc, mul_assoc]
  refine congrArg _ (congrArg _ ?_)
  have hFnΨ : Measurable fun q => Fn σ ρ u v R q * Ψ q := (measurable_Fn σ ρ u v R).mul hΨ
  rw [Mref, lintegral_prod_symm _ hFnΨ.aemeasurable, ← lintegral_const_mul' _ _ hct]
  refine lintegral_congr fun m => ?_
  have hg : Measurable fun z => Dn (angle ρ) u v m z * F (z, m) := ((measurable_Dn _ u v).comp measurable_prodMk_left).mul (hFm.comp measurable_prodMk_right)
  rw [hc _ hg]
  refine congrArg _ ?_
  have hQ : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hQ1 : MeasurableSet Qr := measurableSet_Ioi.prod measurableSet_Ioi
  rw [← lintegral_indicator hQ, ← lintegral_indicator hQ1]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, hF]
    simp only
    rw [unwhiten_whiten hσ hρ]
    simp only
    rw [mul_div_cancel₀ _ hR'.ne', tilt]
    simp only [neg_neg]
    by_cases hl : 1 < x.2
    · rw [ite_eq_left (by nlinarith : (R : ℝ) < R * x.2), indicator_of_mem (show x ∈ Qr from ⟨hx.1, hl⟩), Fn]
      simp only
      rw [show Real.exp (-x.1) * (R * x.2) = Real.exp (-x.1) * x.2 * R by ring, ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (le_of_lt hx.2))]
      ring
    · rw [ite_eq_right (by nlinarith : ¬ (R : ℝ) < R * x.2), zero_mul, mul_zero, indicator_of_notMem fun h => hl h.2]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx ⟨h.1, lt_trans one_pos (show 1 < x.2 from h.2)⟩]

end Pot

end MoT.S24N5A
