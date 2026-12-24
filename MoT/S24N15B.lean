import MoT.S24N15BA
import MoT.S24N15BB

/-!
# 24.N15b, no mass lost: the uniform moment (`36-disklimit.tex` 206-217)

Proof: the length is at most `C e^{b(D+M)} tot(S')` (parts A, B); `tot(S')` has a finite mean under `Q₀`; Hölder with `e^{bqD}` (exponents
close to 1), then with the bias `J`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15B

open MoT.Anc MoT.For MoT.Sk24t

variable {γ : ℝ} {H : HField → ℝ} {Ω : Type} [MeasurableSpace Ω] {Q₀ Q : Measure Ω} {J : Ω → ℝ≥0∞}

instance (d : ℝ) : SFinite (expLaw d) := by unfold expLaw; infer_instance

/-- A product, almost everywhere, in the order of the statement. -/
theorem ae_curry {E : Measure ℝ} [SFinite E] [SFinite Q] {p : Ω × ℝ → Prop} (h : ∀ᵐ x ∂Q.prod E, p x) : ∀ᵐ M ∂E, ∀ᵐ ω ∂Q, p (ω, M) :=
  Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := E) (ν := Q)).quasiMeasurePreserving.ae h)

/-- **Hölder with the bias**: a finite mean under `Q₀` gives each moment of order `r < 1` under `J Q₀`. -/
theorem bias_moment {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hJ : Measurable J) (hb : Q = Q₀.withDensity J) {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z Q₀) :
    ∫⁻ ω, Z ω ^ r ∂Q ≤ (∫⁻ ω, J ω ^ (1 - r)⁻¹ ∂Q₀) ^ (1 - r) * (∫⁻ ω, Z ω ∂Q₀) ^ r := by
  have h1 : 0 < 1 - r := by linarith
  have hpq : (1 - r)⁻¹.HolderConjugate r⁻¹ := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_inv₀ h1).2 (by linarith), by rw [inv_inv, inv_inv]; ring⟩
  rw [hb, lintegral_withDensity_eq_lintegral_mul₀ hJ.aemeasurable (hZ.pow_const r)]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq Q₀ hpq hJ.aemeasurable (hZ.pow_const r)).trans (le_of_eq ?_)
  simp only [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one, one_div, inv_inv]

variable {T : Ω × ℝ → HField × ℝ} {D : Ω → ℝ} {S S' : Ω × ℝ → TwoSided × HField} {δ : Ω → ℂ → ℝ} {farA farL : Ω → ℝ≥0∞}

/-- The length near the tag is at most `C e^{bM} e^{bD} tot(S')`. -/
theorem len_le (hγ : Zip.Range γ) (h : AtMax γ H Q₀ Q J T D S S' δ farA farL) : ∀ᵐ M ∂expLaw (dDr γ), ∀ᵐ ω ∂Q,
    qLen γ (modFld γ (T (ω, M))) nearTag ≤ ENNReal.ofReal (Real.exp (γ / 2 * -(γ / 2 * Real.log low))) *
      (ENNReal.ofReal (Real.exp (γ / 2 * (D ω + M))) * tot γ (S' (ω, M))) := by
  have hγ' := range_mem hγ
  have := h.prob₀
  have := h.prob
  have hac : Q ≪ Q₀ := by rw [h.bias]; exact withDensity_absolutelyContinuous _ _
  have hn := tag_null hγ
  rw [← h.law] at hn
  have hat : ∀ᵐ p ∂Q.prod (expLaw (dDr γ)), qLen γ (modFld γ (T p)) {Real.exp 1} = 0 := by
    have m1 : AEMeasurable (modFld γ) ((Q.prod (expLaw (dDr γ))).map T) := by
      rw [h.law]; unfold IGBlueprint.normalize
      exact (MoT.S24N12.n12 hγ).2.2.1.1.smul_measure _
    exact ae_of_ae_map h.mT.aemeasurable (ae_of_ae_map m1 hn)
  filter_upwards [ae_curry hat, ae_curry h.near', h.stat] with M h1 h2 h3
  have h4 : ∀ᵐ ω ∂Q, Good γ (S' (ω, M)) := hac.ae_le (ae_of_ae_map h3.1 (by rw [h3.2]; exact ae_good hγ'))
  filter_upwards [h1, h2, h4] with ω a1 a2 a3
  obtain ⟨b1, b2⟩ := a3 (D ω + M)
  exact (near_le hγ' b1 a2 a1).trans (mul_le_mul_right b2 _)

/-- **24.N15b**, the uniform moment near the tag. -/
theorem moment (hγ : Zip.Range γ) (h : AtMax γ H Q₀ Q J T D S S' δ farA farL) {q : ℝ} (hq : q ∈ Ioo (lamS γ) 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᵐ M ∂expLaw (dDr γ),
      ∫⁻ ω, qLen γ (modFld γ (T (ω, M))) nearTag ^ q ∂Q ≤ C * ENNReal.ofReal (Real.exp (γ / 2 * q * M)) := by
  have hγ' := range_mem hγ
  have h0 := hγ'.1
  have := h.prob₀
  have := h.prob
  have hac : Q ≪ Q₀ := by rw [h.bias]; exact withDensity_absolutelyContinuous _ _
  have hq0 : 0 < q := lt_trans (div_pos (mul_pos two_pos (drift_pos hγ')) h0) hq.1
  -- the exponents: `p > 1` with `r = q p < 1`
  obtain ⟨r, hr, hr1⟩ := exists_between hq.2
  have hr0 : 0 < r := hq0.trans hr
  have hpq : (r / q).HolderConjugate (Real.conjExponent (r / q)) := Real.HolderConjugate.conjExponent ((one_lt_div hq0).2 hr)
  set p' := Real.conjExponent (r / q) with hp'
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ / 2 * -(γ / 2 * Real.log low))) with hc
  set A : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp (γ / 2 * q * p' * D ω)) ∂Q with hA
  set B : ℝ≥0∞ := (∫⁻ ω, J ω ^ (1 - r)⁻¹ ∂Q₀) ^ (1 - r) * (∫⁻ s, tot γ s ∂fieldSample hWin latH) ^ r with hB
  have hAt : A < ⊤ := h.expo _ (by have := hpq.symm.pos; positivity)
  have hBt : B < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (h.bias_mom _ ?_).ne)
      (ENNReal.rpow_lt_top_of_nonneg hr0.le (mean_tot hγ').ne)
    exact (one_le_inv₀ (by linarith)).2 (by linarith)
  refine ⟨c ^ q * (B ^ (1 / (r / q)) * A ^ (1 / p')), ?_, ?_⟩
  · refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) (ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hpq.pos.le) hBt.ne
    · exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hpq.symm.pos.le) hAt.ne
  filter_upwards [len_le hγ h, h.stat] with M h1 h2
  have mZ : AEMeasurable (fun ω => tot γ (S' (ω, M))) Q₀ := (by rw [h2.2]; exact aem_tot γ : AEMeasurable (tot γ) (Q₀.map fun ω => S' (ω, M))).comp_aemeasurable h2.1
  have mD : Measurable fun ω => ENNReal.ofReal (Real.exp (γ / 2 * q * D ω)) := (h.mD.const_mul _).exp.ennreal_ofReal
  have hZ : ∫⁻ ω, tot γ (S' (ω, M)) ∂Q₀ = ∫⁻ s, tot γ s ∂fieldSample hWin latH := by
    rw [← h2.2, lintegral_map' (by rw [h2.2]; exact aem_tot γ) h2.1]
  have key : ∫⁻ ω, tot γ (S' (ω, M)) ^ q * ENNReal.ofReal (Real.exp (γ / 2 * q * D ω)) ∂Q ≤ B ^ (1 / (r / q)) * A ^ (1 / p') := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq Q hpq ((mZ.mono_ac hac).pow_const q) mD.aemeasurable).trans (mul_le_mul' ?_ (le_of_eq ?_))
    · refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hpq.pos.le)
      simp only [← ENNReal.rpow_mul, mul_div_cancel₀ r hq0.ne']
      rw [hB, ← hZ]
      exact bias_moment hr0 hr1 h.mJ h.bias mZ
    · congr 1
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; ring
  calc _ ≤ ∫⁻ ω, c ^ q * ENNReal.ofReal (Real.exp (γ / 2 * q * M)) * (tot γ (S' (ω, M)) ^ q * ENNReal.ofReal (Real.exp (γ / 2 * q * D ω))) ∂Q := by
        refine lintegral_mono_ae (h1.mono fun ω hω => (ENNReal.rpow_le_rpow hω hq0.le).trans (le_of_eq ?_))
        have e : ENNReal.ofReal (Real.exp (γ / 2 * (D ω + M))) ^ q =
            ENNReal.ofReal (Real.exp (γ / 2 * q * M)) * ENNReal.ofReal (Real.exp (γ / 2 * q * D ω)) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, e]
        ring
    _ = c ^ q * ENNReal.ofReal (Real.exp (γ / 2 * q * M)) * ∫⁻ ω, tot γ (S' (ω, M)) ^ q * ENNReal.ofReal (Real.exp (γ / 2 * q * D ω)) ∂Q :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    _ ≤ c ^ q * ENNReal.ofReal (Real.exp (γ / 2 * q * M)) * (B ^ (1 / (r / q)) * A ^ (1 / p')) := mul_le_mul_right key _
    _ = _ := by ring

end MoT.S24N15B
