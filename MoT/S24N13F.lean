import MoT.S24N13C
import MoT.S24N13D

/-!
# 24.N13, part F: from the sampling form to the bands

The whole length off the tag is `W/x₀` times the length for `u = 0` (`off_le`); the moment of `W` (`mom_W`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S24N13

open MoT.Anc MoT.S03A2 MoT.Sk24t

variable {γ : ℝ}

/-- The law of `W`, not normalized. -/
def lawW (l : ℝ) : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun w => ENNReal.ofReal (w ^ (l - 1) * Real.exp (-w))

theorem mom_W {l q : ℝ} (hl : 0 < l) (hq : 0 < q) : ∫⁻ w, ENNReal.ofReal w ^ q ∂lawW l < ⊤ := by
  have m1 : Measurable fun w : ℝ => ENNReal.ofReal (w ^ (l - 1) * Real.exp (-w)) := by fun_prop
  have m2 : Measurable fun w : ℝ => ENNReal.ofReal w ^ q := by fun_prop
  rw [lawW, lintegral_withDensity_eq_lintegral_mul _ m1 m2]
  have h := Real.GammaIntegral_convergent (add_pos hl hq)
  refine lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_)) h.lintegral_lt_top
  have hw : 0 < w := hw
  show ENNReal.ofReal (w ^ (l - 1) * Real.exp (-w)) * ENNReal.ofReal w ^ q = _
  rw [ENNReal.ofReal_rpow_of_pos hw, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show l + q - 1 = (l - 1) + q by ring, Real.rpow_add hw]; ring

/-- The length off the tag, from the lengths of the bands for `u = 0`. -/
theorem off_le (h0 : 0 < γ) {G : HField} {w q : ℝ} (hw : 0 < w) (hx : 0 < x0 γ G) (hx' : x0 γ G < ⊤)
    (hb : bankTotal γ (modFld γ (G, w)) .left = ENNReal.ofReal w) (hq : 0 < q) (hq' : q ≤ 1) :
    qLen γ (modFld γ (G, w)) (Ioi 0 \ nearTag) ^ q ≤ (x0 γ G ^ (-q) * ∑' i : Bool × ℕ, RR γ i.1 i.2 G ^ q) * ENNReal.ofReal w ^ q := by
  set u := 2 / γ * Real.log (w / (x0 γ G).toReal) with hu
  set g := tagFld γ (cDr γ) 1 G 0 with hg
  have hX : 0 < (x0 γ G).toReal := ENNReal.toReal_pos hx.ne' hx'.ne
  have e1 : modFld γ (G, w) = shift g u := tag_shift G u
  have hn : qLen γ (modFld γ (G, w)) ≠ 0 := fun h => by
    rw [bankTotal_eq, h] at hb
    exact (ENNReal.ofReal_pos.2 hw).ne hb
  have e2 : g = shift (modFld γ (G, w)) (-u) := by
    rw [e1, shift_shift, add_neg_cancel]
    ext φ; rw [S03F1.shift_eval, zero_mul, add_zero]
  have H : ∃ ν, Vg E0 (edgeSeq γ g) ν := by
    have h1 := qLen_lim hn
    rw [edgeSeq_half] at h1
    have h2 := S10.limit_shift h1 (-u)
    rw [← e2, ← edgeSeq_half] at h2
    exact ⟨_, h2⟩
  obtain ⟨ν, H⟩ := H
  have e3 : ENNReal.ofReal (Real.exp (γ / 2 * u)) = ENNReal.ofReal w * (x0 γ G)⁻¹ := by
    rw [hu, show γ / 2 * (2 / γ * Real.log (w / (x0 γ G).toReal)) = Real.log (w / (x0 γ G).toReal) by field_simp, Real.exp_log (div_pos hw hX),
      ENNReal.ofReal_div_of_pos hX, ENNReal.ofReal_toReal hx'.ne, div_eq_mul_inv]
  have e4 : qLen γ (modFld γ (G, w)) (Ioi 0 \ nearTag) ≤ ENNReal.ofReal w * (x0 γ G)⁻¹ * ∑' i : Bool × ℕ, RR γ i.1 i.2 G := by
    rw [qLen_off hn T_sub, e1, edge_shift H, e3, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl ((measure_mono T_cover).trans (measure_iUnion_le _))
  refine (ENNReal.rpow_le_rpow e4 hq.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  refine (mul_le_mul' le_rfl (tsum_rpow _ hq hq')).trans (le_of_eq ?_)
  ring

theorem neg_rpow_mul (x : ℝ≥0∞) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : x ^ (-a) * x ^ (-b) = x ^ (-(a + b)) := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [ENNReal.zero_rpow_of_neg (by linarith), ENNReal.zero_rpow_of_neg (by linarith), ENNReal.zero_rpow_of_neg (by linarith), ENNReal.top_mul_top]
  rcases eq_or_ne x ⊤ with rfl | h1
  · rw [ENNReal.top_rpow_of_neg (by linarith), zero_mul, ENNReal.top_rpow_of_neg (by linarith)]
  · rw [← ENNReal.rpow_add _ _ h0 h1]; congr 1; ring

end MoT.S24N13
