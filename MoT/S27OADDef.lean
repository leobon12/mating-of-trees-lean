import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.S53Dual
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.ForBase

/-! # Definitions and lemmas for `S27OAD` -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint MeasureTheory
open scoped NNReal ENNReal Classical
open QuantumZipper.CA (realMobius)

namespace MoT.S27OA

open MoT.For

/-- The points `(n + 1) i`. -/
def high (n : ℕ) : ℂ := ((n : ℂ) + 1) * Complex.I

theorem high_mem (n : ℕ) : high n ∈ points hWin := by
  show (0 : ℝ) < (((n : ℂ) + 1) * Complex.I).im
  simp; positivity

theorem high_cobounded : Tendsto high atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have e : (fun n : ℕ => ‖high n‖) = fun n : ℕ => (n : ℝ) + 1 := funext fun n => by
    rw [high, norm_mul, Complex.norm_I, mul_one]
    exact_mod_cast Complex.norm_natCast (n + 1)
  rw [e]
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem high_pole : Tendsto (fun n => pt (high n)) atTop (𝓝 pole) := by
  have h3 : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap
  exact h3.comp high_cobounded

theorem affine_of_tendsto {f : ℂ → ℂ} (hf : ConfOnto f hWin hWin) (h : Tendsto (fun n => pt (f (high n))) atTop (𝓝 pole)) :
    ∃ a b : ℝ, 0 < a ∧ EqOn f (affChart a b) (points hWin) := by
  obtain ⟨p, q, r, s, hdet, hE⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hf.1 hf.2
  have hr : r = 0 := by
    by_contra hr
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    have h5 : Tendsto (fun n : ℕ => realMobius p q r s (high n)) atTop (𝓝 ((p : ℂ) / r)) := by
      have h6 := tendsto_inv₀_cobounded.comp high_cobounded
      have h7 : Tendsto (fun n : ℕ => ((p : ℂ) + q * (high n)⁻¹) / (r + s * (high n)⁻¹)) atTop (𝓝 (((p : ℂ) + q * 0) / (r + s * 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul h6)).div (tendsto_const_nhds.add (tendsto_const_nhds.mul h6)) (by simpa using hrc)
      rw [mul_zero, add_zero, mul_zero, add_zero] at h7
      refine h7.congr fun n => ?_
      have hw : high n ≠ 0 := fun h0 => by
        have h9 : (0 : ℝ) < (high n).im := high_mem n
        rw [h0] at h9
        exact lt_irrefl (0 : ℝ) h9
      unfold realMobius
      generalize high n = w at hw ⊢
      rw [← mul_div_mul_right _ _ hw, add_mul, add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hw, mul_one, mul_one]
    have h8 : Tendsto (fun n : ℕ => pt (realMobius p q r s (high n))) atTop (𝓝 (pt ((p : ℂ) / r))) :=
      (OnePoint.continuous_coe.tendsto _).comp h5
    exact OnePoint.infty_ne_coe _ (tendsto_nhds_unique h (h8.congr fun n => by rw [hE (high_mem n)]))
  subst hr
  have hs : s ≠ 0 := by rintro rfl; simp at hdet
  refine ⟨p / s, q / s, ?_, fun z hz => ?_⟩
  · have : 0 < p * s := by simpa using hdet
    exact div_pos_iff.2 (mul_pos_iff.1 this)
  · rw [hE hz]
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
    simp only [realMobius, affChart]
    push_cast
    rw [zero_mul, zero_add]
    field_simp

end MoT.S27OA
