import MoT.S33M2A
import MoT.Pf.S27_F3j

/-!
# 33.M2, part F: a fixed depth is not touched before its passage

`Lc z y`: the passages of the depths below `y` tend to the passage of `y`. For the stable process and a fixed `y > 0` this holds almost
surely, as the Laplace transform of `τ_y` is continuous in `y` (27.F3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

/-- The passage time is left continuous at the depth `y`. -/
def Lc (z : ℝ≥0 → ℝ) (y : ℝ) : Prop := (LT z y : ℝ≥0∞) ≤ ⨆ m : ℕ, (LT z (y - 1 / (m + 1)) : ℝ≥0∞)

theorem measurableSet_Lc : MeasurableSet {q : (ℝ≥0 → ℝ) × ℝ | Lc q.1 q.2} := by
  refine measurableSet_le (measurable_LT.coe_nnreal_ennreal) (Measurable.iSup fun m => ?_)
  exact (measurable_LT.comp (measurable_fst.prodMk (measurable_snd.sub_const _))).coe_nnreal_ennreal

/-- Before the passage of the depth `y` the path stays away from it. -/
theorem Lc.low {z : ℝ≥0 → ℝ} (hz : IsCadlag z) {y : ℝ} (h : Lc z y) {t : ℝ≥0} (ht : t < lineTime z y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ≤ t, -y + δ ≤ z s := by
  rw [← LT_eq hz] at ht
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 ((ENNReal.coe_lt_coe.2 ht).trans_le h)
  rw [ENNReal.coe_lt_coe, LT_eq hz] at hm
  refine ⟨1 / (m + 1), by positivity, fun s hs => ?_⟩
  by_contra hlt
  have : s ∈ {t | z t < -(y - 1 / ((m : ℝ) + 1))} := by
    show z s < _
    linarith [not_le.1 hlt]
  exact absurd (csInf_le (OrderBot.bddBelow _) this) (not_le.2 (hs.trans_lt hm))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

theorem ae_Lc (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {y : ℝ} (hy : 0 < y) : ∀ᵐ ω ∂P, Lc (path X ω) y := by
  have hS := MoT.Pf.S27_F3.f3_lineTime_subordinator hp hX
  set T : ℝ≥0 → Ω → ℝ := fun v ω => (lineTime (path X ω) v : ℝ) with hT
  set f : ℝ≥0 → Ω → ℝ := fun v ω => Real.exp (-T v ω) with hf
  have hfm : ∀ v, AEStronglyMeasurable (f v) P := fun v => (Real.measurable_exp.comp_aemeasurable (hS.meas v).neg).aestronglyMeasurable
  have hfi : ∀ v, Integrable (f v) P := fun v => by
    refine Integrable.of_bound (hfm v) 1 (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (NNReal.coe_nonneg _))
  have hfv : ∀ v, ∫ ω, f v ω ∂P = Real.exp (-v) := fun v => by
    have := hS.laplace v 1 zero_le_one
    simpa [hf] using this
  set y' : ℝ≥0 := y.toNNReal with hy'
  have hye : (y' : ℝ) = y := Real.coe_toNNReal _ hy.le
  let q : ℕ → ℝ≥0 := fun m => (y - 1 / ((m : ℝ) + 1)).toNNReal
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hy
  have hmp : ∀ m, m₀ ≤ m → (0 : ℝ) ≤ y - 1 / (m + 1) := fun m hm => by
    have : (1 : ℝ) / (m + 1) ≤ 1 / (m₀ + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    linarith
  have hqe : ∀ m, m₀ ≤ m → (q m : ℝ) = y - 1 / (m + 1) := fun m hm => Real.coe_toNNReal _ (hmp m hm)
  -- the exceptional set
  have hbad : ∀ k : ℕ, P {ω | ∀ m, m₀ ≤ m → (1 : ℝ) / (k + 1) ≤ |f (q m) ω - f y' ω|} = 0 := by
    intro k
    have hle : ∀ m, m₀ ≤ m → P.real {ω | ∀ m, m₀ ≤ m → (1 : ℝ) / (k + 1) ≤ |f (q m) ω - f y' ω|} ≤
        (k + 1) * (Real.exp (-(y - 1 / (m + 1))) - Real.exp (-y)) := by
      intro m hm
      have hmono : ∀ᵐ ω ∂P, |f (q m) ω - f y' ω| = f (q m) ω - f y' ω := by
        filter_upwards [hS.mono] with ω h
        refine abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg (h ?_))))
        rw [← NNReal.coe_le_coe, hye, hqe m hm]
        have : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
        linarith
      have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => |f (q m) ω - f y' ω|) (.of_forall fun ω => abs_nonneg _)
        ((hfi _).sub (hfi _)).abs (1 / ((k : ℝ) + 1))
      rw [integral_congr_ae hmono, integral_sub (hfi _) (hfi _), hfv, hfv, hye, hqe m hm] at h1
      have h2 : P.real {ω | ∀ m, m₀ ≤ m → (1 : ℝ) / (k + 1) ≤ |f (q m) ω - f y' ω|} ≤
          P.real {ω | (1 : ℝ) / (k + 1) ≤ |f (q m) ω - f y' ω|} := measureReal_mono fun ω hω => hω m hm
      have hk : (0 : ℝ) < k + 1 := by positivity
      rw [one_div, inv_mul_le_iff₀ hk] at h1
      exact h2.trans (by simpa only [one_div] using h1)
    have hlim : Tendsto (fun m : ℕ => ((k : ℝ) + 1) * (Real.exp (-(y - 1 / (m + 1))) - Real.exp (-y))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun m : ℕ => ((k : ℝ) + 1) * (Real.exp (-(y - 1 / (m + 1))) - Real.exp (-y))) atTop
          (𝓝 ((k + 1) * (Real.exp (-(y - 0)) - Real.exp (-y)))) :=
        (((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub h1).neg).sub_const _).const_mul _
      simpa using h2
    have h3 : P.real {ω | ∀ m, m₀ ≤ m → (1 : ℝ) / (k + 1) ≤ |f (q m) ω - f y' ω|} ≤ 0 :=
      ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop m₀] with m hm using hle m hm)
    exact (measureReal_eq_zero_iff).1 (le_antisymm h3 measureReal_nonneg)
  filter_upwards [ae_all_iff.2 fun k => compl_mem_ae_iff.2 (hbad k), hX.cadlag] with ω h hc
  by_contra hL
  obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hL)
  rw [ENNReal.coe_lt_coe, LT_eq hc] at hc2
  have hpos : 0 < Real.exp (-(c : ℝ)) - Real.exp (-(lineTime (path X ω) y : ℝ)) :=
    sub_pos.2 (Real.exp_lt_exp.2 (neg_lt_neg (NNReal.coe_lt_coe.2 hc2)))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  refine h k fun m hm => ?_
  have h1 : LT (path X ω) (y - 1 / (m + 1)) ≤ c :=
    ENNReal.coe_le_coe.1 ((le_iSup (fun m : ℕ => (LT (path X ω) (y - 1 / (m + 1)) : ℝ≥0∞)) m).trans hc1.le)
  rw [LT_eq hc] at h1
  have h2 : Real.exp (-(c : ℝ)) ≤ f (q m) ω := by
    refine Real.exp_le_exp.2 (neg_le_neg (NNReal.coe_le_coe.2 ?_))
    rw [hqe m hm]; exact h1
  have h3 : f y' ω = Real.exp (-(lineTime (path X ω) y : ℝ)) := by simp only [hf, hT, hye]
  rw [h3]
  exact (hk.le.trans (sub_le_sub_right h2 _)).trans (le_abs_self _)

end MoT.S33M2
