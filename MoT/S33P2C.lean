import Mathlib

/-!
# Piece 33.P2, part C: a nondecreasing function as a probability measure which depends measurably on its rational values

For a function `T`, zero on `(-∞,0]`, nondecreasing, right continuous, with limit infinity (`Clk T`), `Phi (T|ℚ)` is the probability measure with the
distribution function `1 - e^{-T}`. It has the null sets of `dT`, and it is a measurable function of the values at the rational points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P2

/-- A clock: nondecreasing, right continuous, zero up to `0`, with limit infinity. -/
structure Clk (T : ℝ → ℝ) : Prop where
  mono : Monotone T
  right : ∀ y, ContinuousWithinAt T (Ici y) y
  zero : ∀ y ≤ 0, T y = 0
  top : Tendsto T atTop atTop

/-- The distribution function at the rational points. -/
def cdfQ (t : ℚ → ℝ) (q : ℚ) : ℝ := 1 - Real.exp (-t q)

theorem measurable_cdfQ : Measurable cdfQ := by unfold cdfQ; fun_prop

/-- The probability measure with the distribution function `1 - e^{-t}`. -/
def Phi (t : ℚ → ℝ) : Measure ℝ := (stieltjesOfMeasurableRat cdfQ measurable_cdfQ t).measure

theorem measurable_Phi : Measurable Phi := measurable_measure_stieltjesOfMeasurableRat measurable_cdfQ

instance (t : ℚ → ℝ) : IsProbabilityMeasure (Phi t) := by unfold Phi; infer_instance

variable {T : ℝ → ℝ}

theorem Clk.cdf_mono (h : Clk T) : Monotone fun y => 1 - Real.exp (-T y) := fun a b hab => by
  have : Real.exp (-T b) ≤ Real.exp (-T a) := Real.exp_le_exp.2 (neg_le_neg (h.mono hab))
  show 1 - Real.exp (-T a) ≤ 1 - Real.exp (-T b)
  linarith

/-- The distribution function on the whole line. -/
def Clk.cdf (h : Clk T) : StieltjesFunction ℝ where
  toFun y := 1 - Real.exp (-T y)
  mono' := h.cdf_mono
  right_continuous' y := continuousWithinAt_const.sub (Real.continuous_exp.continuousAt.comp_continuousWithinAt (h.right y).neg)

theorem Clk.point (h : Clk T) : IsRatStieltjesPoint cdfQ (fun q => T q) where
  mono _ _ hab := h.cdf_mono (Rat.cast_le.2 hab)
  tendsto_atTop_one := by
    have h1 : Tendsto (fun q : ℚ => T q) atTop atTop := h.top.comp (tendsto_ratCast_atTop_iff.2 tendsto_id)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_sub 1
    rw [sub_zero] at h2
    exact h2
  tendsto_atBot_zero := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with q hq
    simp [cdfQ, h.zero q (by exact_mod_cast hq)]
  iInf_rat_gt_eq q := by
    have h1 := h.cdf.iInf_rat_gt_eq q
    rw [← show h.cdf q = cdfQ (fun q => T q) q from rfl, ← h1]
    exact Equiv.iInf_congr ⟨fun r => ⟨r.1, by exact_mod_cast r.2⟩, fun r => ⟨r.1, by exact_mod_cast r.2⟩, fun _ => rfl, fun _ => rfl⟩ fun _ => rfl

theorem Clk.Phi_eq (h : Clk T) : Phi (fun q => T q) = h.cdf.measure := by
  unfold Phi
  congr 1
  ext y
  rw [← StieltjesFunction.iInf_rat_gt_eq, ← StieltjesFunction.iInf_rat_gt_eq h.cdf]
  refine iInf_congr fun r => ?_
  rw [stieltjesOfMeasurableRat_eq, toRatCDF_of_isRatStieltjesPoint h.point]
  rfl

theorem Clk.Phi_Ioc (h : Clk T) (a b : ℝ) : Phi (fun q => T q) (Ioc a b) = ENNReal.ofReal (Real.exp (-T a) - Real.exp (-T b)) := by
  rw [h.Phi_eq, StieltjesFunction.measure_Ioc]
  congr 1
  show 1 - Real.exp (-T b) - (1 - Real.exp (-T a)) = _
  ring

/-- Comparison of two Stieltjes measures by the increments. -/
theorem stieltjes_le (f g : StieltjesFunction ℝ) (C : ℝ≥0) (h : ∀ a b, a ≤ b → g b - g a ≤ C * (f b - f a)) :
    g.measure ≤ C • f.measure := by
  let k : StieltjesFunction ℝ :=
    { toFun := fun y => C * f y - g y
      mono' := fun a b hab => by have := h a b hab; show C * f a - g a ≤ C * f b - g b; linarith
      right_continuous' := fun y => ((f.right_continuous y).const_mul _).sub (g.right_continuous y) }
  have e : g + k = C • f := by
    ext y
    show g y + (C * f y - g y) = C * f y
    ring
  rw [← StieltjesFunction.measure_smul, ← e, StieltjesFunction.measure_add]
  exact Measure.le_add_right le_rfl

/-- **The null sets.** A null set of `Phi T` is a null set of `dT`. -/
theorem Clk.null (h : Clk T) (g : StieltjesFunction ℝ) (hg : ∀ y, g y = T y) {A : Set ℝ} (hA : Phi (fun q => T q) A = 0) :
    g.measure A = 0 := by
  have key : ∀ K : ℕ, g.measure (A ∩ Iic (K : ℝ)) = 0 := fun K => by
    let gK : StieltjesFunction ℝ :=
      { toFun := fun y => T (min y K)
        mono' := fun a b hab => h.mono (min_le_min_right _ hab)
        right_continuous' := fun y => by
          refine (h.right (min y K)).comp (t := Ici (min y (K : ℝ))) ((continuous_id.min continuous_const).continuousWithinAt) ?_
          exact fun v hv => min_le_min_right (K : ℝ) (mem_Ici.1 hv) }
    have h1 : gK.measure ≤ (Real.exp (T K)).toNNReal • h.cdf.measure := by
      refine stieltjes_le _ _ _ fun a b hab => ?_
      show T (min b K) - T (min a K) ≤ ((Real.exp (T K)).toNNReal : ℝ) * (1 - Real.exp (-T b) - (1 - Real.exp (-T a)))
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      have hm : T (min a K) ≤ T (min b K) := h.mono (min_le_min_right _ hab)
      have hb : T (min b K) ≤ T b := h.mono (min_le_left _ _)
      have hK : T (min b K) ≤ T K := h.mono (min_le_right _ _)
      have hab' : T a ≤ T b := h.mono hab
      rcases le_total a K with haK | haK
      · rw [min_eq_left haK] at hm ⊢
        have e1 : Real.exp (-T b) ≤ Real.exp (-T (min b K)) := Real.exp_le_exp.2 (neg_le_neg hb)
        have e2 : T (min b K) - T a + 1 ≤ Real.exp (T (min b K) - T a) := Real.add_one_le_exp _
        have e3 : Real.exp (-T a) = Real.exp (-T (min b K)) * Real.exp (T (min b K) - T a) := by rw [← Real.exp_add]; ring_nf
        have e4 : 1 ≤ Real.exp (T K) * Real.exp (-T (min b K)) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        have e5 : 0 < Real.exp (-T (min b K)) := Real.exp_pos _
        have e6 : 0 < Real.exp (T K) := Real.exp_pos _
        calc T (min b K) - T a ≤ Real.exp (T (min b K) - T a) - 1 := by linarith
          _ ≤ (Real.exp (T K) * Real.exp (-T (min b K))) * (Real.exp (T (min b K) - T a) - 1) :=
            le_mul_of_one_le_left (by linarith) e4
          _ = Real.exp (T K) * (Real.exp (-T a) - Real.exp (-T (min b K))) := by rw [e3]; ring
          _ ≤ Real.exp (T K) * (1 - Real.exp (-T b) - (1 - Real.exp (-T a))) := mul_le_mul_of_nonneg_left (by linarith) e6.le
      · rw [min_eq_right haK, min_eq_right (haK.trans hab), sub_self]
        have : Real.exp (-T b) ≤ Real.exp (-T a) := Real.exp_le_exp.2 (neg_le_neg hab')
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
    have h2 : gK.measure A = 0 := by
      refine le_antisymm ((h1 A).trans ?_) bot_le
      rw [Measure.smul_apply, ← h.Phi_eq, hA, smul_zero]
    have h3 : g.measure.restrict (Iic (K : ℝ)) = gK.measure.restrict (Iic (K : ℝ)) := by
      refine Measure.ext_of_Ioc' _ _ (fun a b _ => ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne) fun a b _ => ?_
      rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Iic,
        StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc, hg, hg]
      show _ = ENNReal.ofReal (T (min (min b K) K) - T (min a K))
      rw [min_assoc, min_self]
      rcases le_total a K with haK | haK
      · rw [min_eq_left haK]
      · rw [min_eq_right haK, ENNReal.ofReal_of_nonpos (sub_nonpos.2 (h.mono ((min_le_right _ _).trans haK))),
          ENNReal.ofReal_of_nonpos (sub_nonpos.2 (h.mono (min_le_right _ _)))]
    have h4 := congrArg (fun μ : Measure ℝ => μ A) h3
    rw [Measure.restrict_apply' measurableSet_Iic, Measure.restrict_apply' measurableSet_Iic] at h4
    rw [h4]
    exact measure_mono_null inter_subset_left h2
  refine measure_mono_null (t := ⋃ K : ℕ, A ∩ Iic (K : ℝ)) (fun v hv => ?_) (measure_iUnion_null key)
  obtain ⟨K, hK⟩ := exists_nat_ge v
  exact mem_iUnion.2 ⟨K, hv, hK⟩

/-! ## The shift -/

/-- The clock restarted at `s`. -/
def sh (T : ℝ → ℝ) (s : ℝ) (v : ℝ) : ℝ := T (s + max v 0) - T s

theorem Clk.sh (h : Clk T) (s : ℝ) : Clk (sh T s) where
  mono a b hab := sub_le_sub_right (h.mono (by gcongr)) _
  right y := by
    refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
    refine (h.right (s + max y 0)).comp (t := Ici (s + max y 0)) (by fun_prop) fun v hv => ?_
    have : y ≤ v := hv
    show s + max y 0 ≤ s + max v 0
    gcongr
  zero y hy := by rw [S33P2.sh, max_eq_right hy, add_zero, sub_self]
  top := by
    refine tendsto_atTop_add_const_right _ _ (h.top.comp ?_)
    refine tendsto_atTop_add_const_left _ _ (tendsto_atTop_mono (fun v => le_max_left v 0) tendsto_id)

/-- **The measure of the restarted clock** has the null sets of the old one, moved. -/
theorem Clk.shift_null (h : Clk T) (s : ℝ) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0)
    (h1 : Phi (fun q => T q) ((fun v => v - s) ⁻¹' A) = 0) : Phi (fun q : ℚ => S33P2.sh T s q) A = 0 := by
  have hm : Measurable fun v : ℝ => v - s := by fun_prop
  have key : ((Phi fun q => T q).map fun v => v - s).restrict (Ioi 0) =
      ENNReal.ofReal (Real.exp (-T s)) • (Phi fun q : ℚ => S33P2.sh T s q).restrict (Ioi 0) := by
    have : IsFiniteMeasure ((Phi fun q => T q).map fun v => v - s) := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi,
      Measure.map_apply hm measurableSet_Ioc, (h.sh s).Phi_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have e : (fun v : ℝ => v - s) ⁻¹' Ioc (max a 0) b = Ioc (s + max a 0) (s + b) := by
      ext v
      simp only [mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    rw [e, h.Phi_Ioc]
    rcases le_total b 0 with hb | hb
    · have h2 : T (s + b) ≤ T (s + max a 0) := h.mono (by linarith [le_max_right a 0])
      have h3 : S33P2.sh T s b ≤ S33P2.sh T s (max a 0) := (h.sh s).mono (hb.trans (le_max_right a 0))
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (neg_le_neg h2))), ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 (Real.exp_le_exp.2 (neg_le_neg h3))))]
    · rw [S33P2.sh, S33P2.sh, max_eq_left hb, max_eq_left (le_max_right a 0), mul_sub, ← Real.exp_add, ← Real.exp_add]
      ring_nf
  have h2 := congrArg (fun μ : Measure ℝ => μ A) key
  rw [Measure.smul_apply, Measure.restrict_apply hA, Measure.restrict_apply hA, inter_eq_left.2 hA0, Measure.map_apply hm hA, h1] at h2
  rcases mul_eq_zero.1 h2.symm with h3 | h3
  · exact absurd (ENNReal.ofReal_eq_zero.1 h3) (not_le.2 (Real.exp_pos _))
  · exact h3

end MoT.S33P2
