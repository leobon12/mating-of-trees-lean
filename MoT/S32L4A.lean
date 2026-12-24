import MoT.Pf.S02_B3c

/-!
# 32.L4, part A: the exponential law on `[0,∞)`

`rho q` is the law of an exponential time of rate `q` as a measure on `ℝ≥0`, with density `q e^{-qt}` for `leb`. After a time `s` it
forgets: `∫_{t ≥ s} f(t) rho(dt) = e^{-qs} ∫ f(s+r) rho(dr)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev

/-- The exponential law of rate `q` on `ℝ≥0`. -/
def rho (q : ℝ) : Measure ℝ≥0 := leb.withDensity fun t => ENNReal.ofReal (q * Real.exp (-q * t))

theorem meas_dens (q : ℝ) : Measurable fun t : ℝ≥0 => ENNReal.ofReal (q * Real.exp (-q * t)) := by fun_prop

theorem rho_Ioi {q : ℝ} (hq : 0 < q) (a : ℝ≥0) : rho q (Ioi a) = ENNReal.ofReal (Real.exp (-q * a)) := by
  rw [rho, withDensity_apply _ measurableSet_Ioi, leb, setLIntegral_map measurableSet_Ioi (meas_dens q) measurable_real_toNNReal,
    Measure.restrict_restrict (measurable_real_toNNReal measurableSet_Ioi)]
  have h : Real.toNNReal ⁻¹' Ioi a ∩ Ici 0 = Ioi (a : ℝ) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ici, Real.lt_toNNReal_iff_coe_lt]
    exact ⟨fun h => h.1, fun h => ⟨h, a.2.trans h.le⟩⟩
  rw [h, setLIntegral_congr_fun (g := fun x : ℝ => ENNReal.ofReal (q * Real.exp (-q * x))) measurableSet_Ioi fun x hx => by
    simp only [Real.coe_toNNReal x (a.2.trans (mem_Ioi.1 hx).le)]]
  have hi : IntegrableOn (fun x : ℝ => q * Real.exp (-q * x)) (Ioi (a : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -q < 0) a).const_mul q
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => by positivity), integral_const_mul,
    integral_exp_mul_Ioi (by linarith) a]
  congr 1
  field_simp

theorem rho_singleton (q : ℝ) (a : ℝ≥0) : rho q {a} = 0 :=
  withDensity_absolutelyContinuous _ _ (Pf.S02_B3.leb_singleton a)

theorem rho_Ici {q : ℝ} (hq : 0 < q) (a : ℝ≥0) : rho q (Ici a) = ENNReal.ofReal (Real.exp (-q * a)) := by
  rw [← Ioi_insert, insert_eq, ← rho_Ioi hq a]
  exact measure_congr ((union_ae_eq_right_of_ae_eq_empty (ae_eq_empty.2 (rho_singleton q a))))

theorem rho_prob {q : ℝ} (hq : 0 < q) : IsProbabilityMeasure (rho q) :=
  ⟨by rw [show (univ : Set ℝ≥0) = Ici 0 from Ici_bot.symm, rho_Ici hq]; simp⟩

/-- A set between `(τ,∞)` and `[τ,∞)` has the mass `e^{-qτ}`. -/
theorem rho_between {q : ℝ} (hq : 0 < q) {a : ℝ≥0} {A : Set ℝ≥0} (h1 : Ioi a ⊆ A) (h2 : A ⊆ Ici a) :
    rho q A = ENNReal.ofReal (Real.exp (-q * a)) :=
  le_antisymm ((measure_mono h2).trans_eq (rho_Ici hq a)) ((rho_Ioi hq a).symm.trans_le (measure_mono h1))

/-- Lack of memory. -/
theorem rho_shift {q : ℝ} (hq : 0 < q) (s : ℝ≥0) :
    (rho q).restrict (Ici s) = ENNReal.ofReal (Real.exp (-q * s)) • (rho q).map fun r => s + r := by
  have := rho_prob hq
  have hm : Measurable fun r : ℝ≥0 => s + r := by fun_prop
  have hfin : IsFiniteMeasure ((rho q).map fun r => s + r) := inferInstance
  refine Measure.ext_of_Ici _ _ fun b => ?_
  rw [Measure.restrict_apply measurableSet_Ici, Measure.smul_apply, Measure.map_apply hm measurableSet_Ici, smul_eq_mul,
    Ici_inter_Ici]
  rcases le_total b s with h | h
  · have h1 : (fun r => s + r) ⁻¹' Ici b = univ := eq_univ_of_forall fun r => h.trans le_self_add
    rw [h1, measure_univ, mul_one, sup_eq_right.2 h, rho_Ici hq]
  · have h1 : (fun r => s + r) ⁻¹' Ici b = Ici (b - s) := by
      ext r
      simp only [mem_preimage, mem_Ici, tsub_le_iff_left]
    rw [h1, sup_eq_left.2 h, rho_Ici hq, rho_Ici hq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, NNReal.coe_sub h]
    congr 2
    ring

theorem lintegral_rho_shift {q : ℝ} (hq : 0 < q) (s : ℝ≥0) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ici s, f t ∂rho q = ENNReal.ofReal (Real.exp (-q * s)) * ∫⁻ r, f (s + r) ∂rho q := by
  rw [rho_shift hq, lintegral_smul_measure, lintegral_map hf (by fun_prop), smul_eq_mul]

theorem lintegral_rho (q : ℝ) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (A : Set ℝ≥0) (hA : MeasurableSet A) :
    ∫⁻ t in A, f t ∂rho q = ∫⁻ t in A, ENNReal.ofReal (q * Real.exp (-q * t)) * f t ∂leb := by
  rw [rho, restrict_withDensity hA, lintegral_withDensity_eq_lintegral_mul _ (meas_dens q) hf]
  rfl

end MoT.S32L4
