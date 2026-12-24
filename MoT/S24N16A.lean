import MoT.Sk24tDef
import MoT.S04B2F

/-!
# 24.N16, part A: the shift of the maximum, the limit measure, and convergence with a cutoff

Text: `36-disklimit.tex` 197-233. `maxInt 2 d` is `d e^{-dm} dm` on the line, `expLaw d` its restriction to `m > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction Real

namespace MoT.S24N16

open MoT.Sk24t

theorem expLaw_eq (d : ℝ) : expLaw d = (maxInt 2 d).restrict (Ioi 0) := by
  rw [expLaw, maxInt, restrict_withDensity measurableSet_Ioi]
  congr 1
  funext m
  congr 2
  · ring
  · congr 1; ring

theorem maxInt_ac (d : ℝ) : maxInt 2 d ≪ volume := withDensity_absolutelyContinuous _ _

/-- The law of the maximum times `e^{dL}`, seen from `L`. -/
theorem shift (d L : ℝ) : ENNReal.ofReal (Real.exp (d * L)) • expLaw d = ((maxInt 2 d).restrict (Ioi (-L))).map (fun m => L + m) := by
  have h1 : Ioi (-L) = (fun m => L + m) ⁻¹' Ioi (0 : ℝ) := by ext m; simp only [mem_Ioi, mem_preimage]; constructor <;> intro h <;> linarith
  have h2 : (maxInt 2 d).map (fun m => L + m) = ENNReal.ofReal (Real.exp (d * L)) • maxInt 2 d := by
    have := S04B2.map_maxInt_add 2 d L
    simp only [add_comm _ L] at this
    rw [this]
    congr 3
    ring
  rw [expLaw_eq, h1, ← Measure.restrict_map (measurable_const_add L) measurableSet_Ioi, h2, Measure.restrict_smul]

theorem ae_shift {d : ℝ} {p : ℝ → Prop} (h : ∀ᵐ M ∂expLaw d, p M) (L : ℝ) : ∀ᵐ m ∂maxInt 2 d, -L < m → p (L + m) := by
  have h1 : ∀ᵐ M ∂((maxInt 2 d).restrict (Ioi (-L))).map (fun m => L + m), p M := by
    rw [← shift]
    exact Measure.smul_absolutelyContinuous.ae_le h
  exact (ae_restrict_iff' measurableSet_Ioi).1 (ae_of_ae_map (measurable_const_add L).aemeasurable h1)

/-- Integrals over the maximum, seen from `L`. -/
theorem integral_shift (d L : ℝ) (f : ℝ → ℝ) :
    Real.exp (d * L) * ∫ M, f M ∂expLaw d = ∫ m in Ioi (-L), f (L + m) ∂maxInt 2 d := by
  have h := integral_map_equiv (μ := (maxInt 2 d).restrict (Ioi (-L))) (MeasurableEquiv.addLeft L) f
  simp only [MeasurableEquiv.coe_addLeft] at h
  rw [← h, ← shift, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem lintegral_shift (d L : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (Real.exp (d * L)) * ∫⁻ M, f M ∂expLaw d = ∫⁻ m in Ioi (-L), f (L + m) ∂maxInt 2 d := by
  rw [← lintegral_map hf (measurable_const_add L), ← shift, lintegral_smul_measure, smul_eq_mul]

section Limit

variable {S : Type} [MeasurableSpace S] {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {ν : Measure S} [IsProbabilityMeasure ν]

/-- The disk with maximum `D + m`: `m`, `D`, `s` to `(s, D + m)`. -/
def tot (p : ℝ × ℝ × S) : S × ℝ := (p.2.2, p.2.1 + p.1)

theorem measurable_tot : Measurable (tot (S := S)) := by unfold tot; fun_prop

/-- Changing `m` to `D + m` leaves the measure of the maximum times `E e^{dD}`. -/
theorem map_tot (d : ℝ) : ((maxInt 2 d).prod (ρ.prod ν)).map tot = (∫⁻ D, ENNReal.ofReal (Real.exp (d * D)) ∂ρ) • ν.prod (maxInt 2 d) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hft : Measurable fun p : ℝ × ℝ × S => f (tot p) := hf.comp measurable_tot
  have hi : Measurable fun m : ℝ => ∫⁻ s, f (s, m) ∂ν := hf.lintegral_prod_left'
  rw [lintegral_map hf measurable_tot, lintegral_prod _ hft.aemeasurable, lintegral_smul_measure, smul_eq_mul,
    lintegral_prod_symm _ hf.aemeasurable]
  have h1 (m : ℝ) : ∫⁻ y, f (tot (m, y)) ∂ρ.prod ν = ∫⁻ D, ∫⁻ s, f (s, D + m) ∂ν ∂ρ :=
    lintegral_prod _ (hft.comp measurable_prodMk_left).aemeasurable
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun m D => ∫⁻ s, f (s, D + m) ∂ν)
      (show Measurable fun p : ℝ × ℝ => ∫⁻ s, f (s, p.2 + p.1) ∂ν from hi.comp (measurable_snd.add measurable_fst)).aemeasurable,
    ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun D => ?_
  have h2 := S04B2.lintegral_maxInt_add 2 d D hi
  simp only [add_comm _ D] at h2
  rw [h2]
  congr 3
  ring

end Limit

/-! ## The cutoff at `ℓ = 1` -/

/-- Continuous, from below to the indicator of `t > 1`. -/
def up (k : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (k * (t - 1)))

/-- Continuous, to the indicator of `t = 1`. -/
def at1 (k : ℕ) (t : ℝ) : ℝ := max 0 (1 - k * |t - 1|)

theorem continuous_up (k : ℕ) : Continuous (up k) := by unfold up; fun_prop
theorem continuous_at1 (k : ℕ) : Continuous (at1 k) := by unfold at1; fun_prop

theorem up_mem (k : ℕ) (t : ℝ) : 0 ≤ up k t ∧ up k t ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem at1_mem (k : ℕ) (t : ℝ) : 0 ≤ at1 k t ∧ at1 k t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by have : 0 ≤ (k : ℝ) * |t - 1| := by positivity
                                           linarith)⟩

theorem cut_le (k : ℕ) (t : ℝ) : |(if 1 < t then 1 else 0) - up k t| ≤ at1 k t := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  unfold up at1
  split_ifs with h
  · rw [abs_of_pos (sub_pos.2 h)]
    have : 0 ≤ (k : ℝ) * (t - 1) := mul_nonneg hk (sub_pos.2 h).le
    rw [max_eq_right (le_min zero_le_one this)]
    rcases le_total 1 ((k : ℝ) * (t - 1)) with h1 | h1
    · rw [min_eq_left h1]; simp
    · rw [min_eq_right h1, abs_of_nonneg (by linarith)]; exact le_max_right _ _
  · have : (k : ℝ) * (t - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk (by linarith [not_lt.1 h])
    rw [max_eq_left ((min_le_right _ _).trans this)]
    simp

theorem at1_lim {t : ℝ} (ht : t ≠ 1) : Tendsto (fun k => at1 k t) atTop (𝓝 0) := by
  have h0 : 0 < |t - 1| := abs_pos.2 (sub_ne_zero.2 ht)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |t - 1|)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have h1 : 1 / |t - 1| < k := hN.trans_le (by exact_mod_cast hk)
  rw [div_lt_iff₀ h0] at h1
  exact (max_eq_left (by linarith)).symm

/-- The test `g` on `ℓ > 1`. -/
def cutg {E : Type} (ℓ : E → ℝ) (g : E → ℝ) (e : E) : ℝ := if 1 < ℓ e then g e else 0

section Cut

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {ℓ : E → ℝ}

theorem measurable_cutg (hℓ : Continuous ℓ) (g : E →ᵇ ℝ) : Measurable (cutg ℓ g) :=
  Measurable.ite (measurableSet_lt measurable_const hℓ.measurable) g.continuous.measurable measurable_const

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
theorem cutg_le (g : E →ᵇ ℝ) (e : E) : ‖cutg ℓ g e‖ ≤ ‖g‖ * (if 1 < ℓ e then 1 else 0) := by
  unfold cutg
  split_ifs
  · simpa using g.norm_coe_le_norm e
  · simp

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
theorem cutg_le' (g : E →ᵇ ℝ) (e : E) : ‖cutg ℓ g e‖ ≤ ‖g‖ := by
  refine (cutg_le g e).trans ?_
  split_ifs <;> simp

/-- The bounded continuous tests `g · up k ∘ ℓ` and `at1 k ∘ ℓ`. -/
def gUp (hℓ : Continuous ℓ) (g : E →ᵇ ℝ) (k : ℕ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun e => g e * up k (ℓ e)) (g.continuous.mul ((continuous_up k).comp hℓ)) ‖g‖ fun e => by
    rw [norm_mul, Real.norm_of_nonneg (up_mem k _).1]
    exact (mul_le_mul (g.norm_coe_le_norm e) (up_mem k _).2 (up_mem k _).1 (norm_nonneg _)).trans_eq (mul_one _)

def gAt (hℓ : Continuous ℓ) (k : ℕ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun e => at1 k (ℓ e)) ((continuous_at1 k).comp hℓ) 1 fun e => by
    rw [Real.norm_of_nonneg (at1_mem k _).1]
    exact (at1_mem k _).2

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
theorem cut_diff (hℓ : Continuous ℓ) (g : E →ᵇ ℝ) (k : ℕ) (e : E) : |cutg ℓ g e - gUp hℓ g k e| ≤ ‖g‖ * gAt hℓ k e := by
  show |cutg ℓ g e - g e * up k (ℓ e)| ≤ ‖g‖ * at1 k (ℓ e)
  have : cutg ℓ g e - g e * up k (ℓ e) = g e * ((if 1 < ℓ e then 1 else 0) - up k (ℓ e)) := by unfold cutg; split_ifs <;> ring
  rw [this, abs_mul]
  exact mul_le_mul (g.norm_coe_le_norm e) (cut_le k _) (abs_nonneg _) (norm_nonneg _)

theorem int_bcf {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {Y : X → E} (hY : AEMeasurable Y μ) (g : E →ᵇ ℝ) :
    Integrable (fun x => g (Y x)) μ :=
  Integrable.of_bound (g.continuous.measurable.comp_aemeasurable hY).aestronglyMeasurable ‖g‖ (ae_of_all _ fun _ => g.norm_coe_le_norm _)

theorem int_cutg {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {Y : X → E} (hY : AEMeasurable Y μ) (hℓ : Continuous ℓ)
    (g : E →ᵇ ℝ) : Integrable (fun x => cutg ℓ g (Y x)) μ :=
  Integrable.of_bound ((measurable_cutg hℓ g).comp_aemeasurable hY).aestronglyMeasurable ‖g‖ (ae_of_all _ fun _ => cutg_le' g _)

theorem cut_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {Y : X → E} (hY : AEMeasurable Y μ) (hℓ : Continuous ℓ)
    (g : E →ᵇ ℝ) (k : ℕ) : |∫ x, cutg ℓ g (Y x) ∂μ - ∫ x, gUp hℓ g k (Y x) ∂μ| ≤ ‖g‖ * ∫ x, gAt hℓ k (Y x) ∂μ := by
  rw [← integral_sub (int_cutg hY hℓ g) (int_bcf hY _), ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono ((int_cutg hY hℓ g).sub (int_bcf hY _)).abs ((int_bcf hY _).const_mul _)
    fun x => cut_diff hℓ g k _)

/-- Convergence of the tests with the cutoff, when the limit does not charge `ℓ = 1`. -/
theorem tendsto_cut {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : ℕ → Measure X} (hμ : ∀ n, IsProbabilityMeasure (μ n)) {θ : Measure Θ}
    [IsProbabilityMeasure θ] {Y : ℕ → X → E} {W : Θ → E} (hY : ∀ᶠ n in atTop, AEMeasurable (Y n) (μ n)) (hW : AEMeasurable W θ) (hℓ : Continuous ℓ)
    (g : E →ᵇ ℝ) (h1 : ∀ k, Tendsto (fun n => ∫ x, gUp hℓ g k (Y n x) ∂μ n) atTop (𝓝 (∫ t, gUp hℓ g k (W t) ∂θ)))
    (h2 : ∀ k, Tendsto (fun n => ∫ x, gAt hℓ k (Y n x) ∂μ n) atTop (𝓝 (∫ t, gAt hℓ k (W t) ∂θ))) (h0 : ∀ᵐ t ∂θ, ℓ (W t) ≠ 1) :
    Tendsto (fun n => ∫ x, cutg ℓ g (Y n x) ∂μ n) atTop (𝓝 (∫ t, cutg ℓ g (W t) ∂θ)) := by
  have h3 : Tendsto (fun k => ∫ t, gAt hℓ k (W t) ∂θ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := θ) (F := fun k t => gAt hℓ k (W t)) (f := fun _ => 0) (fun _ => (1 : ℝ))
      (fun k => (int_bcf hW _).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun t => (Real.norm_of_nonneg (at1_mem k _).1).trans_le (at1_mem k _).2) (h0.mono fun t ht => at1_lim ht)
    simpa using this
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h4 : Tendsto (fun k => ‖g‖ * ∫ t, gAt hℓ k (W t) ∂θ) atTop (𝓝 0) := by simpa using h3.const_mul ‖g‖
  obtain ⟨k, hk⟩ := (h4.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  have e1 := (h1 k).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))
  have e2 := ((h2 k).const_mul ‖g‖).eventually (gt_mem_nhds hk)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and (e2.and hY))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a, b, c⟩ := hN n hn.le
  have := hμ n
  have u := cut_int c hℓ g k
  have v := cut_int hW hℓ g k
  rw [Real.dist_eq] at a
  rw [Real.dist_eq]
  rw [abs_le] at u v
  rw [abs_lt] at a ⊢
  constructor <;> linarith [a.1, a.2, u.1, u.2, v.1, v.2]

end Cut

end MoT.S24N16
