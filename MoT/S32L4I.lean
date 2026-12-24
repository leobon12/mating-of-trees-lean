import MoT.S32L4E

/-!
# 32.L4, part I: restart at a zero of the height

`M = E ∫ G(backAt, R) rho(dt)`. The increments after a stopping time `S` in the zero set are independent of the past with the law of the
path, and the path read back after `S` is that of the increments. So `M = E ∫_{t < S} … + E e^{-qS} · M`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

/-- `backAt` by its formula with infima, for every càdlàg path. -/
def backL (y : ℝ≥0 → ℝ) (t s : ℝ≥0) : ℝ :=
  if infOn y 0 t < infOn y (t - s) t then Function.leftLim y (t - s) - infOn y 0 t else 0

theorem backAt_eq' {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (h : Nice y) (t : ℝ≥0) : backAt y t = backL y t := funext fun s => backAt_eq hy h t s

section Meas
variable {α : Type*} [MeasurableSpace α] {Z : α → ℝ≥0 → ℝ}

/-- The integrand is jointly measurable. -/
theorem meas_integrand (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a)) {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G)
    {τ : α → ℝ≥0} (hτ : Measurable τ) : Measurable fun a => G (backL (Z a) (τ a), aboveInf (Z a) (τ a)) := by
  have h1 := meas_infOn hZ hc (measurable_const (a := (0 : ℝ≥0))) hτ fun _ => zero_le
  exact hG.comp ((measurable_pi_iff.2 fun s =>
    Measurable.ite (measurableSet_lt h1 (meas_infOn hZ hc (hτ.sub_const s) hτ fun _ => tsub_le_self))
      ((meas_leftLim hZ hc (hτ.sub_const s)).sub h1) measurable_const).prodMk (meas_aboveInf hZ hc hτ))

theorem meas_total {q : ℝ} (hq : 0 < q) (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a))
    {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun a => ∫⁻ t, G (backL (Z a) t, aboveInf (Z a) t) ∂rho q := by
  have := rho_prob hq
  exact (meas_integrand (Z := fun r : α × ℝ≥0 => Z r.1) (fun u => (hZ u).comp measurable_fst) (fun r => hc r.1) hG
    measurable_snd).lintegral_prod_right'

end Meas

theorem aux_Iic {β : Type*} [MeasurableSpace β] {f : β → ℝ≥0} (hf : ∀ c, MeasurableSet (f ⁻¹' Iic c)) : Measurable f :=
  measurable_of_Iic hf

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {q : ℝ}

/-- **Restart.** -/
theorem restart (hq : 0 < q) (hg : ∀ ω, Good (path Y ω)) (hm : ∀ t, Measurable (Y t)) {S : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (hSF : ∀ᵐ ω ∂P, S ω ∈ infSet (path Y ω))
    (hid : IdentDistrib (fun ω (u : ℝ≥0) => Y (S ω + u) ω - Y (S ω) ω) (path Y) P P)
    (hind : Indep hS.measurableSpace
      (MeasurableSpace.comap (fun ω (u : ℝ≥0) => Y (S ω + u) ω - Y (S ω) ω) MeasurableSpace.pi) P)
    {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ t, G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂rho q ∂P =
      ∫⁻ ω, ∫⁻ t in Iio (S ω), G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂rho q ∂P +
        (∫⁻ ω, ENNReal.ofReal (Real.exp (-q * S ω)) ∂P) * ∫⁻ ω, ∫⁻ t, G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂rho q ∂P := by
  have hrp := rho_prob hq
  have hSm' : Measurable[hS.measurableSpace] S := by
    refine @aux_Iic _ hS.measurableSpace _ fun c => ?_
    have h1 := hS.measurableSet_le' c
    simp only [WithTop.coe_le_coe] at h1
    exact h1
  have hSm : Measurable S := hSm'.mono hS.measurableSpace_le le_rfl
  simp only [backAt_eq' (hg _).cad (hg _).nice]
  set W : Ω → ℝ≥0 → ℝ := fun ω u => Y (S ω + u) ω - Y (S ω) ω with hW
  have hcad : ∀ ω, IsCadlag (path Y ω) := fun ω => (hg ω).cad
  have hWm : Measurable W := measurable_pi_iff.2 fun u =>
    (meas_eval (Z := path Y) hm hcad (hSm.add_const u)).sub (meas_eval (Z := path Y) hm hcad hSm)
  have hWc : ∀ ω, IsCadlag (W ω) := fun ω => cad_shift (hcad ω) (S ω)
  have hF1 : ∀ ω, Measurable fun t => G (backL (path Y ω) t, aboveInf (path Y ω) t) := fun ω =>
    meas_integrand (Z := fun _ : ℝ≥0 => path Y ω) (fun u => measurable_const) (fun _ => hcad ω) hG measurable_id
  have hH : Measurable fun r : CadPath ℝ × ℝ => ∫⁻ t, G (backL r.1.1 t, aboveInf r.1.1 t) ∂rho q :=
    (meas_total hq (Z := fun e : CadPath ℝ => e.1) (fun u => (measurable_pi_apply u).comp measurable_subtype_coe) (fun e => e.2)
      hG).comp measurable_fst
  have hf : Measurable[hS.measurableSpace] fun ω => ENNReal.ofReal (Real.exp (-q * S ω)) :=
    (by fun_prop : Measurable fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-q * s))).comp hSm'
  have hf' : Measurable fun ω => ENNReal.ofReal (Real.exp (-q * S ω)) := hf.mono hS.measurableSpace_le le_rfl
  have key := indep_split hS.measurableSpace_le hWm hWc hcad hid hind hH hf (u := fun _ => 0) (@measurable_const _ _ _ hS.measurableSpace _)
  have hWt : Measurable fun ω => ENNReal.ofReal (Real.exp (-q * S ω)) * ∫⁻ t, G (backL (W ω) t, aboveInf (W ω) t) ∂rho q :=
    hf'.mul (meas_total hq (fun u => (measurable_pi_apply u).comp hWm) hWc hG)
  calc _ = ∫⁻ ω, (∫⁻ t in Iio (S ω), G (backL (path Y ω) t, aboveInf (path Y ω) t) ∂rho q +
          ENNReal.ofReal (Real.exp (-q * S ω)) * ∫⁻ t, G (backL (W ω) t, aboveInf (W ω) t) ∂rho q) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hSF] with ω hω
        rw [← lintegral_add_compl _ (measurableSet_Iio (a := S ω)), compl_Iio, lintegral_rho_shift hq (S ω) (hF1 ω)]
        congr 2
        refine lintegral_congr fun r => ?_
        rw [aboveInf_restart (hcad ω) (hg ω).nice hω, ← backAt_eq' (hcad ω) (hg ω).nice, backAt_restart (hcad ω) (hg ω).nice hω,
          backAt_eq' (cad_shift (hcad ω) (S ω)) ((hg ω).nice.shift (S ω))]
        rfl
    _ = _ := by
        rw [lintegral_add_right _ hWt]
        congr 1
        refine key.trans ?_
        exact lintegral_mul_const _ hf'

/-- So for bounded `G` the part before `S` is `(1 - E e^{-qS}) M`. -/
theorem before_stop (hq : 0 < q) (hg : ∀ ω, Good (path Y ω)) (hm : ∀ t, Measurable (Y t)) {S : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (hSF : ∀ᵐ ω ∂P, S ω ∈ infSet (path Y ω))
    (hid : IdentDistrib (fun ω (u : ℝ≥0) => Y (S ω + u) ω - Y (S ω) ω) (path Y) P P)
    (hind : Indep hS.measurableSpace
      (MeasurableSpace.comap (fun ω (u : ℝ≥0) => Y (S ω + u) ω - Y (S ω) ω) MeasurableSpace.pi) P)
    {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) {C : ℝ≥0} (hC : ∀ x, G x ≤ C) :
    ∫⁻ ω, ∫⁻ t in Iio (S ω), G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂rho q ∂P =
      (1 - ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * S ω)) ∂P) * ∫⁻ ω, ∫⁻ t, G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂rho q ∂P := by
  have hrp := rho_prob hq
  have h := restart hq hg hm hS hSF hid hind hG
  set M := ∫⁻ ω, ∫⁻ t, G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂rho q ∂P with hM
  have hMf : M ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := (C : ℝ≥0∞)) ENNReal.coe_ne_top ?_
    calc M ≤ ∫⁻ _ω, ∫⁻ _t, (C : ℝ≥0∞) ∂rho q ∂P := lintegral_mono fun ω => lintegral_mono fun t => hC _
      _ = C := by simp
  have hk : ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * S ω)) ∂P ≤ 1 := by
    calc _ ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω => by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
          have := mul_nonneg hq.le (S ω).coe_nonneg
          linarith
      _ = 1 := by simp
  rw [ENNReal.sub_mul fun _ _ => hMf, one_mul]
  exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hk) hMf) h.symm

end MoT.S32L4
