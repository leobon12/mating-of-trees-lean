import MoT.SfcTest
import MoT.S16RAB
import MoT.Pf.S17_N17_2

/-!
# Items for every embedding, part B: the space-filling curve as a continuous function, and its charts

`Contour` is not a standard Borel space; almost every curve is continuous, and `C(ℝ, ℂ)` is Polish. `lawC_mv`: the law does not see the charts `z ↦ s z`, the
curve being put back in area time (17.N17.2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.Full

open MoT.Sfc MoT.Pf.S17_N17_2

variable {γ : ℝ}

/-! ## Continuous curves -/

/-- The curve as a continuous function; `0` if it is not continuous. -/
def toC (c : Contour) : C(ℝ, ℂ) := if h : Continuous c.η then ⟨c.η, h⟩ else 0

def ofC (c : C(ℝ, ℂ)) : Contour := ⟨c⟩

theorem ofC_toC {c : Contour} (h : Continuous c.η) : ofC (toC c) = c := by unfold toC; rw [dite_eq_left h]; rfl

theorem measurable_ofC : Measurable ofC := by
  refine meas_contour _ (fun t => (continuous_eval_const t).measurable) ?_
  have e : (fun c : C(ℝ, ℂ) => decide (Continuous (ofC c).η)) = fun _ => true := funext fun c => decide_eq_true c.continuous
  rw [e]; exact measurable_const

theorem measurable_toC : Measurable toC := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h0 : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := measurable_comap_iff.1 measurable_id
  have h1 : Measurable fun c : Contour => c.η t := (measurable_pi_apply t).comp h0.fst
  have h2 : MeasurableSet {c : Contour | Continuous c.η} := by
    have : {c : Contour | Continuous c.η} = (fun c : Contour => decide (Continuous c.η)) ⁻¹' {true} := by ext c; simp
    rw [this]; exact h0.snd (measurableSet_singleton _)
  have e : (fun c : Contour => toC c t) = fun c => if Continuous c.η then c.η t else 0 := funext fun c => by
    unfold toC; split_ifs <;> rfl
  rw [e]; exact Measurable.ite h2 h1 measurable_const

/-- The curve in the chart `z ↦ s z`, back in area time. -/
def mvC (s : ℂ) (c : C(ℝ, ℂ)) : C(ℝ, ℂ) := ⟨fun t => (S16RA.nz s)⁻¹ * c (‖S16RA.nz s‖ ^ 2 * t), by fun_prop⟩

theorem mvC_mvC {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : C(ℝ, ℂ)) : mvC b (mvC a c) = mvC (a * b) c := by
  ext t
  show (S16RA.nz b)⁻¹ * ((S16RA.nz a)⁻¹ * c (‖S16RA.nz a‖ ^ 2 * (‖S16RA.nz b‖ ^ 2 * t))) = (S16RA.nz (a * b))⁻¹ * c (‖S16RA.nz (a * b)‖ ^ 2 * t)
  rw [S16RA.nz_eq ha, S16RA.nz_eq hb, S16RA.nz_eq (mul_ne_zero ha hb), norm_mul, mul_pow, mul_assoc (‖a‖ ^ 2), ← mul_assoc, mul_inv, mul_comm b⁻¹]

theorem mvC_one (c : C(ℝ, ℂ)) : mvC 1 c = c := by
  ext t
  show (S16RA.nz 1)⁻¹ * c (‖S16RA.nz 1‖ ^ 2 * t) = c t
  rw [S16RA.nz_eq one_ne_zero]; simp

theorem measurable_mvC {A : Type} [MeasurableSpace A] {s : A → ℂ} {c : A → C(ℝ, ℂ)} (hs : Measurable s) (hc : Measurable c) :
    Measurable fun q => mvC (s q) (c q) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h1 : Measurable fun q => S16RA.nz (s q) := S16RA.measurable_nz.comp hs
  have h2 : Measurable fun q : C(ℝ, ℂ) × ℝ => q.1 q.2 := continuous_eval.measurable
  have h3 : Measurable fun q => (c q, ‖S16RA.nz (s q)‖ ^ 2 * t) := hc.prodMk ((h1.norm.pow_const 2).mul_const t)
  have h4 : Measurable fun q => c q (‖S16RA.nz (s q)‖ ^ 2 * t) := h2.comp h3
  exact h1.inv.mul h4

/-- The law of the curve as a continuous function. -/
def lawC (γ : ℝ) : Measure C(ℝ, ℂ) := (curveLaw γ).map toC

theorem curve_prob (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (curveLaw γ) :=
  let ⟨_, hC⟩ := exists_coupled hγ
  have := hC.prob
  hC.curve.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance

theorem ae_Md (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md (flowing_sq hγ)

theorem lawC_mv (hγ : γ ∈ Ioo 0 2) {s : ℂ} (hs : s ≠ 0) : MeasurePreserving (mvC s) (lawC γ) (lawC γ) := by
  have hm : Measurable (mvC s) := measurable_mvC measurable_const measurable_id
  refine ⟨hm, ?_⟩
  have h1 := curveLaw_dilate γ hγ s⁻¹ (inv_ne_zero hs)
  unfold lawC
  rw [Measure.map_map hm measurable_toC]
  have e : (mvC s ∘ toC) =ᵐ[curveLaw γ] fun c => toC (clocked volume (dilate s⁻¹ c)) := by
    filter_upwards [ae_Md hγ] with c hc
    have hcont : Continuous c.η := hc.1.1.1.1
    rw [clocked_dilate hc (inv_ne_zero hs)]
    have h2 : Continuous (retime (dilate s⁻¹ c) fun t => (‖s⁻¹‖ ^ 2)⁻¹ * t).η :=
      (continuous_const.mul hcont).comp (continuous_const.mul continuous_id)
    ext t
    unfold toC
    rw [Function.comp_apply, dite_eq_left hcont, dite_eq_left h2]
    show (S16RA.nz s)⁻¹ * c.η (‖S16RA.nz s‖ ^ 2 * t) = s⁻¹ * c.η ((‖s⁻¹‖ ^ 2)⁻¹ * t)
    rw [S16RA.nz_eq hs, norm_inv, inv_pow, inv_inv]
  rw [Measure.map_congr e]
  have h3 := AEMeasurable.map_map_of_aemeasurable (measurable_toC.aemeasurable (μ := (curveLaw γ).map fun c => clocked volume (dilate s⁻¹ c))) h1.1
  rw [h1.2] at h3
  exact h3.symm

end MoT.Full
