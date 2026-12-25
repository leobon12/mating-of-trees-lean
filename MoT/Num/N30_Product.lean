import MoT.Num.N30_ChordLaw
import MoT.Num.N30_Def
import MoT.Num.N30_MeanFinite

/-!
# The measure (eq:palmordinary) is a multiple of the product law

`palm_eq`: `palm`, the word of the statement, is `Qe`. `qe_pos`: the total mass is not zero, since the clock is positive on `(0, 1]`. `qm_prod`: the measure is its total
mass times the product of the law (eq:starfield) and the ordinary chord. All of this is put together in `MoT/Num/N30_1.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S03F1

variable {γ CA : ℝ} {ρ : ℂ → ℝ} {x : HField × Curve}

theorem inner_eq (h : Nice γ CA x) (F : HField × Curve → ℝ≥0∞) : palmInner γ CA ρ F x = tint γ CA ρ (fun x t => F (th γ ρ t x)) 1 x := by
  have h1 : (areaClock γ CA x).restrict (Icc 0 1) = (areaClock γ CA x).restrict (Ioc 0 1) := by
    have ha : NullSingletonClass (areaClock γ CA x) := ⟨h.2.atom⟩
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  unfold palmInner tint
  rw [h1]
  exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by dsimp only; rw [th_pos ht.1, mul_comm]; rfl

theorem palm_eq (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (F : HField × Curve → ℝ≥0∞) : palm γ CA ρ F = Qe γ CA ρ F :=
  lintegral_congr_ae ((ae_nice hγ hρ hCA).mono fun _ hx => inner_eq hx F)

theorem qe_pos (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) : Qe γ CA ρ (fun _ => 1) ≠ 0 := by
  intro h
  have p := pair_prob hγ ρ
  have h1 : ∫⁻ x, tint γ CA ρ (fun _ _ => 1) 1 x ∂pairLaw γ ρ = 0 := h
  rw [lintegral_eq_zero_iff' (tint_meas hγ hρ hCA (Ψ := fun _ _ => 1) measurable_const 1)] at h1
  obtain ⟨x, h2, hx⟩ := (h1.and (ae_nice hγ hρ hCA)).exists
  have h3 : ∫⁻ t in Ioc 0 1, 1 * wgt γ ρ x t ∂areaClock γ CA x = 0 := h2
  simp only [one_mul] at h3
  rw [lintegral_eq_zero_iff (fun_sec (meas_wgt γ ρ) hx.1.chd)] at h3
  have h4 : ∀ᵐ t ∂(areaClock γ CA x).restrict (Ioc 0 1), False := h3.mono fun t ht =>
    (ENNReal.ofReal_pos.2 (Real.exp_pos (-(cN γ * capC γ ρ x t)))).ne' ht
  have h5 : (areaClock γ CA x).restrict (Ioc 0 1) univ = 0 := by
    have h6 := ae_iff.1 h4
    rwa [show {t : ℝ≥0 | ¬ False} = univ by ext; simp] at h6
  rw [Measure.restrict_apply_univ] at h5
  exact (hx.2.pos 0 (mem_univ _) 1 one_pos).ne' h5

theorem qm_prod (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (hM : ∫⁻ x, areaClock γ CA x (Iic 1) ∂pairLaw γ ρ < ⊤) :
    Qm γ CA ρ = Qe γ CA ρ (fun _ => 1) • (starLaw γ ρ).prod (chord γ) := by
  have hp := chord_prob hγ
  have hZ := qe_fin hγ hρ hCA hM
  have hfs : IsFiniteMeasure (Qe γ CA ρ (fun _ => 1) • chord γ) := ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact hZ⟩
  rw [← Measure.prod_smul_right]
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [qm_star hγ hρ hCA hM hA hB, qm_snd hγ hρ hCA hM]

end MoT.N30
