import MoT.Num.N30_Def
import MoT.S10Sd
import MoT.S03F1

/-!
# The pinned field

`rhoT`: the density of the pin as a test. `pinned_law`: a free field on `ℍ` minus its average against the density has the law of `G_σ`. `pinned_free`: `G_σ` is a
free field, and its average against the density is zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S03F1

variable {ρ : ℂ → ℝ}

theorem ball_im {z : ℂ} (hz : z ∈ Metric.ball (10 * Complex.I) (1 / 4)) : 39 / 4 < z.im ∧ z.im < 41 / 4 := by
  have h1 := (Complex.abs_im_le_norm (z - 10 * Complex.I)).trans_lt (mem_ball_iff_norm.1 hz)
  have h2 : (z - 10 * Complex.I).im = z.im - 10 := by simp
  rw [h2, abs_lt] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem sig_compact (hρ : IsSigma ρ) : HasCompactSupport ρ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (10 * Complex.I) (1 / 4))
    ((subset_tsupport ρ).trans (hρ.supp.trans Metric.ball_subset_closedBall))

theorem sig_sub (hρ : IsSigma ρ) : tsupport ρ ⊆ points hWin := fun z hz => by
  have := (ball_im (hρ.supp hz)).1
  show 0 < z.im
  linarith

/-- The density as a test. -/
def rhoT (ρ : ℂ → ℝ) : Test hWin := asTest hWin ρ

theorem rhoT_apply (hρ : IsSigma ρ) (z : ℂ) : rhoT ρ z = ρ z := S10.asTest_coe hρ.smooth (sig_compact hρ) (sig_sub hρ) z

theorem rhoT_coe (hρ : IsSigma ρ) : ⇑(rhoT ρ) = ρ := funext (rhoT_apply hρ)

theorem mass_rhoT (hρ : IsSigma ρ) : mass (rhoT ρ) = 1 := by unfold mass; rw [rhoT_coe hρ]; exact hρ.mass

theorem int_pinOf (hρ : IsSigma ρ) (f : ℂ → ℝ) : ∫ z, f z ∂pinOf ρ = ∫ z, f z * ρ z := by
  unfold pinOf
  rw [integral_withDensity_eq_integral_toReal_smul (show Measurable fun z => ENNReal.ofReal (ρ z) from ENNReal.measurable_ofReal.comp hρ.smooth.continuous.measurable) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hρ.nonneg z), smul_eq_mul]; ring

theorem pinKer_eq (hρ : IsSigma ρ) : pinKer kerH (pinOf ρ) = pinT kerH (rhoT ρ) := by
  have h1 : pot kerH (pinOf ρ) = potT kerH (rhoT ρ) := by
    funext z; unfold pot potT; rw [int_pinOf hρ, rhoT_coe hρ]
  funext z w
  unfold pinKer pinT
  rw [h1, int_pinOf hρ, rhoT_coe hρ]
  congr 1
  unfold pair potT
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only; ring

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}

/-- **Pinning a free field.** -/
theorem pinned_law (hρ : IsSigma ρ) (H : IsFree hWin kerH P h) :
    AEMeasurable (fun ω => shift (h ω) (-(h ω (rhoT ρ)))) P ∧ P.map (fun ω => shift (h ω) (-(h ω (rhoT ρ)))) = pinnedField ρ := by
  have h1 := free_pin_smooth .half (rhoT ρ) (mass_rhoT hρ) H
  exact ⟨h1.meas, by rw [h1.map_eq, ← pinKer_eq hρ]; rfl⟩

end

/-- `G_σ` is free, and its average against `ρ` is zero. -/
theorem pinned_free (hρ : IsSigma ρ) : IsFree hWin kerH (pinnedField ρ) id ∧ ∀ᵐ g ∂pinnedField ρ, g (rhoT ρ) = 0 := by
  obtain ⟨P, H⟩ := exists_free (U := hWin) .half
  obtain ⟨h1, h2⟩ := pinned_law hρ H
  have hX : AEMeasurable (fun h : HField => -(h (rhoT ρ))) P := (Lib.N25_2.measurable_eval (rhoT ρ)).neg.aemeasurable
  have h3 : IsFree hWin kerH P fun h : HField => shift h (-(h (rhoT ρ))) := H.shift hX
  have hP := h3.prob
  rw [← h2]
  refine ⟨⟨inferInstance, aemeasurable_id, fun φ hφ => ?_⟩, ?_⟩
  · have hc : Measurable fun g : HField => cis (g φ) := continuous_cis.measurable.comp (Lib.N25_2.measurable_eval φ)
    refine (integral_map h1 hc.aestronglyMeasurable).trans ?_
    exact h3.char φ hφ
  · refine (ae_map_iff h1 ((Lib.N25_2.measurable_eval (rhoT ρ)) (measurableSet_singleton 0))).2 (ae_of_all _ fun h => ?_)
    show shift h _ (rhoT ρ) = 0
    rw [Lib.N21_2Fin.shift_apply, mass_rhoT hρ]; simp

end MoT.N30
