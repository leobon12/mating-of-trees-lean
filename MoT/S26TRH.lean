import IGBlueprint.Lib.N11_4LineValues
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S26J2
import MoT.S26J2A

/-!
# 26.TrH: the coupled curves satisfy the hypotheses of 24.L3 (`39-transfer.tex` 355-383, 478-519)

Assembly: what is almost sure for the sample is almost sure for the selected sample and for
all experiments (`transfer`); `sel_side` are the clauses on the selected component, `bead_side` those on one tagged bead. For (R) an offset `Δ` is chosen
after the coupling (`Measure.ae_ae_of_ae_prod`), then rational grid points on both sides of `[c,d]`, 26.J2 and 26.J1.

26.J2 is used in the form `S26J2.n26_J2`, with the hypothesis `0 < v₀`, which we have.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TRH

open MoT.Sfc MoT.Lev MoT.Sk26

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- What is almost sure for the sample is almost sure in the coupling, for the selected sample and for all experiments. -/
theorem transfer (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) {v₀ : ℝ≥0} (hv : 0 < v₀)
    {N : Measure (Ω × ℝ≥0)} (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}
    (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) {p : Ω → Prop} (hp : ∀ᵐ x ∂P, p x) :
    (∀ᵐ w ∂Q, p w.1.1) ∧ ∀ᵐ w ∂Q, ∀ n, p (w.2 n).1.1 := by
  have := hS.coupled.prob
  constructor
  · have hf : Measurable fun w : Joint Ω => w.1.1 := measurable_fst.comp measurable_fst
    have e : Q.map (fun w => w.1.1) = N.map Prod.fst := by rw [← hQ.actual, Measure.map_map measurable_fst measurable_fst]; rfl
    have hac : Q.map (fun w => w.1.1) ≪ P := by rw [e]; exact S26J2.selected_map_ac hN (S26J2.selInt_ne_zero hγ hS hv)
    exact ae_of_ae_map hf.aemeasurable (hac.ae_le hp)
  · refine ae_all_iff.2 fun n => ?_
    have hfn : Measurable fun w : Joint Ω => w.2 n := (measurable_pi_apply n).comp measurable_snd
    have hf : Measurable fun q : Exper Ω => q.1.1 := measurable_fst.comp measurable_fst
    have e : Q.map (fun w => (w.2 n).1.1) = (expLaw P m (futZ γ h ξ) (R n)).map fun q => q.1.1 := by
      rw [← hQ.exper n, Measure.map_map hf hfn]; rfl
    have hac : Q.map (fun w => (w.2 n).1.1) ≪ P := by rw [e]; exact S26J2.exper_map_ac hm.meas hm.clock _
    exact ae_of_ae_map (hf.comp hfn).aemeasurable (hac.ae_le hp)

theorem corr_mem (hγ : γ ∈ Ioo (√2) 2) : 0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h2 : 2 < γ ^ 2 := Real.lt_sq_of_sqrt_lt hγ.1
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  have hpi := Real.pi_pos
  constructor
  · exact neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith))
  · have h5 := Real.strictAntiOn_cos (a := π * γ ^ 2 / 4) (b := π) ⟨by positivity, by nlinarith⟩ ⟨hpi.le, le_rfl⟩ (by nlinarith)
    rw [Real.cos_pi] at h5
    linarith

/-! ## The piece -/

theorem denseRange_offset (Δ : ℝ) : DenseRange fun k : ℚ => Δ + (k : ℝ) :=
  (Homeomorph.addLeft Δ).surjective.denseRange.comp Rat.denseRange_cast (Homeomorph.addLeft Δ).continuous

end MoT.S26TRH
