import MoT.Sk24Def
import MoT.S02C10A
import MoT.S02C10B
import MoT.S02CE
import MoT.LevTests
import MoT.Pf.S02_B6
import MoT.S02C9

/-!
# 24.J1: the excursions of all sizes

Proof as in `Sk24Test.test_J1`, but from the finished pieces 2.C10a (`S02C10A`), 2.C10b (`S02C10B`)
and 2.coneExc (`S02CE`) and without a join file: one pair of normalized laws `μ` gives all excursion laws, `coneExc σ ρ w = shapeLaw μ w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0
open scoped NNReal ENNReal Real

namespace MoT.S24J

variable {σ ρ : ℝ}

/-- The normalized laws exist without any reference to a process, and their scalings are the excursion laws. -/
theorem exists_laws (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) : ∃ μ : Bool → Measure Mk, (∀ b, IsProbabilityMeasure (μ b)) ∧
    ∀ w ∈ axes, IsConeExc σ ρ w (Sk02x.shapeLaw μ w) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Ω', _, P, Z, _, hZ⟩ := exists_isPlanarBM σ (ρ := ρ) ⟨hρ'.1.le, hρ'.2.le⟩
  obtain ⟨Z', 𝓖, hZ', h𝓖, -⟩ := exists_isIncrFilt hσ hρ' hZ
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖)
  obtain ⟨n, hn0, -, hS⟩ := exists_sett hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  obtain ⟨c, hc, hs⟩ := S02C9.sampled_stable hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  have hs1 : IsPosStablePair (expo ρ) c (fun v ω => Z' (invR (path ℓ ω) v) ω) P := by
    have := hs 1 one_pos
    simp only [NNReal.coe_one, div_one, one_mul] at this
    exact this
  obtain ⟨μ, hμ⟩ := S02C10A.n2_C10a hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ hS.hn hc hs1
  refine ⟨μ, hμ.prob, fun w hw => ?_⟩
  obtain ⟨b, l, hl, rfl⟩ := Sk02x.exists_axPt hw
  exact S02C10B.n2_C10b hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ hS.hn hc hμ b hl

/-- `coneExc` is the scaled normalized law. -/
theorem coneExc_eq (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) {μ : Measure Mk} (h : IsConeExc σ ρ w μ) :
    coneExc σ ρ w = μ := by
  have hx : ∃ ν, IsConeExc σ ρ w ν := ⟨μ, h⟩
  rw [coneExc, dite_eq_left hx]
  exact S02CE.coneExc hσ ⟨by linarith [hρ.1], hρ.2⟩ hw hx.choose_spec h

/-- `coneExc` has the defining densities. -/
theorem coneExc_spec (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) : IsConeExc σ ρ w (coneExc σ ρ w) := by
  obtain ⟨μ, -, h⟩ := exists_laws hσ hρ
  rw [coneExc_eq hσ hρ hw (h w hw)]
  exact h w hw

/-- The density of the size has the mass one. -/
theorem size_mass {p : ℝ} (hp : 1 < p) : Sk24.sizeLaw p univ = 1 := by
  rw [Sk24.sizeLaw, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _), integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
  · have : -p + 1 ≠ 0 := by linarith
    rw [show (p - 1) * (-1 / (-p + 1)) = 1 by field_simp; ring, ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _)

/-- **24.J1, the excursions of all sizes** . For `l > 0` the law `coneExc σ ρ (0,l)` has the defining properties and is the
image of the law of size one under Brownian scaling; it is measurable in `l` together with the point `l`, and `gapLaw` is a probability measure. -/
theorem n24_J1 {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) :
    (∀ l : ℝ, 0 < l → IsConeExc σ ρ (0, l) (coneExc σ ρ (0, l)) ∧
      coneExc σ ρ (0, l) = (coneExc σ ρ (0, 1)).map (Sec2.scaleMark l.toNNReal)) ∧
    AEMeasurable (fun l : ℝ => (coneExc σ ρ (0, l)).map fun e => (l, e)) (volume.restrict (Ioi 0)) ∧
      IsProbabilityMeasure (Sk24.gapLaw σ ρ) := by
  have hax : ∀ l : ℝ, 0 < l → ((0 : ℝ), l) ∈ axes := fun l hl => .inr ⟨rfl, hl⟩
  obtain ⟨μ, hp, h⟩ := exists_laws hσ hρ
  have e : ∀ l : ℝ, 0 < l → coneExc σ ρ (0, l) = (μ false).map (scaleMark l.toNNReal) := fun l hl =>
    (coneExc_eq hσ hρ (hax l hl) (h _ (hax l hl))).trans (Sk02x.shapeLaw_axPt μ false hl)
  let K : Kernel ℝ Mk := ⟨fun l => (μ false).map (scaleMark l.toNNReal), (Sk02x.measurable_map_scale (μ false)).comp measurable_real_toNNReal⟩
  have hK : IsMarkovKernel K := ⟨fun l => (Measure.isProbabilityMeasure_map_iff (measurable_scaleMark _).aemeasurable).2 inferInstance⟩
  have hm : Measurable fun l : ℝ => (K l).map fun e => (l, e) := Measure.measurable_of_measurable_coe _ fun s hs => by
    have h1 : ∀ l : ℝ, (K l).map (fun e => (l, e)) s = K l (Prod.mk l ⁻¹' s) := fun l =>
      Measure.map_apply (measurable_const.prodMk measurable_id) hs
    simp only [h1]
    exact Kernel.measurable_kernel_prodMk_left hs
  have hc : AEMeasurable (fun l : ℝ => (coneExc σ ρ (0, l)).map fun e => (l, e)) (volume.restrict (Ioi 0)) :=
    ⟨_, hm, by filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl; rw [e _ hl]; rfl⟩
  refine ⟨fun l hl => ⟨coneExc_spec hσ hρ (hax l hl), ?_⟩, hc, ⟨?_⟩⟩
  · rw [e l hl, e 1 one_pos, Measure.map_map (measurable_scaleMark _) (measurable_scaleMark _)]
    congr 1
    funext q
    rw [Function.comp_apply, Real.toNNReal_one, scaleMark_eq (c := 1)]
    refine congrArg _ (Prod.ext (ContinuousMap.ext fun t => ?_) ?_)
    · simp
    · simp
  · have hs' : Sk24.sizeLaw (expo ρ) ≪ volume.restrict (Ioi 0) := (withDensity_absolutelyContinuous _ _).trans
      (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl).absolutelyContinuous
    rw [Sk24.gapLaw, Measure.bind_apply .univ (hc.mono_ac hs'), ← size_mass (expo_gt ⟨by linarith [hρ.1], hρ.2⟩)]
    conv_rhs => rw [← lintegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [hs'.ae_le (ae_restrict_mem measurableSet_Ioi)] with l hl
    have := (coneExc_spec hσ hρ (hax l hl)).prob
    have m1 : Measurable fun e : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => (l, e) := measurable_const.prodMk measurable_id
    exact (Measure.map_apply m1 .univ).trans measure_univ

end MoT.S24J
