import MoT.S10BrG
import MoT.S03S2A
import MoT.S04L4E

/-!
# The sample of a field plus a radial function

A radial function `z ↦ q (log |z|)`, where the path `q` grows at most linearly at `-∞`, may be singular at `0`. Its smooth averages at an
admissible measure `μ` for which `log |z|` is integrable still converge to its integral (`tendsto_int_mol`). So the sample of
`h + regular (q ∘ log |·|)` at `μ` is the sample of `h` plus this integral (`smp_add_rad`), as soon as the averages of `h` converge.
Circles which pass through `0` are allowed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding H
open QuantumZipper (IsAdmissibleH Hbar FieldSample)
open QuantumZipper.TReg (beta cpl measurable_cpl)
open MoT.S10 (smp mol molT ep ep_spec dens)
open scoped NNReal ENNReal Real

namespace MoT.S23Z

/-- At most linear growth at `-∞`. -/
def LinG (q : ℝ → ℝ) : Prop := ∀ a : ℝ, ∃ K M : ℝ, 0 ≤ M ∧ ∀ s, s ≤ a → |q s| ≤ K + M * |s|

theorem LinG.add {q r : ℝ → ℝ} (hq : LinG q) (hr : LinG r) : LinG fun s => q s + r s := fun a => by
  obtain ⟨K, M, h0, h⟩ := hq a
  obtain ⟨K', M', h0', h'⟩ := hr a
  refine ⟨K + K', M + M', add_nonneg h0 h0', fun s hs => (abs_add_le _ _).trans ?_⟩
  have h1 := h s hs
  have h2 := h' s hs
  linarith [add_mul M M' |s|]

theorem LinG.neg {q : ℝ → ℝ} (hq : LinG q) : LinG fun s => -q s := fun a => by
  obtain ⟨K, M, h0, h⟩ := hq a
  exact ⟨K, M, h0, fun s hs => by rw [abs_neg]; exact h s hs⟩

theorem LinG.shift {q : ℝ → ℝ} (hq : LinG q) (t : ℝ) : LinG fun s => q (s + t) := fun a => by
  obtain ⟨K, M, h0, h⟩ := hq (a + t)
  refine ⟨K + M * |t|, M, h0, fun s hs => (h (s + t) (by linarith)).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (abs_add_le s t) h0
  linarith [mul_add M |s| |t|]

theorem linG_affine (a b : ℝ) : LinG fun s => a * s + b := fun _ =>
  ⟨|b|, |a|, abs_nonneg _, fun s _ => by
    have := abs_add_le (a * s) b
    rw [abs_mul] at this
    linarith⟩

/-- Smearing a point of the closed half-plane upwards keeps it away from `0`. -/
theorem norm_le_cpl {p : ℂ × ℂ} {ε : ℝ} (hε : 0 < ε) (h1 : 0 ≤ p.1.im) (h2 : ‖p.2‖ ≤ 1 / 2) : ‖p.1‖ ≤ 5 * ‖cpl ε p‖ := by
  have h3 : |p.2.im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans h2
  have h4 : (cpl ε p).im = p.1.im + ε * (1 + p.2.im) := by simp [cpl]
  have h5 : ε / 2 ≤ ‖cpl ε p‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    rw [h4]
    nlinarith [(abs_le.1 h3).1]
  have h6 : ‖Complex.I + p.2‖ ≤ 2 := (norm_add_le _ _).trans (by rw [Complex.norm_I]; linarith)
  have h7 : p.1 = cpl ε p - (ε : ℂ) * (Complex.I + p.2) := by simp [cpl]
  have h8 : ‖(ε : ℂ) * (Complex.I + p.2)‖ ≤ ε * 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left h6 hε.le
  have h9 : ‖p.1‖ ≤ ‖cpl ε p‖ + ‖(ε : ℂ) * (Complex.I + p.2)‖ := by
    conv_lhs => rw [h7]
    exact norm_sub_le _ _
  linarith

variable {μ : Measure ℂ} {q : ℝ → ℝ}

/-- **The smooth averages of a radial function with a singularity at `0` converge.** -/
theorem tendsto_int_mol (hμ : IsAdmissibleH μ) (hq : Continuous q) (hg : LinG q)
    (hl : Integrable (fun z : ℂ => Real.log ‖z‖) μ) (h0 : ∀ᵐ z ∂μ, z ≠ 0) {e : ℕ → ℝ} (he : ∀ n, 0 < e n ∧ e n ≤ 1)
    (he0 : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, q (Real.log ‖z‖) ∂mol μ (e n)) atTop (𝓝 (∫ z, q (Real.log ‖z‖) ∂μ)) := by
  have hfin := hμ.1
  obtain ⟨R, -, hR⟩ := S10.adm_bdd hμ
  have hm : Measurable fun z : ℂ => q (Real.log ‖z‖) := hq.measurable.comp (Real.measurable_log.comp measurable_norm)
  have e1 : ∀ n, ∫ z, q (Real.log ‖z‖) ∂mol μ (e n) = ∫ p, q (Real.log ‖cpl (e n) p‖) ∂μ.prod beta := fun n => by
    unfold S10.mol
    exact integral_map (measurable_cpl _).aemeasurable hm.aestronglyMeasurable
  have e2 : ∫ z, q (Real.log ‖z‖) ∂μ = ∫ p, q (Real.log ‖p.1‖) ∂μ.prod beta := by
    have h1 : (μ.prod beta).map Prod.fst = μ := (measurePreserving_fst (μ := μ) (ν := beta)).map_eq
    have h2 := integral_map (μ := μ.prod beta) (f := fun z : ℂ => q (Real.log ‖z‖)) measurable_fst.aemeasurable hm.aestronglyMeasurable
    rw [h1] at h2
    exact h2
  simp_rw [e1]
  rw [e2]
  obtain ⟨K, M, hM, hb⟩ := hg (Real.log (|R| + 2))
  have a1 : ∀ᵐ p ∂μ.prod beta, (0 ≤ p.1.im ∧ ‖p.1‖ ≤ R) ∧ p.1 ≠ 0 :=
    (measurePreserving_fst (μ := μ) (ν := beta)).quasiMeasurePreserving.ae (hR.and h0)
  have a2 : ∀ᵐ p ∂μ.prod beta, ‖p.2‖ ≤ 1 / 2 := Measure.quasiMeasurePreserving_snd.ae QuantumZipper.TReg.beta_ae_norm_le
  have hl' : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1‖) (μ.prod beta) :=
    (measurePreserving_fst (μ := μ) (ν := beta)).integrable_comp_of_integrable hl
  have hB : Integrable (fun p : ℂ × ℂ => K + M * (|Real.log ‖p.1‖| + (Real.log 5 + |Real.log (|R| + 2)|))) (μ.prod beta) :=
    (integrable_const K).add ((hl'.abs.add (integrable_const _)).const_mul M)
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hm.comp (measurable_cpl _)).aestronglyMeasurable) hB (fun n => ?_) ?_
  · filter_upwards [a1, a2] with p hp hu
    obtain ⟨⟨p1, p2⟩, p3⟩ := hp
    have n0 : 0 < ‖p.1‖ := norm_pos_iff.2 p3
    have n1 := norm_le_cpl (he n).1 p1 hu
    have n2 : 0 < ‖cpl (e n) p‖ := by linarith
    have n3 : ‖cpl (e n) p‖ ≤ |R| + 2 := by
      have h6 : ‖Complex.I + p.2‖ ≤ 2 := (norm_add_le _ _).trans (by rw [Complex.norm_I]; linarith)
      have h8 : ‖((e n : ℝ) : ℂ) * (Complex.I + p.2)‖ ≤ 1 * 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (he n).1]
        exact mul_le_mul (he n).2 h6 (norm_nonneg _) zero_le_one
      have h9 : ‖cpl (e n) p‖ ≤ ‖p.1‖ + ‖((e n : ℝ) : ℂ) * (Complex.I + p.2)‖ := norm_add_le _ _
      linarith [le_abs_self R]
    have l1 : Real.log ‖cpl (e n) p‖ ≤ Real.log (|R| + 2) := Real.log_le_log n2 n3
    have l2 : Real.log ‖p.1‖ ≤ Real.log 5 + Real.log ‖cpl (e n) p‖ := by
      rw [← Real.log_mul (by norm_num) n2.ne']
      exact Real.log_le_log n0 n1
    have l3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have l4 : |Real.log ‖cpl (e n) p‖| ≤ |Real.log ‖p.1‖| + (Real.log 5 + |Real.log (|R| + 2)|) := by
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [neg_abs_le (Real.log ‖p.1‖), abs_nonneg (Real.log (|R| + 2))]
      · linarith [le_abs_self (Real.log (|R| + 2)), abs_nonneg (Real.log ‖p.1‖)]
    rw [Real.norm_eq_abs]
    refine (hb _ l1).trans ?_
    have := mul_le_mul_of_nonneg_left l4 hM
    linarith
  · filter_upwards [a1] with p hp
    have n0 : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp.2
    have c1 : Tendsto (fun n => cpl (e n) p) atTop (𝓝 p.1) := by
      have h1 : Tendsto (fun n => p.1 + ((e n : ℝ) : ℂ) * (Complex.I + p.2)) atTop (𝓝 (p.1 + ((0 : ℝ) : ℂ) * (Complex.I + p.2))) :=
        (((Complex.continuous_ofReal.tendsto 0).comp he0).mul_const _).const_add _
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h1
      exact h1
    exact (hq.tendsto _).comp ((Real.continuousAt_log n0).tendsto.comp c1.norm)

/-- The value of a radial function at a smooth average. -/
theorem reg_molT (hμ : IsAdmissibleH μ) (q : C(ℝ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (regular hWin fun z => q (Real.log ‖z‖)) (molT μ ε) = ∫ z, q (Real.log ‖z‖) ∂mol μ ε := by
  rw [S03S2.reg_apply (S03F3.radFld_loc.1 q), ← S10.dens_molT hμ hε, S10.dens,
    integral_withDensity_eq_integral_toReal_smul (molT μ ε).continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (S10.molT_nonneg hμ hε z), smul_eq_mul]
  ring

/-- **The sample of a field plus a radial function.** -/
theorem smp_add_rad (hμ : IsAdmissibleH μ) (hl : Integrable (fun z : ℂ => Real.log ‖z‖) μ) (h0 : ∀ᵐ z ∂μ, z ≠ 0) (q : C(ℝ, ℝ))
    (hg : LinG q) {h : HField} {a : ℝ} (hc : Tendsto (fun n => h (molT μ (ep μ n))) atTop (𝓝 a)) :
    smp (h + regular hWin fun z => q (Real.log ‖z‖)) μ = a + ∫ z, q (Real.log ‖z‖) ∂μ := by
  obtain ⟨h1, h2, -⟩ := ep_spec hμ
  refine Tendsto.limUnder_eq ?_
  refine (hc.add (tendsto_int_mol hμ q.continuous hg hl h0 h1 h2)).congr fun n => ?_
  rw [S03S2.add_app, reg_molT hμ q (h1 n).1]

end MoT.S23Z
