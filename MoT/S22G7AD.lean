import MoT.S22G7AA
import MoT.S04L5G

/-!
# 22.G7a, part D: the area of finitely many disks

On a compact set `K` of the half-plane with `|log|z|| ≤ t` a radial path bounded by `M` on `[-t,t]` changes the area by a factor at least `e^{-γM}` (`area_ge`); the area
of a disk for the lateral field is positive, so bounded below with probability close to one (`small_area`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S22G7A

open Anc S04L4 S04L5 S03S2

variable {γ : ℝ}

theorem ae_area (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField hWin latH, Sk03.AreaGood γ (latField γ Y) :=
  ae_of_ae_map (measurable_latField γ).aemeasurable ((MoT.Sk03.A2a_of hγ (edge_lat γ).1).mono fun _ h => h.1)

theorem measurable_area (γ : ℝ) {K : Set ℂ} (hK : MeasurableSet K) : Measurable fun h : HField => qArea γ h K :=
  (Measure.measurable_coe hK).comp ((MoT.S03A2M.choice_borel γ).1 hWin).1

/-- A bounded radial path. -/
theorem area_ge (hγ : γ ∈ Ioo 0 2) {Y : HField} (hY : Sk03.AreaGood γ (latField γ Y)) {f : C(ℝ, ℝ)} (hf : Tme f) {K : Set ℂ}
    (hK : MeasurableSet K) {t M : ℝ} (hKt : ∀ z ∈ K, |Real.log ‖z‖| ≤ t) (hM : ∀ x, |x| ≤ t → |f x| ≤ M) :
    ENNReal.ofReal (Real.exp (-(γ * M))) * qArea γ (latField γ Y) K ≤ qArea γ (fieldOf γ (f, Y)) K := by
  have hu : ContinuousOn (fun z : ℂ => f (Real.log ‖z‖)) (points hWin) := (log_cont f).mono fun z hz => half_nz hz
  have h := (MoT.S03A2M.area_add hγ hY hu).2
  rw [← rad_eq γ hf] at h
  unfold fieldOf
  rw [ite_eq_left hf, h, withDensity_apply _ hK, ← setLIntegral_const]
  refine setLIntegral_mono' hK fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 := neg_le_of_abs_le (hM _ (hKt z hz))
  show -(γ * M) ≤ γ * f (Real.log ‖z‖)
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left h1 hγ.1.le

/-- The two halves bounded up to `t`. -/
theorem two_bound {p r : HalfPath} (hG : Gd p r) {t : ℝ≥0} {M : ℝ} (hp : p ∉ Hi t M) (hr : r ∉ Hi t M) {x : ℝ} (hx : |x| ≤ t) :
    |two (p, r) x| ≤ M := by
  have key : ∀ {w : HalfPath}, w ∉ Hi t M → ∀ x : ℝ, x ≤ t → |w x.toNNReal| ≤ M := fun {w} hw x hx =>
    not_lt.1 fun h => hw ⟨_, Real.toNNReal_le_iff_le_coe.2 hx, h⟩
  rcases le_total 0 x with h | h
  · rw [two_nonneg hG.r0 h]; exact key hp x ((le_abs_self x).trans hx)
  · rw [two_nonpos hG.p0 h, abs_neg]; exact key hr (-x) ((neg_le_abs x).trans hx)

/-- The areas of finitely many disks are bounded below. -/
theorem small_area (hγ : γ ∈ Ioo 0 2) {t : Set ℂ} (ht : t.Finite) {ρ : ℝ} (hρ : 0 < ρ) (hB : ∀ z ∈ t, Metric.closedBall z ρ ⊆ points hWin)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ a : ℝ, 0 < a ∧
      gaussField hWin latH {Y | ∃ z ∈ t, qArea γ (latField γ Y) (Metric.closedBall z ρ) < ENNReal.ofReal a} ≤ ε := by
  set S : ℕ → Set HField := fun n => {Y | ∃ z ∈ t, qArea γ (latField γ Y) (Metric.closedBall z ρ) < ENNReal.ofReal (1 / ((n : ℝ) + 1))} with hS
  have mS : ∀ n, MeasurableSet (S n) := fun n => by
    have e : S n = ⋃ z ∈ t, {Y | qArea γ (latField γ Y) (Metric.closedBall z ρ) < ENNReal.ofReal (1 / ((n : ℝ) + 1))} := by ext Y; simp [hS]
    rw [e]
    exact ht.measurableSet_biUnion fun z _ => measurableSet_lt
      ((measurable_area γ Metric.isClosed_closedBall.measurableSet).comp (measurable_latField γ)) measurable_const
  have hanti : Antitone S := fun a b hab Y ⟨z, hz, h⟩ =>
    ⟨z, hz, h.trans_le (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by have : (a : ℝ) ≤ b := Nat.cast_le.2 hab; linarith)))⟩
  have h := tendsto_measure_iInter_atTop (μ := gaussField hWin latH) (fun n => (mS n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hpos : ∀ᵐ Y ∂gaussField hWin latH, ∀ z ∈ t, 0 < qArea γ (latField γ Y) (Metric.closedBall z ρ) := by
    filter_upwards [ae_of_ae_map (measurable_latField γ).aemeasurable ((S03A5.diffuse_support hγ).1 hWin _ (edge_lat γ).1)] with Y hY z hz
    exact (hY.2 (Metric.ball z ρ) (Metric.ball_subset_closedBall.trans (hB z hz)) Metric.isOpen_ball ⟨z, Metric.mem_ball_self hρ⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have e : gaussField hWin latH (⋂ n, S n) = 0 := by
    refine measure_mono_null (t := {Y | ¬ ∀ z ∈ t, 0 < qArea γ (latField γ Y) (Metric.closedBall z ρ)}) (fun Y hY hp => ?_) (ae_iff.1 hpos)
    have h1 : ∀ z ∈ t, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ qArea γ (latField γ Y) (Metric.closedBall z ρ) := fun z hz => by
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [ENNReal.ofReal_zero] at h2
      exact (h2.eventually (gt_mem_nhds (hp z hz))).mono fun n hn => hn.le
    obtain ⟨n, hn⟩ := ((ht.eventually_all).2 h1).exists
    obtain ⟨z, hz, h3⟩ := mem_iInter.1 hY n
    exact absurd h3 (not_lt.2 (hn z hz))
  rw [e] at h
  obtain ⟨n, hn⟩ := (h.eventually (ge_mem_nhds hε)).exists
  exact ⟨_, by positivity, hn⟩

end MoT.S22G7A
