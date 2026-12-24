import IGBlueprint.S32Contour
import IGBlueprint.S76QuantumData
import InteractingSLE.Foundations.Brownian.Existence
import MoT.Pf.S02_C0b
import MoT.SfcTree

/-!
# Piece 31.B1, part H: the pair of lengths as a planar Brownian motion

`planar_of_pair`: the two-sided pair of the section on cones, read from the time zero on, is a planar Brownian motion in the sense of Section 2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S31B1

open MoT.Lev MoT.Pf.S02_C0

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {σ r : ℝ} {Z : ℝ → Ω → ℝ × ℝ}

theorem pair_gauss (h : Sfc.BrownianPair σ r Z P) {t : ℝ} (ht : 0 ≤ t) : HasGaussianLaw (Z t) P := by
  have := h.prob
  have h1 : HasGaussianLaw (fun x => Z t x - Z 0 x) P := by
    refine ⟨((h.meas t).sub (h.meas 0)), isGaussian_of_map_eq_gaussianReal fun L =>
      ⟨0, ((t - 0) * (σ ^ 2 * (L (1, 0) ^ 2 + 2 * r * L (1, 0) * L (0, 1) + L (0, 1) ^ 2))).toNNReal, ?_⟩⟩
    have e : ∀ z : ℝ × ℝ, L z = L (1, 0) * z.1 + L (0, 1) * z.2 := fun z => by
      have : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    change Measure.map L (Measure.map (Z t - Z 0) P) = _
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable ((h.meas t).sub (h.meas 0)), ← h.law 0 t ht (L (1, 0)) (L (0, 1))]
    congr 1; funext x; exact e _
  exact h1.congr (h.zero.mono fun x hx => by simp [hx])

theorem planar_of_pair (h : Sfc.BrownianPair σ r Z P) (hr : |r| ≤ 1) : IsPlanarBM σ r (fun (t : ℝ≥0) x => Z t x) P := by
  have := h.prob
  have hi : HasIndepIncrements (fun (t : ℝ≥0) x => Z t x) P := fun n t ht => h.indep n (fun i => (t i : ℝ)) fun i j hij => NNReal.coe_le_coe.2 (ht hij)
  have hg : ∀ t : ℝ≥0, HasGaussianLaw (Z t) P := fun t => pair_gauss h t.2
  have hcm : ∀ b, Measurable (cr b) := fun b => (cr b).continuous.measurable
  have hgc : ∀ (b : Bool) (t : ℝ≥0), HasGaussianLaw (fun x => cr b (Z t x)) P := fun b t => (hg t).map (cr b)
  have hL : ∀ (b : Bool) (t : ℝ≥0), MemLp (fun x => cr b (Z t x)) 2 P := fun b t => (hgc b t).memLp_two
  have hv : ∀ (a b : ℝ) (t : ℝ≥0), Var[fun x => a * (Z t x).1 + b * (Z t x).2; P] = t * (σ ^ 2 * (a ^ 2 + 2 * r * a * b + b ^ 2)) := fun a b t => by
    have h1 := h.variance hr a b (s := 0) (t := t) t.2
    rw [sub_zero] at h1
    rw [← h1]
    refine variance_congr (h.zero.mono fun x hx => ?_)
    simp [hx]
  have hmean : ∀ (b : Bool) (t : ℝ≥0), ∫ x, cr b (Z t x) ∂P = 0 := fun b t => by
    have h1 : ∀ a b : ℝ, ∫ x, (a * (Z t x - Z 0 x).1 + b * (Z t x - Z 0 x).2) ∂P = 0 := fun a b => by
      have hm : AEMeasurable (fun x => a * (Z t x - Z 0 x).1 + b * (Z t x - Z 0 x).2) P := by
        have := (h.meas t).sub (h.meas 0)
        exact (this.fst.const_mul a).add (this.snd.const_mul b)
      have h2 := integral_map (μ := P) hm (f := fun y : ℝ => y) aestronglyMeasurable_id
      rw [← h2, h.law 0 t t.2 a b]; exact integral_id_gaussianReal
    cases b
    · refine (integral_congr_ae ?_).trans (h1 0 1); filter_upwards [h.zero] with x hx; simp [cr, hx]
    · refine (integral_congr_ae ?_).trans (h1 1 0); filter_upwards [h.zero] with x hx; simp [cr, hx]
  refine isPlanarBM_of_cov (hi.isGaussianProcess hg (by simpa using h.zero)) hmean ?_ (h.cont.mono fun x hx => hx.comp NNReal.continuous_coe)
  have key : ∀ b b' (s t : ℝ≥0), s ≤ t → cov[fun x => cr b (Z s x), fun x => cr b' (Z t x); P] = kc r b b' * σ ^ 2 * s := fun b b' s t hst => by
    have h1 : IndepFun (fun x => cr b (Z s x)) (fun x => cr b' (Z t x - Z s x)) P :=
      (h.indep.indepFun_eval_sub (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hst) h.zero).comp (hcm b) (hcm b')
    have h2 : (fun x => cr b' (Z t x)) = (fun x => cr b' (Z s x)) + fun x => cr b' (Z t x - Z s x) := by
      funext x; simp only [Pi.add_apply, ← map_add, add_sub_cancel]
    have h3 : MemLp (fun x => cr b' (Z t x - Z s x)) 2 P := by
      have : (fun x => cr b' (Z t x - Z s x)) = (fun x => cr b' (Z t x)) - fun x => cr b' (Z s x) := by funext x; simp only [Pi.sub_apply, map_sub]
      rw [this]; exact (hL b' t).sub (hL b' s)
    rw [h2, covariance_add_right (hL b s) (hL b' s) h3, h1.covariance_eq_zero (hL b s) h3, add_zero]
    have v1 : Var[fun x => cr true (Z s x); P] = s * σ ^ 2 := by have := hv 1 0 s; simpa [cr] using this
    have v2 : Var[fun x => cr false (Z s x); P] = s * σ ^ 2 := by have := hv 0 1 s; simpa [cr] using this
    have v3 : cov[fun x => cr true (Z s x), fun x => cr false (Z s x); P] = r * σ ^ 2 * s := by
      have h4 := variance_add (hL true s) (hL false s)
      have h5 : Var[(fun x => cr true (Z s x)) + fun x => cr false (Z s x); P] = s * (σ ^ 2 * (1 ^ 2 + 2 * r * 1 * 1 + 1 ^ 2)) := by
        rw [← hv 1 1 s]; congr 1; funext x; simp [cr]
      rw [v1, v2, h5] at h4; linarith
    cases b <;> cases b'
    · rw [covariance_self (hL false s).aestronglyMeasurable.aemeasurable, v2]; simp [kc]; ring
    · rw [covariance_comm, v3]; simp [kc]
    · rw [v3]; simp [kc]
    · rw [covariance_self (hL true s).aestronglyMeasurable.aemeasurable, v1]; simp [kc]; ring
  intro b b' s t
  rcases le_total s t with hst | hst
  · rw [key b b' s t hst, min_eq_left (NNReal.coe_le_coe.2 hst)]
  · rw [covariance_comm, key b' b t s hst, min_eq_right (NNReal.coe_le_coe.2 hst)]
    cases b <;> cases b' <;> simp [kc]

end MoT.S31B1
