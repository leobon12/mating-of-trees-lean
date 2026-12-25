import MoT.Num.N23_4Pieces
import MoT.Pf.S17_N17_3b

/-! # Proposition 23.4 (e): a linear map of the plane between the two curves of a resampled pair is orthogonal -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open IGBlueprint

namespace MoT.N23.Orth

/-- The average of the squared projections over the dyadic scales. -/
def avg (v : ℂ) (n : ℕ) (c : Contour) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ⟪v, (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹⟫ ^ 2

lemma measurable_eta (u : ℝ) : Measurable fun c : Contour => c.η u :=
  (measurable_pi_apply u).comp (measurable_fst.comp (comap_measurable _))

lemma measurable_avg (v : ℂ) (n : ℕ) : Measurable (avg v n) := by
  unfold avg
  refine (Finset.measurable_sum _ fun j _ => ?_).const_mul _
  exact ((((measurable_eta _).const_smul ((2 : ℝ) ^ j)).const_inner (c := v)).pow_const 2)

/-- Both marginals of a pair of conditionally independent copies are the law. -/
lemma marginals_of {Ω : Type*} (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Q : Measure (Ω × Ω)) [IsProbabilityMeasure Q]
    (indep : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T → Q.real (S ×ˢ T) =
      ∫ c, (P[S.indicator (fun _ => (1 : ℝ)) | m]) c * (P[T.indicator (fun _ => (1 : ℝ)) | m]) c ∂P) :
    Q.map Prod.fst = P ∧ Q.map Prod.snd = P := by
  have hm : m ≤ m0 := by
    by_contra h
    have e := indep univ univ MeasurableSet.univ MeasurableSet.univ
    rw [condExp_of_not_le h] at e
    simp at e
  have h1 : P[(univ : Set Ω).indicator (fun _ => (1 : ℝ)) | m] = fun _ => (1 : ℝ) := by
    rw [indicator_univ]
    exact condExp_const hm (1 : ℝ)
  have key : ∀ S : Set Ω, MeasurableSet S → ∫ c, (P[S.indicator (fun _ => (1 : ℝ)) | m]) c ∂P = P.real S := by
    intro S hS
    rw [integral_condExp hm]
    exact integral_indicator_one hS
  constructor
  · refine Measure.ext fun S hS => ?_
    have e : Q.real (S ×ˢ univ) = P.real S := by
      rw [indep S univ hS MeasurableSet.univ, h1]
      simpa using key S hS
    rw [Measure.map_apply measurable_fst hS, ← prod_univ]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e
  · refine Measure.ext fun S hS => ?_
    have e : Q.real (univ ×ˢ S) = P.real S := by
      rw [indep univ S MeasurableSet.univ hS, h1]
      simpa using key S hS
    rw [Measure.map_apply measurable_snd hS, ← univ_prod]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e

/-- A linear map of the plane whose adjoint keeps the lengths of `1`, `i` and `1 + i` is orthogonal. -/
lemma norm_eq_of_adjoint (L : ℂ →L[ℝ] ℂ)
    (h1 : ‖ContinuousLinearMap.adjoint L 1‖ ^ 2 = ‖(1 : ℂ)‖ ^ 2)
    (h2 : ‖ContinuousLinearMap.adjoint L Complex.I‖ ^ 2 = ‖Complex.I‖ ^ 2)
    (h3 : ‖ContinuousLinearMap.adjoint L (1 + Complex.I)‖ ^ 2 = ‖(1 : ℂ) + Complex.I‖ ^ 2) (z : ℂ) :
    ‖L z‖ = ‖z‖ := by
  set M := ContinuousLinearMap.adjoint L with hM
  have n3 : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]; norm_num [Complex.normSq_apply]
  have h12 : ⟪M 1, M Complex.I⟫ = 0 := by
    rw [map_add, norm_add_sq_real, h1, h2, n3, norm_one, Complex.norm_I] at h3
    linarith
  have dec : ∀ w : ℂ, w = w.re • (1 : ℂ) + w.im • Complex.I := fun w => by
    apply Complex.ext <;> simp
  have hn : ∀ w, ‖M w‖ = ‖w‖ := fun w => by
    have e : ‖M w‖ ^ 2 = ‖w‖ ^ 2 := by
      conv_lhs => rw [dec w]
      rw [map_add, map_smul, map_smul, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, h1, h2,
        real_inner_smul_left, real_inner_smul_right, h12, Complex.sq_norm w, Complex.normSq_apply]
      simp [sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e
  let N : ℂ →ₗᵢ[ℝ] ℂ := ⟨M.toLinearMap, hn⟩
  have hsur : Function.Surjective M := (N.toLinearIsometryEquiv rfl).surjective
  have hinv : ∀ a, L (M a) = a := fun a => by
    refine ext_inner_right ℝ fun b => ?_
    rw [← ContinuousLinearMap.adjoint_inner_right L (M a) b]
    exact N.inner_map_map a b
  obtain ⟨a, rfl⟩ := hsur z
  rw [hinv, hn]

end MoT.N23.Orth

namespace MoT.N23

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2)

include hγ

variable (A : Contour → ℝ → ℝ × ℝ)

/-- (e) Hence a linear plane map between the two curves is orthogonal. -/
theorem n23_4_orthogonal (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q)
    (hmix : ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ, Tendsto (fun n : ℕ => eLpNorm (fun c : Contour =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ⟪v, (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹⟫ ^ 2 - κ * ‖v‖ ^ 2) 1
      (Sfc.curveLaw γ)) atTop (𝓝 0)) :
    ∀ᵐ p ∂Q, ∀ L : ℂ →L[ℝ] ℂ, (∀ t, L (p.1.η t) = p.2.η t) → ∀ z, ‖L z‖ = ‖z‖ := by
  have hP : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have := hQ.prob
  obtain ⟨κ, hκ, hmix⟩ := hmix
  have hmix' : ∀ v : ℂ, Tendsto (fun n => eLpNorm (fun c => Orth.avg v n c - κ * ‖v‖ ^ 2) 1 (Sfc.curveLaw γ))
      atTop (𝓝 0) := hmix
  set d : ℂ → ℕ → Contour → ℝ := fun v n c => ‖Orth.avg v n c - κ * ‖v‖ ^ 2‖ with hd
  have hdm : ∀ v n, Measurable (d v n) := fun v n => ((Orth.measurable_avg v n).sub_const _).norm
  set g : ℕ → Contour → ℝ := fun n c => d 1 n c + d Complex.I n c + d (1 + Complex.I) n c with hg
  have hgm : ∀ n, Measurable (g n) := fun n => ((hdm _ n).add (hdm _ n)).add (hdm _ n)
  have hg0 : Tendsto (fun n => eLpNorm (g n - 0) 1 (Sfc.curveLaw γ)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => eLpNorm (d 1 n) 1 (Sfc.curveLaw γ) + eLpNorm (d Complex.I n) 1 (Sfc.curveLaw γ)
        + eLpNorm (d (1 + Complex.I) n) 1 (Sfc.curveLaw γ)) atTop (𝓝 0) := by
      have h := fun v => (hmix' v).congr fun n => (eLpNorm_norm (fun c => Orth.avg v n c - κ * ‖v‖ ^ 2)).symm
      have h0 := ((h 1).add (h Complex.I)).add (h (1 + Complex.I))
      rw [add_zero, add_zero] at h0
      exact h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
    rw [sub_zero]
    refine (eLpNorm_add_le ((hdm _ n).add (hdm _ n)).aestronglyMeasurable (hdm _ n).aestronglyMeasurable
      le_rfl).trans ?_
    gcongr
    exact eLpNorm_add_le (hdm _ n).aestronglyMeasurable (hdm _ n).aestronglyMeasurable le_rfl
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (μ := Sfc.curveLaw γ) (p := 1) one_ne_zero
    (fun n => (hgm n).aestronglyMeasurable) aestronglyMeasurable_zero hg0).exists_seq_tendsto_ae
  have hgood : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ v ∈ ({1, Complex.I, 1 + Complex.I} : Set ℂ),
      Tendsto (fun k => Orth.avg v (ns k) c) atTop (𝓝 (κ * ‖v‖ ^ 2)) := by
    filter_upwards [hae] with c hc v hv
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hc
    have p : ∀ w, 0 ≤ d w (ns k) c := fun w => norm_nonneg _
    change d v (ns k) c ≤ d 1 (ns k) c + d Complex.I (ns k) c + d (1 + Complex.I) (ns k) c
    rcases hv with rfl | rfl | rfl
    · linarith [p Complex.I, p (1 + Complex.I)]
    · linarith [p 1, p (1 + Complex.I)]
    · linarith [p 1, p Complex.I]
  have hall : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ v : ℂ,
      Tendsto (fun k => Orth.avg v (ns k) c) atTop
        (𝓝 (v.re ^ 2 * (κ * ‖(1 : ℂ)‖ ^ 2) + v.im ^ 2 * (κ * ‖Complex.I‖ ^ 2)
          + v.re * v.im * (κ * ‖(1 : ℂ) + Complex.I‖ ^ 2 - κ * ‖(1 : ℂ)‖ ^ 2 - κ * ‖Complex.I‖ ^ 2))) := by
    filter_upwards [hgood] with c hc v
    have h1 := hc 1 (by simp)
    have h2 := hc Complex.I (by simp)
    have h3 := hc (1 + Complex.I) (by simp)
    refine (((h1.const_mul (v.re ^ 2)).add (h2.const_mul (v.im ^ 2))).add
      (((h3.sub h1).sub h2).const_mul (v.re * v.im))).congr fun k => ?_
    simp only [Orth.avg, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  obtain ⟨hm1, hm2⟩ := Orth.marginals_of (MeasurableSpace.comap (code A) inferInstance) (Sfc.curveLaw γ) Q hQ.indep
  have a1 := ae_of_ae_map (μ := Q) measurable_fst.aemeasurable (hm1.symm ▸ hgood)
  have a2 := ae_of_ae_map (μ := Q) measurable_snd.aemeasurable (hm2.symm ▸ hgood)
  have a3 := ae_of_ae_map (μ := Q) measurable_fst.aemeasurable (hm1.symm ▸ hall)
  filter_upwards [a1, a2, a3] with p h1 h2 h3 L hL
  have key : ∀ w ∈ ({1, Complex.I, 1 + Complex.I} : Set ℂ), ‖ContinuousLinearMap.adjoint L w‖ ^ 2 = ‖w‖ ^ 2 := by
    intro w hw
    have e : (fun k => Orth.avg w (ns k) p.2) = fun k => Orth.avg (ContinuousLinearMap.adjoint L w) (ns k) p.1 := by
      funext k
      simp only [Orth.avg]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [ContinuousLinearMap.adjoint_inner_left, map_smul, hL]
    have t2 := h2 w hw
    rw [e] at t2
    have u := tendsto_nhds_unique (h3 (ContinuousLinearMap.adjoint L w)) t2
    have q : ∀ v : ℂ, v.re ^ 2 * (κ * ‖(1 : ℂ)‖ ^ 2) + v.im ^ 2 * (κ * ‖Complex.I‖ ^ 2)
        + v.re * v.im * (κ * ‖(1 : ℂ) + Complex.I‖ ^ 2 - κ * ‖(1 : ℂ)‖ ^ 2 - κ * ‖Complex.I‖ ^ 2)
        = κ * ‖v‖ ^ 2 := fun v => by
      have n3 : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
        rw [Complex.sq_norm]; norm_num [Complex.normSq_apply]
      rw [n3, norm_one, Complex.norm_I, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [q] at u
    exact mul_left_cancel₀ hκ.ne' u
  exact Orth.norm_eq_of_adjoint L (key 1 (by simp)) (key _ (by simp)) (key _ (by simp))

end MoT.N23
