import MoT.S02CEA
import MoT.S04L1A

/-!
# 2.coneExc.swap, part B: planar Wiener measure is invariant under reflections

`refl θ y = e^{iθ} conj y` is the reflection of the plane at the line of angle `θ/2`. `wienerC` is invariant: the two coordinates of the
reflected path are a centred Gaussian family with the same covariances.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.S02CE

/-- The reflection of the plane which exchanges the rays of angle `0` and `θ`. -/
def refl (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (rotation (Circle.exp θ))

lemma refl_apply (θ : ℝ) (y : ℂ) : refl θ y = Complex.exp (θ * Complex.I) * (starRingEnd ℂ) y := by
  simp [refl, rotation_apply]

lemma refl_re (θ : ℝ) (y : ℂ) : (refl θ y).re = Real.cos θ * y.re + Real.sin θ * y.im := by
  rw [refl_apply, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

lemma refl_im (θ : ℝ) (y : ℂ) : (refl θ y).im = Real.sin θ * y.re - Real.cos θ * y.im := by
  rw [refl_apply, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  ring

/-- The reflection of a path. -/
def reflC (θ : ℝ) (x : C(ℝ≥0, ℂ)) : C(ℝ≥0, ℂ) := (⟨refl θ, (refl θ).continuous⟩ : C(ℂ, ℂ)).comp x

@[simp] lemma reflC_apply (θ : ℝ) (x : C(ℝ≥0, ℂ)) (u : ℝ≥0) : reflC θ x u = refl θ (x u) := rfl

lemma measurable_reflC (θ : ℝ) : Measurable (reflC θ) := (ContinuousMap.continuous_postcomp _).measurable

/-- The two coordinates. -/
def coo (p : ℝ≥0 × Bool) (w : HalfPath × HalfPath) : ℝ := bif p.2 then w.1 p.1 else w.2 p.1

/-- The reflection of a pair of paths. -/
def mix (c s : ℝ) (w : HalfPath × HalfPath) : HalfPath × HalfPath := (c • w.1 + s • w.2, s • w.1 - c • w.2)

lemma measurable_mix (c s : ℝ) : Measurable (mix c s) := by
  have : Continuous (mix c s) := by unfold mix; fun_prop
  exact this.measurable

lemma measurable_coo (p : ℝ≥0 × Bool) : Measurable (coo p) := by
  obtain ⟨t, b⟩ := p
  cases b
  · exact (ContinuousMap.measurable_eval t).comp measurable_snd
  · exact (ContinuousMap.measurable_eval t).comp measurable_fst

/-- Two independent Wiener paths. -/
abbrev WW : Measure (HalfPath × HalfPath) := Lev.wiener.prod Lev.wiener

lemma pre_fst : IsPreBrownianReal (fun t (w : HalfPath × HalfPath) => w.1 t) WW :=
  ⟨fun I => (S04L1.isPreBrownianReal_wiener.hasLaw I).comp measurePreserving_fst.hasLaw⟩

lemma pre_snd : IsPreBrownianReal (fun t (w : HalfPath × HalfPath) => w.2 t) WW :=
  ⟨fun I => (S04L1.isPreBrownianReal_wiener.hasLaw I).comp measurePreserving_snd.hasLaw⟩

lemma indep_pair : IndepFun (fun (w : HalfPath × HalfPath) (t : ℝ≥0) => w.1 t) (fun w t => w.2 t) WW :=
  indepFun_prod S04L1.measurable_coe S04L1.measurable_coe

lemma gauss_coo : IsGaussianProcess coo WW := by
  classical
  refine ⟨fun I => ?_⟩
  let J : Finset ℝ≥0 := I.image Prod.fst
  have h := IndepFun.hasGaussianLaw (pre_fst.isGaussianProcess.hasGaussianLaw J) (pre_snd.isGaussianProcess.hasGaussianLaw J)
    (indep_pair.comp (φ := fun f : ℝ≥0 → ℝ => J.restrict f) (ψ := fun f : ℝ≥0 → ℝ => J.restrict f)
      (Finset.measurable_restrict J) (Finset.measurable_restrict J))
  let pr : I → J := fun i => ⟨i.1.1, Finset.mem_image_of_mem _ i.2⟩
  let L : ((J → ℝ) × (J → ℝ)) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
    bif i.1.2 then (ContinuousLinearMap.proj (pr i)).comp (ContinuousLinearMap.fst ℝ _ _)
      else (ContinuousLinearMap.proj (pr i)).comp (ContinuousLinearMap.snd ℝ _ _)
  refine (h.map_fun L).congr (Eventually.of_forall fun w => funext fun i => ?_)
  obtain ⟨⟨t, b⟩, hi⟩ := i
  cases b <;> rfl

lemma memLp_coo (p : ℝ≥0 × Bool) : MemLp (coo p) 2 WW := (gauss_coo.hasGaussianLaw_eval p).memLp_two

lemma mean_coo (p : ℝ≥0 × Bool) : ∫ w, coo p w ∂WW = 0 := by
  obtain ⟨t, b⟩ := p
  cases b
  · exact pre_snd.integral_eval t
  · exact pre_fst.integral_eval t

lemma cov_coo (p q : ℝ≥0 × Bool) : cov[coo p, coo q; WW] = if p.2 = q.2 then ((min p.1 q.1 : ℝ≥0) : ℝ) else 0 := by
  obtain ⟨t, b⟩ := p
  obtain ⟨r, b'⟩ := q
  have h0 : ∀ t r, cov[coo (t, true), coo (r, false); WW] = 0 := fun t r =>
    (indep_pair.comp (measurable_pi_apply t) (measurable_pi_apply r)).covariance_eq_zero (memLp_coo (t, true)) (memLp_coo (r, false))
  cases b <;> cases b'
  · exact pre_snd.covariance_eval t r
  · rw [covariance_comm]; exact h0 r t
  · exact h0 t r
  · exact pre_fst.covariance_eval t r

lemma coo_mix (c s : ℝ) (p : ℝ≥0 × Bool) : (fun w => coo p (mix c s w)) =
    (bif p.2 then c else s) • coo (p.1, true) + (bif p.2 then s else -c) • coo (p.1, false) := by
  obtain ⟨t, b⟩ := p
  funext w
  cases b
  · show s * w.1 t - c * w.2 t = s * w.1 t + -c * w.2 t; ring
  · rfl

lemma gauss_mix (c s : ℝ) : IsGaussianProcess (fun p w => coo p (mix c s w)) WW := by
  classical
  refine gauss_coo.of_isGaussianProcess fun p => ⟨{(p.1, true), (p.1, false)},
    (bif p.2 then c else s) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({(p.1, true), (p.1, false)} : Finset (ℝ≥0 × Bool)) => ℝ)
        ⟨(p.1, true), by simp⟩ +
      (bif p.2 then s else -c) • ContinuousLinearMap.proj ⟨(p.1, false), by simp⟩, fun w => ?_⟩
  exact congrFun (coo_mix c s p) w

/-- Every event of a pair of paths is an event of its coordinates. -/
lemma exists_coo {A : Set (HalfPath × HalfPath)} (hA : MeasurableSet A) :
    ∃ D : Set (ℝ≥0 × Bool → ℝ), MeasurableSet D ∧ (fun w p => coo p w) ⁻¹' D = A := by
  have hι : (Prod.instMeasurableSpace : MeasurableSpace (HalfPath × HalfPath)) =
      MeasurableSpace.comap (fun w : HalfPath × HalfPath => ((fun u => w.1 u : ℝ≥0 → ℝ), (fun u => w.2 u : ℝ≥0 → ℝ)))
        Prod.instMeasurableSpace := by
    have h := measurableSpace_paths ℝ
    unfold Prod.instMeasurableSpace MeasurableSpace.prod
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact congrArg₂ _ ((congrArg (MeasurableSpace.comap Prod.fst) h).trans MeasurableSpace.comap_comp)
      ((congrArg (MeasurableSpace.comap Prod.snd) h).trans MeasurableSpace.comap_comp)
  rw [hι] at hA
  obtain ⟨D, hD, rfl⟩ := hA
  have hg : Measurable fun f : ℝ≥0 × Bool → ℝ => ((fun u => f (u, true) : ℝ≥0 → ℝ), (fun u => f (u, false) : ℝ≥0 → ℝ)) :=
    (measurable_pi_iff.2 fun u => measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun u => measurable_pi_apply _)
  exact ⟨_, hg hD, rfl⟩

lemma map_mix {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : WW.map (mix c s) = WW := by
  have m1 : Measurable fun (w : HalfPath × HalfPath) (p : ℝ≥0 × Bool) => coo p w := measurable_pi_iff.2 measurable_coo
  have m2 : Measurable fun (w : HalfPath × HalfPath) (p : ℝ≥0 × Bool) => coo p (mix c s w) := m1.comp (measurable_mix c s)
  have key : WW.map (fun w p => coo p (mix c s w)) = WW.map fun w p => coo p w := by
    refine (map_eq_iff_forall_finset_map_restrict_eq m2.aemeasurable m1.aemeasurable).2 fun I =>
      LQGMetric.KilledHeat.map_restrict_eq_of_gaussian (gauss_mix c s) gauss_coo (fun p => ?_) (fun p q => ?_) I
    · rw [mean_coo, coo_mix]
      show ∫ w, ((bif p.2 then c else s) * coo (p.1, true) w + (bif p.2 then s else -c) * coo (p.1, false) w) ∂WW = 0
      rw [integral_add (((memLp_coo _).integrable one_le_two).const_mul _) (((memLp_coo _).integrable one_le_two).const_mul _),
        integral_const_mul, integral_const_mul, mean_coo, mean_coo, mul_zero, mul_zero, add_zero]
    · have L : ∀ (a : ℝ) (p : ℝ≥0 × Bool), MemLp (a • coo p) 2 WW := fun a p => (memLp_coo p).const_smul a
      rw [coo_mix, coo_mix, covariance_add_left (L _ _) (L _ _) ((L _ _).add (L _ _)), covariance_add_right (L _ _) (L _ _) (L _ _),
        covariance_add_right (L _ _) (L _ _) (L _ _)]
      simp only [covariance_smul_left, covariance_smul_right, cov_coo]
      obtain ⟨t, b⟩ := p
      obtain ⟨r, b'⟩ := q
      cases b <;> cases b' <;> simp
      · linear_combination (min (t : ℝ) r) * h
      · ring
      · ring
      · linear_combination (min (t : ℝ) r) * h
  refine Measure.ext fun A hA => ?_
  obtain ⟨D, hD, rfl⟩ := exists_coo hA
  have := congrArg (fun μ => μ D) key
  simp only [Measure.map_apply m2 hD, Measure.map_apply m1 hD] at this
  rw [Measure.map_apply (measurable_mix c s) (m1 hD)]
  exact this

/-- The complex path of a pair of paths. -/
def toCx (w : HalfPath × HalfPath) : C(ℝ≥0, ℂ) := toC fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I

lemma toCx_apply (w : HalfPath × HalfPath) (t : ℝ≥0) : toCx w t = (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I :=
  toC_apply (f := fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I) (by fun_prop) t

lemma measurable_toCx : Measurable toCx := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [toCx_apply]
  exact (show Continuous fun w : HalfPath × HalfPath => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I by fun_prop).measurable

instance : IsProbabilityMeasure wienerC :=
  (Measure.isProbabilityMeasure_map_iff (μ := WW) measurable_toCx.aemeasurable).2 inferInstance

/-- **Planar Wiener measure is invariant under reflections.** -/
theorem map_reflC (θ : ℝ) : wienerC.map (reflC θ) = wienerC := by
  have e : reflC θ ∘ toCx = toCx ∘ mix (Real.cos θ) (Real.sin θ) := by
    funext w
    ext t
    rw [Function.comp_apply, Function.comp_apply, reflC_apply, toCx_apply, toCx_apply]
    apply Complex.ext
    · rw [refl_re]; simp [mix, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    · rw [refl_im]; simp [mix, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  show (WW.map toCx).map (reflC θ) = WW.map toCx
  rw [Measure.map_map (measurable_reflC θ) measurable_toCx, e, ← Measure.map_map measurable_toCx (measurable_mix _ _),
    map_mix (Real.cos_sq_add_sin_sq θ)]

end MoT.S02CE
