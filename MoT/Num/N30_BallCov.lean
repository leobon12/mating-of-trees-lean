import MoT.Num.N30_Kahane

/-!
# The covariance of the approximations on a ball

`cov_low`: a field with the covariance `-log|z-w| + g`, `g` continuous; the covariance of its approximations at the points of
`B(z,r)` is at least `γ² (v - log 4r)`, if `g ≥ v` on `B(z,2r)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.Anc MoT.S03F1 MoT.S03A1B MoT.S03A2 MoT.S03A5

variable {γ : ℝ} {U : Window} {g : ℂ → ℂ → ℝ} {μ : Measure (Fld U)}

/-- The average of the kernel over two small profiles. -/
theorem pair_low (hg : Cts U g) {φ ψ : Test U} (h1 : ∀ z, 0 ≤ φ z) (h2 : ∀ z, 0 ≤ ψ z) (m1 : ∫ z, φ z = 1) (m2 : ∫ z, ψ z = 1) {z : ℂ} {r v : ℝ}
    (hv : ∀ a ∈ Metric.closedBall z (2 * r) ∩ points U, ∀ b ∈ Metric.closedBall z (2 * r) ∩ points U, v ≤ g a b)
    (s1 : ∀ a, φ a ≠ 0 → a ∈ Metric.closedBall z (2 * r) ∩ points U) (s2 : ∀ a, ψ a ≠ 0 → a ∈ Metric.closedBall z (2 * r) ∩ points U) :
    v - Real.log (4 * r) ≤ pair (lk 0 (sy U g)) φ ψ := by
  have hK := ker_lk hg 0
  rw [pair_prod hK]
  have i1 : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have i2 : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have e : ∫ p : ℂ × ℂ, (v - Real.log (4 * r)) * (φ p.1 * ψ p.2) ∂(volume.prod volume) = v - Real.log (4 * r) := by
    rw [integral_const_mul, integral_prod_mul, m1, m2]; ring
  rw [← e]
  refine integral_mono_ae ((i1.mul_prod i2).const_mul _) (hK.int φ ψ) ?_
  have hd : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), p.1 ≠ p.2 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun a => ?_)
    · exact (measurableSet_eq_fun measurable_fst measurable_snd).compl
    · have : volume ({a} : Set ℂ) = 0 := measure_singleton a
      exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun b hb h => hb h.symm
  filter_upwards [hd] with p hp
  by_cases n1 : φ p.1 = 0
  · simp [n1]
  by_cases n2 : ψ p.2 = 0
  · simp [n2]
  have a1 := s1 _ n1
  have a2 := s2 _ n2
  have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  have hle : ‖p.1 - p.2‖ ≤ 4 * r := by
    have := dist_triangle_right p.1 p.2 z
    rw [dist_eq_norm] at this
    linarith [Metric.mem_closedBall.1 a1.1, Metric.mem_closedBall.1 a2.1]
  have hl := Real.log_le_log hpos hle
  have hs : v ≤ sy U g p.1 p.2 := by
    rw [sy_eq a1.2 a2.2]; linarith [hv _ a1 _ a2, hv _ a2 _ a1]
  have hk : v - Real.log (4 * r) ≤ lk 0 (sy U g) p.1 p.2 := by unfold lk; linarith
  show _ ≤ lk 0 (sy U g) p.1 p.2 * φ p.1 * ψ p.2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (mul_nonneg (h1 _) (h2 _))

/-- **The covariance of the approximants on a ball.** -/
theorem cov_low (hg : Cont2 g (points U)) (H : IsGaussField U (bulkKer g) μ) {K : Set ℂ} {z : ℂ} {r v s₀ : ℝ} (hr : 0 < r)
    (hK : Metric.closedBall z (2 * r) ⊆ points U) (hzK : Metric.ball z r ⊆ K)
    (hv : ∀ a ∈ Metric.closedBall z (2 * r), ∀ b ∈ Metric.closedBall z (2 * r), v ≤ g a b)
    {Y : ℝ × ℂ → Fld U → ℝ} {m : ℝ × ℂ → ℝ} 
    (hd : ∀ s ≥ s₀, ∀ t ∈ K, ∀ h, ENNReal.ofReal (areaDens γ h s t) = ENNReal.ofReal (m (s, t)) * wk Y μ (s, t) h) :
    ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ s' ≥ s₁, ∀ t ∈ Metric.ball z r, ∀ u ∈ Metric.ball z r,
      γ ^ 2 * (v - Real.log (4 * r)) ≤ covK Y μ (s, t) (s', u) := by
  obtain ⟨s₂, hs₂⟩ := small_scale hr
  refine ⟨max s₀ s₂, fun s hs s' hs' t ht u hu => ?_⟩
  have hP := H.1
  have H' : IsGauss U (lk 0 g) μ id := by rw [lk_zero]; exact isGauss_id.2 H
  have key : ∀ s ≥ max s₀ s₂, ∀ t ∈ Metric.ball z r, Metric.closedBall t (Real.exp (-s)) ⊆ Metric.closedBall z (2 * r) := by
    intro s hs t ht w hw
    have h1 := hs₂ s ((le_max_right _ _).trans hs)
    have h2 := dist_triangle w t z
    have h3 := Real.exp_pos (-s)
    rw [Metric.mem_closedBall] at hw ⊢; rw [Metric.mem_ball] at ht; linarith
  -- the tests
  have T : ∀ s ≥ max s₀ s₂, ∀ t ∈ Metric.ball z r, (asTest U (atScale bulkBump t s) : ℂ → ℝ) = atScale bulkBump t s := fun s hs t ht => by
    have hf : ∀ t' ∈ ({t} : Set ℂ), ∀ s' ≥ s, ∀ z ∈ tsupport bulkBump, (id t') + Real.exp (-s') • z ∈ points U := by
      rintro t' rfl s' hs' w hw
      refine hK (key s hs t' ht ?_)
      have h1 : ‖w‖ ≤ 1 := closure_minimal (t := {z : ℂ | ‖z‖ ≤ 1}) (fun w hw => by
        by_contra h; exact hw (S03A1A.isMoll_bulkBump.supp w (not_le.1 h).le)) (isClosed_le (by fun_prop) continuous_const) hw
      rw [mem_closedBall_iff_norm, id, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have := Real.exp_le_exp.2 (neg_le_neg hs')
      nlinarith [Real.exp_pos (-s'), norm_nonneg w]
    have hA : Adm U (id : ℂ → ℂ) {t} s bulkBump := ⟨S03A1A.isMoll_bulkBump.smooth, dns_bulk.comp, hf⟩
    have := hA.coe (t := t) rfl le_rfl
    unfold tst at this
    rwa [ite_eq_left (mem_singleton t)] at this
  have F : ∀ s ≥ max s₀ s₂, ∀ t ∈ Metric.ball z r, ∃ k : ℝ, ∀ h, Y (s, t) h = Yp γ id (asTest U (atScale bulkBump t s)) h + k := by
    intro s hs t ht
    have h1 : ∀ h : Fld U, 0 < areaDens γ h s t := fun h => by
      unfold areaDens; rw [ite_eq_left ((key s hs t ht).trans hK)]; positivity
    have h2 : ∀ h : Fld U, areaDens γ h s t = m (s, t) * Real.exp (Y (s, t) h - covK Y μ (s, t) (s, t) / 2) := fun h => by
      have h3 := hd s ((le_max_left _ _).trans hs) t (hzK ht) h
      unfold wk ex at h3
      rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le] at h3
      have h4 : 0 < ENNReal.ofReal (areaDens γ h s t) := ENNReal.ofReal_pos.2 (h1 h)
      rw [h3] at h4
      exact (ENNReal.ofReal_eq_ofReal_iff (h1 h).le (ENNReal.ofReal_pos.1 h4).le).1 h3
    have hm : 0 < m (s, t) := by
      have := h1 0; rw [h2 0] at this; exact pos_of_mul_pos_left this (Real.exp_pos _).le
    refine ⟨-(γ ^ 2 / 2) * (s + logEnergy bulkBump) - Real.log (m (s, t)) + covK Y μ (s, t) (s, t) / 2, fun h => ?_⟩
    have h3 := congrArg Real.log (h2 h)
    rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
    unfold areaDens at h3
    rw [ite_eq_left ((key s hs t ht).trans hK), ← Real.exp_add, Real.log_exp] at h3
    unfold Yp; simp only [id]; linarith
  obtain ⟨k, hk⟩ := F s hs t ht
  obtain ⟨k', hk'⟩ := F s' hs' u hu
  have e1 : covK Y μ (s, t) (s', u) = covK (Yp γ id) μ (asTest U (atScale bulkBump t s)) (asTest U (atScale bulkBump u s')) := by
    have a1 : Y (s, t) = fun h => Yp γ id (asTest U (atScale bulkBump t s)) h + k := funext hk
    have a2 : Y (s', u) = fun h => Yp γ id (asTest U (atScale bulkBump u s')) h + k' := funext hk'
    have i : ∀ φ : Test U, Integrable (Yp γ id φ) μ := fun φ => ((gauss_Yp hg H').hasGaussianLaw_eval φ).integrable
    unfold covK
    rw [a1, a2, covariance_add_const_left (i _), covariance_add_const_right (i _)]
  rw [e1, covK_Yp hg H']
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have M : ∀ (x : ℂ) (s : ℝ), ∫ w, atScale bulkBump x s w = 1 := fun x s => by
    have := S03A1B.integral_atScale bulkBump x s fun _ => 1
    simpa [dns_bulk.mass] using this
  have P : ∀ (x : ℂ) (s : ℝ) (w : ℂ), 0 ≤ atScale bulkBump x s w := fun x s w => mul_nonneg (by positivity) (dns_bulk.nonneg _)
  have S : ∀ s ≥ max s₀ s₂, ∀ t ∈ Metric.ball z r, ∀ a, atScale bulkBump t s a ≠ 0 → a ∈ Metric.closedBall z (2 * r) ∩ points U := by
    intro s hs t ht a ha
    have h1 : bulkBump ((Real.exp s : ℂ) * (a - t)) ≠ 0 := fun h => ha (by unfold atScale; rw [h, mul_zero])
    have h2 := dns_bulk.supp _ h1
    have h4 : ‖(Real.exp s : ℂ) * (a - t)‖ ≤ 1 := by
      by_contra h; exact h1 (S03A1A.isMoll_bulkBump.supp _ (not_le.1 h).le)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h4
    have h5 : a ∈ Metric.closedBall t (Real.exp (-s)) := by
      rw [mem_closedBall_iff_norm, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]; linarith
    exact ⟨key s hs t ht h5, hK (key s hs t ht h5)⟩
  refine pair_low hg (z := z) (r := r) ?_ ?_ ?_ ?_ (fun a ha b hb => hv a ha.1 b hb.1) ?_ ?_
  · rw [T s hs t ht]; exact P _ _
  · rw [T s' hs' u hu]; exact P _ _
  · rw [T s hs t ht]; exact M _ _
  · rw [T s' hs' u hu]; exact M _ _
  · rw [T s hs t ht]; exact S s hs t ht
  · rw [T s' hs' u hu]; exact S s' hs' u hu

end MoT.N30
