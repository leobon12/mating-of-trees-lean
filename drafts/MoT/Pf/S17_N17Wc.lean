import MoT.SrfRad
import QuantumZipper.Proofs.Probability.CameronMartin

/-!
# Node 17.N17.W, smooth shifts of Brownian motion

Adding a `C²` function `g` with `g 0 = 0` and `g' = 0` after a time `M` to a standard Brownian motion changes its law little: for every
event, `(P'(A))² ≤ e^E P(A)` and `|P'(A) - P(A)| ≤ √(e^E - 1)`, where `E = ∫₀^M -g'' g`. The proof is by Riemann sums, from the
Cameron–Martin formula for finitely many times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.Pf.S17_N17W

/-! ### From bounded continuous functions to events -/

theorem of_boundedContinuous {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (K : Set (ℝ × ℝ)) (hK : IsClosed K)
    (h : ∀ Φ : X → ℝ, Continuous Φ → (∀ x, Φ x ∈ Icc (0 : ℝ) 1) → (∫ x, Φ x ∂ν, ∫ x, Φ x ∂μ) ∈ K)
    (A : Set X) (hA : MeasurableSet A) : (ν.real A, μ.real A) ∈ K := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable X
  set m := μ + ν with hm
  have hf : MemLp (A.indicator fun _ => (1 : ℝ)) 1 m := (memLp_const 1).indicator hA
  have hex : ∀ n : ℕ, ∃ g : X →ᵇ ℝ, eLpNorm ((A.indicator fun _ => (1 : ℝ)) - (g : X → ℝ)) 1 m
      ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨g, hg, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (p := 1) ENNReal.one_ne_top
      (ε := ENNReal.ofReal (1 / ((n : ℝ) + 1))) (ENNReal.ofReal_pos.2 (by positivity)).ne'
    exact ⟨g, hg⟩
  choose g hg using hex
  set Φ : ℕ → X → ℝ := fun n x => max 0 (min 1 (g n x)) with hΦ
  have hΦc : ∀ n, Continuous (Φ n) := fun n => continuous_const.max (continuous_const.min (g n).continuous)
  have hΦ01 : ∀ n x, Φ n x ∈ Icc (0 : ℝ) 1 := fun n x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hdist : ∀ n x, |Φ n x - A.indicator (fun _ => (1 : ℝ)) x| ≤ |A.indicator (fun _ => (1 : ℝ)) x - g n x| := by
    intro n x
    have h01 : A.indicator (fun _ => (1 : ℝ)) x = 0 ∨ A.indicator (fun _ => (1 : ℝ)) x = 1 := by
      by_cases hx : x ∈ A <;> simp [hx]
    rcases h01 with h0 | h1
    · rw [h0, sub_zero, zero_sub, abs_neg, abs_of_nonneg (hΦ01 n x).1]
      exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))
    · rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hΦ01 n x).2)]
      have : min 1 (g n x) ≤ Φ n x := le_max_right _ _
      rcases le_total (g n x) 1 with hle | hle
      · rw [min_eq_right hle] at this
        exact (sub_le_sub_left this 1).trans (le_abs_self _)
      · rw [min_eq_left hle] at this
        exact (sub_nonpos.2 this).trans (abs_nonneg _)
  have key : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] → ρ ≤ m →
      Tendsto (fun n => ∫ x, Φ n x ∂ρ) atTop (𝓝 (ρ.real A)) := by
    intro ρ _ hle
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hΦi : Integrable (Φ n) ρ := by
      refine Integrable.of_bound (hΦc n).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ01 n x).1]
      exact (hΦ01 n x).2
    have hAi : Integrable (A.indicator fun _ => (1 : ℝ)) ρ := (integrable_const 1).indicator hA
    have hgi : Integrable (g n) ρ := (g n).integrable ρ
    have e : ρ.real A = ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂ρ := by
      rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
    rw [e, ← integral_sub hΦi hAi]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : ∫ x, ‖Φ n x - A.indicator (fun _ => (1 : ℝ)) x‖ ∂ρ
        ≤ ∫ x, ‖A.indicator (fun _ => (1 : ℝ)) x - g n x‖ ∂ρ := by
      refine integral_mono (hΦi.sub hAi).norm (hAi.sub hgi).norm fun x => ?_
      simpa only [Real.norm_eq_abs] using hdist n x
    refine h1.trans ?_
    have e1 := integral_norm_eq_lintegral_enorm (μ := ρ) (hAi.sub hgi).aestronglyMeasurable
    simp only [Pi.sub_apply] at e1
    rw [e1]
    have h2 : ∫⁻ x, ‖A.indicator (fun _ => (1 : ℝ)) x - g n x‖ₑ ∂ρ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      refine (lintegral_mono' hle le_rfl).trans ?_
      have := hg n
      rwa [eLpNorm_one_eq_lintegral_enorm] at this
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have h1 := key ν (Measure.le_add_left le_rfl)
  have h2 := key μ (Measure.le_add_right le_rfl)
  exact hK.mem_of_tendsto (h1.prodMk_nhds h2) (Eventually.of_forall fun n => h (Φ n) (hΦc n) (hΦ01 n))

/-! ### Laws on the space of paths are fixed by the values at the times -/

theorem halfPath_ext {μ ν : Measure HalfPath} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ.map (fun b : HalfPath => (b : ℝ≥0 → ℝ)) = ν.map (fun b : HalfPath => (b : ℝ≥0 → ℝ))) : μ = ν := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  set r : HalfPath → (D → ℝ) := fun b d => b d with hr
  have hrc : Continuous r := continuous_pi fun d => ContinuousEvalConst.continuous_eval_const (d : ℝ≥0)
  have hinj : Function.Injective r := fun b b' hbb => by
    refine DFunLike.coe_injective (Continuous.ext_on hDd b.continuous b'.continuous fun x hx => ?_)
    exact congrFun hbb ⟨x, hx⟩
  have hemb : MeasurableEmbedding r := hrc.measurableEmbedding hinj
  have hco : Measurable fun b : HalfPath => (b : ℝ≥0 → ℝ) :=
    measurable_pi_iff.2 fun t => (ContinuousEvalConst.continuous_eval_const t).measurable
  have hres : Measurable fun (f : ℝ≥0 → ℝ) (d : D) => f d := measurable_pi_iff.2 fun d => measurable_pi_apply _
  have e : μ.map r = ν.map r := by
    have := congrArg (Measure.map fun (f : ℝ≥0 → ℝ) (d : D) => f d) h
    rwa [Measure.map_map hres hco, Measure.map_map hres hco] at this
  rw [← hemb.comap_map μ, ← hemb.comap_map ν, e]

/-! ### Riemann sums -/

variable (g : ℝ → ℝ) (M : ℝ)

/-- The integral which stands for `∫ g'²`. -/
def energy : ℝ := ∫ s in (0 : ℝ)..M, -(deriv (deriv g) s) * g s

/-- The `k`-th of `n` points of `[0, M]`. -/
def pt (n k : ℕ) : ℝ := k * (M / n)

/-- The coefficient at this point. -/
def wt (n k : ℕ) : ℝ := -(deriv (deriv g) (pt M n k)) * (M / n)

/-- The Riemann sum for `g t`. -/
def rs (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range n, wt g M n k * min (pt M n k) t

theorem pt_mem (hM : 0 < M) {n k : ℕ} (hk : k < n) : pt M n k ∈ Icc (0 : ℝ) M := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg hM.le hn.le), ?_⟩
  unfold pt
  rw [mul_div_assoc', div_le_iff₀ hn, mul_comm M]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hM.le

theorem riemann_uniform (hM : 0 < M) {ψ : ℝ → ℝ → ℝ} (hψ : Continuous (Function.uncurry ψ)) (T : Set ℝ) (hT : IsCompact T) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ T,
      |(∑ k ∈ Finset.range n, ψ (pt M n k) t * (M / n)) - ∫ s in (0 : ℝ)..M, ψ s t| ≤ ε := by
  intro ε hε
  have huc : UniformContinuousOn (Function.uncurry ψ) (Icc 0 M ×ˢ T) :=
    (isCompact_Icc.prod hT).uniformContinuousOn_of_continuous hψ.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff_le.1 huc (ε / M) (div_pos hε hM)
  have hlim : Tendsto (fun n : ℕ => M / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat M
  filter_upwards [hlim.eventually_le_const hδ, eventually_gt_atTop 0] with n hn hn0 t ht
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hd : 0 < M / n := div_pos hM hnr
  have hc : Continuous fun s => ψ s t := hψ.comp (continuous_id.prodMk continuous_const)
  have hsplit : ∫ s in (0 : ℝ)..M, ψ s t = ∑ k ∈ Finset.range n, ∫ s in pt M n k..pt M n (k + 1), ψ s t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => hc.intervalIntegrable _ _]
    congr 1
    · simp [pt]
    · unfold pt; field_simp
  rw [hsplit, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∀ k ∈ Finset.range n,
      |ψ (pt M n k) t * (M / n) - ∫ s in pt M n k..pt M n (k + 1), ψ s t| ≤ ε / M * (M / n) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.1 hk
    have hnext : pt M n (k + 1) = pt M n k + M / n := by unfold pt; push_cast; ring
    have hle : pt M n k ≤ pt M n (k + 1) := by rw [hnext]; linarith
    have hle2 : pt M n (k + 1) ≤ M := by
      unfold pt
      rw [mul_div_assoc', div_le_iff₀ hnr, mul_comm M]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hM.le
    have e : ψ (pt M n k) t * (M / n) = ∫ _ in pt M n k..pt M n (k + 1), ψ (pt M n k) t := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hnext]; ring
    rw [e, ← intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), ← Real.norm_eq_abs]
    have hb : ∀ s ∈ uIoc (pt M n k) (pt M n (k + 1)), ‖ψ (pt M n k) t - ψ s t‖ ≤ ε / M := by
      intro s hs
      rw [uIoc_of_le hle] at hs
      have h1 : (pt M n k, t) ∈ Icc (0 : ℝ) M ×ˢ T := ⟨pt_mem M hM hk', ht⟩
      have h2 : (s, t) ∈ Icc (0 : ℝ) M ×ˢ T := ⟨⟨(pt_mem M hM hk').1.trans hs.1.le, hs.2.trans hle2⟩, ht⟩
      have hdist : dist (pt M n k, t) (s, t) ≤ δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hs.1.le)]
        linarith [hs.2, hnext]
      have := hδ' _ h1 _ h2 hdist
      rwa [Real.dist_eq] at this
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq ?_
    rw [hnext, add_sub_cancel_left, abs_of_pos hd]
  refine (Finset.sum_le_sum hstep).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

section smooth

variable {g M}
variable (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0) (hM : 0 < M) (hflat : ∀ t, M ≤ t → deriv g t = 0)
include hg

theorem hasDerivAt_g (s : ℝ) : HasDerivAt g (deriv g s) s :=
  ((hg.differentiable (by norm_num)) s).hasDerivAt

theorem cont_d1 : Continuous (deriv g) := hg.continuous_deriv (by norm_num)

theorem cont_d2 : Continuous (deriv (deriv g)) := by
  have h1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) g from hg)).2.2
  exact h1.continuous_deriv le_rfl

theorem hasDerivAt_d1 (s : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) s) s := by
  have h1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) g from hg)).2.2
  exact ((h1.differentiable (by norm_num)) s).hasDerivAt

include hg0 hM hflat

theorem flat_const {t : ℝ} (ht : M ≤ t) : g t = g M := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := M) (b := t) (fun s _ => hasDerivAt_g hg s)
    ((cont_d1 hg).intervalIntegrable _ _)
  have h0 : ∫ s in M..t, deriv g s = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le ht] at hs
    exact hflat s hs.1
  linarith

/-- Integration by parts: `∫₀^M -g''(s) min(s,t) ds = g t`. -/
theorem integral_min {t : ℝ} (ht : 0 ≤ t) : ∫ s in (0 : ℝ)..M, -(deriv (deriv g) s) * min s t = g t := by
  have hc2 := cont_d2 hg
  have base : ∀ u, 0 ≤ u → u ≤ M → ∫ s in (0 : ℝ)..M, -(deriv (deriv g) s) * min s u = g u := by
    intro u hu huM
    have hc : Continuous fun s => -(deriv (deriv g) s) * min s u := hc2.neg.mul (continuous_id.min continuous_const)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u M)]
    have h1 : ∫ s in (0 : ℝ)..u, -(deriv (deriv g) s) * min s u = g u - u * deriv g u := by
      have e : ∫ s in (0 : ℝ)..u, -(deriv (deriv g) s) * min s u = ∫ s in (0 : ℝ)..u, -(deriv (deriv g) s) * s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hu] at hs
        show -(deriv (deriv g) s) * min s u = -(deriv (deriv g) s) * s
        rw [min_eq_left hs.2]
      have hd : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt (fun s => g s - s * deriv g s) (-(deriv (deriv g) s) * s) s := by
        intro s _
        have h := (hasDerivAt_g hg s).sub ((hasDerivAt_id s).mul (hasDerivAt_d1 hg s))
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((show Continuous fun s => -(deriv (deriv g) s) * s from hc2.neg.mul continuous_id).intervalIntegrable _ _)]
      simp [hg0]
    have h2 : ∫ s in u..M, -(deriv (deriv g) s) * min s u = u * deriv g u := by
      have e : ∫ s in u..M, -(deriv (deriv g) s) * min s u = ∫ s in u..M, -(deriv (deriv g) s) * u := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le huM] at hs
        show -(deriv (deriv g) s) * min s u = -(deriv (deriv g) s) * u
        rw [min_eq_right hs.1]
      rw [e, intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_d1 hg s) (hc2.intervalIntegrable _ _),
        hflat M le_rfl]
      ring
    rw [h1, h2]
    ring
  rcases le_total t M with h | h
  · exact base t ht h
  · rw [flat_const hg hg0 hM hflat h, ← base M hM.le le_rfl]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hM.le] at hs
    show -(deriv (deriv g) s) * min s t = -(deriv (deriv g) s) * min s M
    rw [min_eq_left (hs.2.trans h), min_eq_left hs.2]

/-- The Riemann sums tend to `g`, uniformly on the positive half line. -/
theorem rs_uniform : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t, 0 ≤ t → |rs g M n t - g t| ≤ ε := by
  intro ε hε
  have hψ : Continuous (Function.uncurry fun s t : ℝ => -(deriv (deriv g) s) * min s t) :=
    ((cont_d2 hg).comp continuous_fst).neg.mul (continuous_fst.min continuous_snd)
  filter_upwards [riemann_uniform M hM hψ (Icc 0 M) isCompact_Icc ε hε] with n hn t ht
  have key : ∀ u, 0 ≤ u → u ≤ M → |rs g M n u - g u| ≤ ε := by
    intro u hu huM
    have e : rs g M n u = ∑ k ∈ Finset.range n, -(deriv (deriv g) (pt M n k)) * min (pt M n k) u * (M / n) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold wt
      ring
    rw [e, ← integral_min hg hg0 hM hflat hu]
    exact hn u ⟨hu, huM⟩
  rcases le_total t M with h | h
  · exact key t ht h
  · have e : rs g M n t = rs g M n M := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hm := (pt_mem M hM (Finset.mem_range.1 hk)).2
      rw [min_eq_left (hm.trans h), min_eq_left hm]
    rw [e, flat_const hg hg0 hM hflat h]
    exact key M hM.le le_rfl

/-- The Riemann sums of the squared norm tend to the energy. -/
theorem norm_tendsto : Tendsto (fun n => ∑ k ∈ Finset.range n, wt g M n k * rs g M n (pt M n k)) atTop
    (𝓝 (energy g M)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc2 := cont_d2 hg
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn hc2.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 hM.le))
  have hψ : Continuous (Function.uncurry fun s _ : ℝ => -(deriv (deriv g) s) * g s) :=
    (hc2.comp continuous_fst).neg.mul (hg.continuous.comp continuous_fst)
  set η : ℝ := ε / (2 * (C * M + 1)) with hη
  have hη0 : 0 < η := div_pos hε (by positivity)
  filter_upwards [riemann_uniform M hM hψ {0} isCompact_singleton (ε / 4) (by positivity),
    rs_uniform hg hg0 hM hflat η hη0, eventually_gt_atTop 0] with n h1 h2 hn0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1' := h1 0 rfl
  have hdiff : |(∑ k ∈ Finset.range n, wt g M n k * rs g M n (pt M n k))
      - ∑ k ∈ Finset.range n, -(deriv (deriv g) (pt M n k)) * g (pt M n k) * (M / n)| ≤ C * M * η := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ k ∈ Finset.range n, |wt g M n k * rs g M n (pt M n k)
        - -(deriv (deriv g) (pt M n k)) * g (pt M n k) * (M / n)| ≤ C * (M / n) * η := by
      intro k hk
      have hm := pt_mem M hM (Finset.mem_range.1 hk)
      have e : wt g M n k * rs g M n (pt M n k) - -(deriv (deriv g) (pt M n k)) * g (pt M n k) * (M / n)
          = wt g M n k * (rs g M n (pt M n k) - g (pt M n k)) := by unfold wt; ring
      rw [e, abs_mul]
      refine mul_le_mul ?_ (h2 _ hm.1) (abs_nonneg _) (by positivity)
      unfold wt
      rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hM.le hnr.le)]
      exact mul_le_mul_of_nonneg_right (by simpa using hC _ hm) (div_nonneg hM.le hnr.le)
    refine (Finset.sum_le_sum hstep).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hsmall : C * M * η ≤ ε / 2 := by
    have : (C * M + 1) * η = ε / 2 := by rw [hη]; field_simp
    nlinarith
  rw [Real.dist_eq]
  have := abs_sub_le (∑ k ∈ Finset.range n, wt g M n k * rs g M n (pt M n k))
    (∑ k ∈ Finset.range n, -(deriv (deriv g) (pt M n k)) * g (pt M n k) * (M / n)) (energy g M)
  unfold energy at this ⊢
  linarith

end smooth

/-! ### The shift -/

/-- The path `t ↦ g t`, `t ≥ 0`. -/
def gPath (hg : Continuous g) : HalfPath := ⟨fun t => g t, hg.comp NNReal.continuous_coe⟩

/-- The finitely supported vector of the Cameron–Martin formula. -/
def sig (n : ℕ) : ℝ≥0 →₀ ℝ := ∑ k ∈ Finset.range n, Finsupp.single (pt M n k).toNNReal (wt g M n k)

/-- The Riemann sum as a path. -/
def rsPath (n : ℕ) : HalfPath :=
  ⟨fun t => rs g M n t, by
    unfold rs
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_const.min NNReal.continuous_coe)⟩

theorem sig_sum (n : ℕ) (F : ℝ≥0 → ℝ) :
    ∑ i ∈ (sig g M n).support, sig g M n i * F i = ∑ k ∈ Finset.range n, wt g M n k * F (pt M n k).toNNReal := by
  have h : (sig g M n).sum (fun i a => a * F i) = ∑ k ∈ Finset.range n, wt g M n k * F (pt M n k).toNNReal := by
    unfold sig
    rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.sum_single_index (zero_mul _)]
  exact h

theorem gaussian_wiener : IsGaussianProcess (fun t (b : HalfPath) => b t) wiener :=
  isWiener_wiener.toIsPreBrownianReal.isGaussianProcess

theorem meas_eval (t : ℝ≥0) : Measurable fun b : HalfPath => b t :=
  (ContinuousEvalConst.continuous_eval_const t).measurable

theorem cent (t : ℝ≥0) : ∫ b, b t ∂wiener = 0 := by
  have h := (isWiener_wiener.toIsPreBrownianReal.hasLaw_eval t).integral_eq
  simpa using h

theorem covShift_eq (hM : 0 < M) (n : ℕ) (j : ℝ≥0) :
    covShift (fun t (b : HalfPath) => b t) wiener (sig g M n) j = rs g M n j := by
  unfold covShift
  rw [sig_sum g M n (fun i => covK (fun t (b : HalfPath) => b t) wiener j i)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hm := (pt_mem M hM (Finset.mem_range.1 hk)).1
  unfold covK
  rw [isWiener_wiener.toIsPreBrownianReal.covariance_fun_eval, NNReal.coe_min, Real.coe_toNNReal _ hm, min_comm]

theorem covNorm_eq (hM : 0 < M) (n : ℕ) : covNorm (fun t (b : HalfPath) => b t) wiener (sig g M n)
    = ∑ k ∈ Finset.range n, wt g M n k * rs g M n (pt M n k) := by
  unfold covNorm
  rw [sig_sum g M n (fun j => covShift (fun t (b : HalfPath) => b t) wiener (sig g M n) j)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hm := (pt_mem M hM (Finset.mem_range.1 hk)).1
  rw [covShift_eq g M hM, Real.coe_toNNReal _ hm]

/-- The Cameron–Martin formula for the Riemann sum. -/
theorem map_rs (hM : 0 < M) (n : ℕ) :
    wiener.map (fun b => b + rsPath g M n)
      = tiltMeasure (fun t (b : HalfPath) => b t) wiener (sig g M n) := by
  have hX := gaussian_wiener
  have := isProbabilityMeasure_tiltMeasure hX meas_eval cent (sig g M n)
  refine (halfPath_ext ?_).symm
  have hco : Measurable fun b : HalfPath => (b : ℝ≥0 → ℝ) := measurable_pi_iff.2 meas_eval
  rw [map_tiltMeasure_path hX meas_eval cent (sig g M n), Measure.map_map hco (measurable_add_const _)]
  congr 1
  funext b j
  rw [covShift_eq g M hM]
  rfl

theorem bc_bounds (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0) (hM : 0 < M) (hflat : ∀ t, M ≤ t → deriv g t = 0)
    (Φ : HalfPath → ℝ) (hΦ : Continuous Φ) (h01 : ∀ b, Φ b ∈ Icc (0 : ℝ) 1) :
    (∫ b, Φ (b + gPath g hg.continuous) ∂wiener) ^ 2 ≤ Real.exp (energy g M) * ∫ b, Φ b ∂wiener ∧
      |(∫ b, Φ (b + gPath g hg.continuous) ∂wiener) - ∫ b, Φ b ∂wiener|
        ≤ Real.sqrt (Real.exp (energy g M) - 1) := by
  have hX := gaussian_wiener
  set X : ℝ≥0 → HalfPath → ℝ := fun t b => b t with hXdef
  have hpath : Tendsto (fun n => rsPath g M n) atTop (𝓝 (gPath g hg.continuous)) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [rs_uniform hg hg0 hM hflat (ε / 2) (by positivity)] with n hn t _
    rw [dist_comm, Real.dist_eq]
    exact lt_of_le_of_lt (hn t t.2) (by linarith)
  have hlim : Tendsto (fun n => ∫ b, Φ (b + rsPath g M n) ∂wiener) atTop
      (𝓝 (∫ b, Φ (b + gPath g hg.continuous) ∂wiener)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hΦ.comp (continuous_add_const _)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun b => ?_) (Eventually.of_forall fun b => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]
      exact (h01 _).2
    · exact (hΦ.tendsto _).comp (tendsto_const_nhds.add hpath)
  have hc : Tendsto (fun n => covNorm X wiener (sig g M n)) atTop (𝓝 (energy g M)) := by
    refine (norm_tendsto hg hg0 hM hflat).congr fun n => ?_
    rw [hXdef, covNorm_eq g M hM]
  have hexp : Tendsto (fun n => Real.exp (covNorm X wiener (sig g M n))) atTop (𝓝 (Real.exp (energy g M))) :=
    (Real.continuous_exp.tendsto _).comp hc
  have hfin : ∀ n, (∫ b, Φ (b + rsPath g M n) ∂wiener) ^ 2
        ≤ Real.exp (covNorm X wiener (sig g M n)) * ∫ b, Φ b ∂wiener ∧
      |(∫ b, Φ (b + rsPath g M n) ∂wiener) - ∫ b, Φ b ∂wiener|
        ≤ Real.sqrt (Real.exp (covNorm X wiener (sig g M n)) - 1) := by
    intro n
    set ρ : HalfPath → ℝ := tiltDensity X wiener (sig g M n) with hρ
    have hρm : Measurable ρ := measurable_tiltDensity hX meas_eval (sig g M n)
    obtain ⟨hρi, hρ1⟩ := tiltDensity_integral hX meas_eval cent (sig g M n)
    obtain ⟨hρ2i, hρ2⟩ := integral_tiltDensity_sq hX meas_eval cent (sig g M n)
    rw [← hρ] at hρi hρ1 hρ2i hρ2
    have hρ0 : ∀ b, 0 ≤ ρ b := fun b => (Real.exp_pos _).le
    have hI : ∫ b, Φ (b + rsPath g M n) ∂wiener = ∫ b, ρ b * Φ b ∂wiener := by
      rw [← integral_map (measurable_add_const _).aemeasurable hΦ.aestronglyMeasurable, map_rs g M hM,
        integral_tiltMeasure hX meas_eval]
    have hΦb : ∀ b, ‖Φ b‖ ≤ 1 := fun b => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 b).1]; exact (h01 b).2
    have hΦi : Integrable Φ wiener := Integrable.of_bound hΦ.aestronglyMeasurable 1 (Eventually.of_forall hΦb)
    have hΦρ : Integrable (fun b => ρ b * Φ b) wiener :=
      hρi.mul_bdd hΦ.aestronglyMeasurable (Eventually.of_forall hΦb)
    have hΦ2 : Integrable (fun b => Φ b ^ 2) wiener := by
      refine Integrable.of_bound (hΦ.pow 2).aestronglyMeasurable 1 (Eventually.of_forall fun b => ?_)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hΦb b)
    -- the quadratic in `l` below is nonnegative
    have quad : ∀ (u : HalfPath → ℝ), Integrable u wiener → Integrable (fun b => u b ^ 2) wiener →
        ∀ v : HalfPath → ℝ, Integrable (fun b => v b ^ 2) wiener → Integrable (fun b => u b * v b) wiener →
        (∫ b, u b * v b ∂wiener) ^ 2 ≤ (∫ b, u b ^ 2 ∂wiener) * ∫ b, v b ^ 2 ∂wiener := by
      intro u _ hu2 v hv2 huv
      set a := ∫ b, u b ^ 2 ∂wiener with ha
      set c := ∫ b, v b ^ 2 ∂wiener with hcc
      set d := ∫ b, u b * v b ∂wiener with hd
      have h : ∀ l : ℝ, 0 ≤ a * (l * l) + (-2 * d) * l + c := by
        intro l
        have h0 : 0 ≤ ∫ b, (l * u b - v b) ^ 2 ∂wiener := integral_nonneg fun b => sq_nonneg _
        have e : (fun b => (l * u b - v b) ^ 2) = fun b => l ^ 2 * u b ^ 2 + (-2 * l) * (u b * v b) + v b ^ 2 := by
          funext b; ring
        have i1 := hu2.const_mul (l ^ 2)
        have i2 := huv.const_mul (-2 * l)
        have i12 : Integrable (fun b => l ^ 2 * u b ^ 2 + (-2 * l) * (u b * v b)) wiener := i1.add i2
        rw [e, integral_add i12 hv2, integral_add i1 i2, integral_const_mul, integral_const_mul,
          ← ha, ← hd, ← hcc] at h0
        nlinarith
      have := discrim_le_zero h
      unfold discrim at this
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [hI, ← hρ2]
      refine (quad ρ hρi hρ2i Φ hΦ2 hΦρ).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun b => sq_nonneg _)
      refine integral_mono hΦ2 hΦi fun b => ?_
      show Φ b ^ 2 ≤ Φ b
      nlinarith [(h01 b).1, (h01 b).2]
    · have hsub : Integrable (fun b => ρ b - 1) wiener := hρi.sub (integrable_const _)
      have hsq : Integrable (fun b => (ρ b - 1) ^ 2) wiener := by
        have e : (fun b => (ρ b - 1) ^ 2) = fun b => ρ b ^ 2 - 2 * ρ b + 1 := by funext b; ring
        rw [e]
        exact (hρ2i.sub (hρi.const_mul 2)).add (integrable_const _)
      have hsqv : ∫ b, (ρ b - 1) ^ 2 ∂wiener = Real.exp (covNorm X wiener (sig g M n)) - 1 := by
        have e : (fun b => (ρ b - 1) ^ 2) = fun b => ρ b ^ 2 - 2 * ρ b + 1 := by funext b; ring
        have i1 : Integrable (fun b => ρ b ^ 2 - 2 * ρ b) wiener := hρ2i.sub (hρi.const_mul 2)
        rw [e, integral_add i1 (integrable_const _), integral_sub hρ2i (hρi.const_mul 2), integral_const_mul,
          hρ1, hρ2, integral_const, probReal_univ, one_smul]
        ring
      have e : (∫ b, ρ b * Φ b ∂wiener) - ∫ b, Φ b ∂wiener = ∫ b, (ρ b - 1) * Φ b ∂wiener := by
        rw [← integral_sub hΦρ hΦi]
        congr 1; funext b; ring
      rw [hI, e, ← hsqv]
      refine Real.abs_le_sqrt ?_
      have i1 : Integrable (fun b => (ρ b - 1) * Φ b) wiener :=
        hsub.mul_bdd hΦ.aestronglyMeasurable (Eventually.of_forall hΦb)
      refine (quad (fun b => ρ b - 1) hsub hsq Φ hΦ2 i1).trans ?_
      refine mul_le_of_le_one_right (integral_nonneg fun b => sq_nonneg _) ?_
      refine (integral_mono hΦ2 (integrable_const 1) fun b => ?_).trans_eq (by simp)
      show Φ b ^ 2 ≤ 1
      exact pow_le_one₀ (h01 b).1 (h01 b).2
  refine ⟨?_, ?_⟩
  · exact le_of_tendsto_of_tendsto' (hlim.pow 2) (hexp.mul_const _) fun n => (hfin n).1
  · exact le_of_tendsto_of_tendsto' (hlim.sub_const _).abs
      ((hexp.sub_const 1).sqrt) fun n => (hfin n).2

/-- **The shifted Brownian motion.** -/
theorem wiener_shift (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0) (hM : 0 < M) (hflat : ∀ t, M ≤ t → deriv g t = 0)
    (A : Set HalfPath) (hA : MeasurableSet A) :
    ((wiener.map fun b => b + gPath g hg.continuous).real A) ^ 2 ≤ Real.exp (energy g M) * wiener.real A ∧
      |(wiener.map fun b => b + gPath g hg.continuous).real A - wiener.real A|
        ≤ Real.sqrt (Real.exp (energy g M) - 1) := by
  have : IsProbabilityMeasure (wiener.map fun b => b + gPath g hg.continuous) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const _).aemeasurable).2 inferInstance
  refine of_boundedContinuous wiener (wiener.map fun b => b + gPath g hg.continuous)
    {p : ℝ × ℝ | p.1 ^ 2 ≤ Real.exp (energy g M) * p.2 ∧ |p.1 - p.2| ≤ Real.sqrt (Real.exp (energy g M) - 1)}
    ?_ (fun Φ hΦ h01 => ?_) A hA
  · exact (isClosed_le (continuous_fst.pow 2) (continuous_const.mul continuous_snd)).inter
      (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const)
  · rw [mem_setOf_eq, integral_map (measurable_add_const _).aemeasurable hΦ.aestronglyMeasurable]
    exact bc_bounds g M hg hg0 hM hflat Φ hΦ h01

end MoT.Pf.S17_N17W
