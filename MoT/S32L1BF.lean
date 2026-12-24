import MoT.S32L1BE
import MoT.Pf.S02_B3b
import MoT.Pf.S02_B5a

/-!
# 32.L1b, part F: the closed range of a stable subordinator, integrated over all times

`exists_phi`: for `0 < β < 1` there is one measurable `φ(s,t) = P(D_s ≤ t)`, `D_s` the next point after `s` of the closed range of a `β`-stable
subordinator on any probability space, and `∫_0^∞ e^{-t} ∫_0^t φ(s,t) ds dt = β`. (Derivative at `λ = 0` of `E e^{-D(ξ_λ)} = 1 - (1+λ)^{-β}`, 2.B3.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1B

open MoT.Lev MoT.S32L1A MoT.Pf.S02_B3b

/-- The mean of `φ` with the weight `e^{-t}` on `0 < s < t`. -/
def wgt (φ : ℝ≥0 → ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-t)) * φ s.toNNReal t.toNNReal

universe u

/-- The law of the next points: that of the closed range of a `β`-stable subordinator. -/
structure Phi (β : ℝ) (φ : ℝ≥0 → ℝ≥0 → ℝ≥0∞) : Prop where
  meas : Measurable (Function.uncurry φ)
  wgt : wgt φ = ENNReal.ofReal β
  /-- on any space -/
  law : ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0 → Ω → ℝ≥0},
    IsStableSub β 1 (fun v ω => (T v ω : ℝ)) P → (∀ᵐ ω ∂P, Path fun v => T v ω) →
      (∀ s t, P {ω | next (closure (range fun v => T v ω)) s ≤ t} = φ s t) ∧
        ∀ s, 0 < s → ∀ᵐ ω ∂P, s ∉ closure (range fun v => T v ω)

/-- The derivative at zero. -/
theorem tendsto_deriv (β : ℝ) : Tendsto (fun n => (1 - (1 / (1 + (dl n : ℝ))) ^ β) / dl n) atTop (𝓝 β) := by
  have h1 : HasDerivAt (fun l : ℝ => 1 - (1 + l) ^ (-β)) β 0 := by
    have h2 : HasDerivAt (fun l : ℝ => 1 + l) 1 0 := (hasDerivAt_id 0).const_add 1
    have h3 := (h2.rpow_const (p := -β) (.inl (by norm_num))).const_sub 1
    simpa using h3
  have h4 := h1.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_dl, .of_forall fun n => (NNReal.coe_pos.2 (dl_pos n)).ne'⟩)
  refine h4.congr fun n => ?_
  have h5 : (0 : ℝ) < 1 + dl n := by positivity
  simp only [Function.comp, zero_add, add_zero, Real.one_rpow, sub_self, sub_zero, smul_eq_mul]
  rw [one_div, Real.inv_rpow h5.le, Real.rpow_neg h5.le, div_eq_inv_mul]

theorem lint_exp (d : ℝ) : ∫⁻ t in Ioi d, ENNReal.ofReal (Real.exp (-t)) = ENNReal.ofReal (Real.exp (-d)) := by
  rw [← integral_exp_neg_Ioi d, ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi d) (.of_forall fun _ => (Real.exp_pos _).le)]

/-- From the exponential times of rate `λ → 0` to the integral over all times. -/
theorem int_of_exp {β : ℝ} {g : ℝ → ℝ} (g0 : ∀ s, 0 ≤ g s) (g1 : ∀ s, g s ≤ 1) (ganti : Antitone g)
    (hg : ∀ l, 0 < l → ∫ s, g s ∂expMeasure l = 1 - (1 / (1 + l)) ^ β) : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s) = ENNReal.ofReal β := by
  have key : ∀ n, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(dl n * s))) * ENNReal.ofReal (g s) =
      ENNReal.ofReal ((1 - (1 / (1 + (dl n : ℝ))) ^ β) / dl n) := fun n => by
    have hl : (0 : ℝ) < dl n := NNReal.coe_pos.2 (dl_pos n)
    have := isProbabilityMeasure_expMeasure hl
    have h2 : ∫⁻ s, ENNReal.ofReal (g s) ∂expMeasure (dl n) = ENNReal.ofReal (1 - (1 / (1 + (dl n : ℝ))) ^ β) := by
      rw [← hg _ hl, ofReal_integral_eq_lintegral_ofReal _ (.of_forall g0)]
      exact Integrable.of_bound ganti.measurable.aestronglyMeasurable 1 (.of_forall fun s => by rw [Real.norm_of_nonneg (g0 s)]; exact g1 s)
    have h3 : ∫⁻ s, ENNReal.ofReal (g s) ∂expMeasure (dl n) =
        ENNReal.ofReal (dl n) * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(dl n * s))) * ENNReal.ofReal (g s) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, expMeasure, gammaMeasure,
        lintegral_withDensity_eq_lintegral_mul _ (show Measurable (gammaPDF 1 (dl n)) from (measurable_gammaPDFReal 1 _).ennreal_ofReal)
          ganti.measurable.ennreal_ofReal, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs
      simp only [Pi.mul_apply]
      by_cases h0 : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h0, gammaPDF_of_nonneg (le_of_lt h0), ← mul_assoc, ← ENNReal.ofReal_mul hl.le]
        simp
      · rw [indicator_of_notMem h0, gammaPDF_of_neg (lt_of_le_of_ne (not_lt.1 h0) hs), zero_mul]
    rw [ENNReal.ofReal_div_of_pos hl, ← h2, h3, mul_comm, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hl).ne' ENNReal.ofReal_ne_top]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun n s => ENNReal.ofReal (Real.exp (-(dl n * s))) * ENNReal.ofReal (g s)) (F := fun s => ENNReal.ofReal (g s))
    (fun n => ((by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(dl n * s)))).mul
      ganti.measurable.ennreal_ofReal).aemeasurable) ?_ ?_
  · simp only [key] at hlim
    exact tendsto_nhds_unique hlim (ENNReal.tendsto_ofReal (tendsto_deriv β))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => fun n m hnm => ?_)
    have h1 : (dl m : ℝ) ≤ dl n := by
      unfold dl; push_cast
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    have h2 : Real.exp (-(dl n * s)) ≤ Real.exp (-(dl m * s)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h1 (le_of_lt hs)))
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _
  · refine .of_forall fun s => ?_
    have h1 : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(dl n * s)))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n => Real.exp (-(dl n * s))) atTop (𝓝 (Real.exp (-(0 * s)))) :=
        (Real.continuous_exp.tendsto _).comp (tendsto_dl.mul_const s).neg
      simpa using ENNReal.tendsto_ofReal h2
    simpa using ENNReal.Tendsto.mul_const h1 (.inr ENNReal.ofReal_ne_top)

section Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} {T : ℝ≥0 → Ω → ℝ≥0}

/-- The next point after `s` of the closed range. -/
def nT (T : ℝ≥0 → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ≥0 := next (closure (range fun v => T v ω)) s

omit [MeasurableSpace Ω] in
theorem nT_spec {ω : Ω} (hx : Path fun v => T v ω) (s : ℝ≥0) : nT T s ω ∈ closure (range fun v => T v ω) ∧ s ≤ nT T s ω := by
  obtain ⟨v, hv⟩ := (hx.unbdd.eventually_ge_atTop s).exists
  exact (isClosed_closure.inter isClosed_Ici).csInf_mem ⟨_, subset_closure ⟨v, rfl⟩, hv⟩ (OrderBot.bddBelow _)

omit [MeasurableSpace Ω] in
theorem nT_le {ω : Ω} {s u : ℝ≥0} (hu : u ∈ closure (range fun v => T v ω)) (hs : s ≤ u) : nT T s ω ≤ u :=
  csInf_le (OrderBot.bddBelow _) ⟨hu, hs⟩

/-- `∫_0^∞ E e^{-D_s} ds = β`. -/
theorem int_next (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (∫ ω, Real.exp (-1 * (nT T s.toNNReal ω : ℝ)) ∂P) = ENNReal.ofReal β := by
  have hle : ∀ (s : ℝ) ω, Real.exp (-1 * (nT T s.toNNReal ω : ℝ)) ≤ 1 := fun s ω => by
    rw [Real.exp_le_one_iff]
    linarith [NNReal.coe_nonneg (nT T s.toNNReal ω)]
  have hint : ∀ s : ℝ, Integrable (fun ω => Real.exp (-1 * (nT T s.toNNReal ω : ℝ))) P := fun s => by
    refine Integrable.of_bound (Real.measurable_exp.comp_aemeasurable
      ((measurable_coe_nnreal_real.comp_aemeasurable (next_thm h hβ s.toNNReal).1).const_mul (-1))).aestronglyMeasurable
      1 (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle s ω
  refine int_of_exp (fun s => integral_nonneg fun ω => (Real.exp_pos _).le) (fun s => ?_) (fun s t hst => ?_) fun l hl => next_exp_thm h hβ one_pos hl
  · simpa using integral_mono (hint s) (integrable_const (1 : ℝ)) (hle s)
  · refine integral_mono_ae (hint t) (hint s) ?_
    filter_upwards [ae_path h] with ω hω
    have h1 := nT_spec hω t.toNNReal
    have h2 := NNReal.coe_le_coe.2 (nT_le h1.1 ((Real.toNNReal_le_toNNReal hst).trans h1.2))
    exact Real.exp_le_exp.2 (by linarith)

/-- An enumeration of the dyadic times. -/
def en (n : ℕ) : ℝ≥0 := dd ((Denumerable.eqv (ℕ × ℕ)).symm n)

theorem range_en (x : ℝ≥0 → ℝ≥0) : (range fun n => x (en n)) = range fun q => x (dd q) :=
  (Denumerable.eqv (ℕ × ℕ)).symm.surjective.range_comp fun q => x (dd q)

/-- The next points, along the dyadic times. -/
def nD (T : ℝ≥0 → Ω → ℝ≥0) (ω : Ω) (t : ℝ≥0) : ℝ≥0 := next (closure (range fun n : ℕ => T (en n) ω)) t

omit [IsProbabilityMeasure P] in
theorem measurable_nD (h : Sub β P T) : Measurable (nD T) :=
  measurable_pi_iff.2 fun t => (Pf.S02_B5.measurable_next_closure t).comp (measurable_pi_iff.2 fun n => h.meas (en n))

/-- A version of the next point which is measurable in time and `ω`. -/
def nTm (T : ℝ≥0 → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ≥0 := Pf.S02_B5.lc (nD T ω) s

omit [IsProbabilityMeasure P] in
theorem measurable_nTm (h : Sub β P T) : Measurable (Function.uncurry (nTm T)) := by
  have h1 : Measurable fun q : ℝ≥0 × Ω => (nD T q.2, q.1) := ((measurable_nD h).comp measurable_snd).prodMk measurable_fst
  have h2 := Measurable.comp (g := fun p : (ℝ≥0 → ℝ≥0) × ℝ≥0 => Pf.S02_B5.lc p.1 p.2) (f := fun q : ℝ≥0 × Ω => (nD T q.2, q.1))
    Pf.S02_B5.measurable_lc h1
  have h3 : Function.uncurry (nTm T) = (fun p : (ℝ≥0 → ℝ≥0) × ℝ≥0 => Pf.S02_B5.lc p.1 p.2) ∘ fun q : ℝ≥0 × Ω => (nD T q.2, q.1) :=
    funext fun q => rfl
  rw [h3]
  exact h2

omit [MeasurableSpace Ω] in
theorem nTm_eq {ω : Ω} (hω : Path fun v => T v ω) (s : ℝ≥0) : nTm T s ω = nT T s ω := by
  have h1 : closure (range fun n : ℕ => T (en n) ω) = closure (range fun v => T v ω) := by
    rw [closure_dd hω, range_en fun v => T v ω]
  have hg : Pf.S02_B4a.Good (closure (range fun v => T v ω)) :=
    ⟨isClosed_closure, subset_closure ⟨0, hω.zero⟩, not_bddAbove_iff.2 fun t => by
      obtain ⟨v, hv⟩ := (hω.unbdd.eventually_gt_atTop t).exists
      exact ⟨_, subset_closure ⟨v, rfl⟩, hv⟩⟩
  have h2 : ∀ t, nD T ω t = Pf.S02_B4a.nx (closure (range fun v => T v ω)) t := fun t => by rw [nD, h1]; rfl
  rw [nTm, Pf.S02_B5.lc_eq hg h2, h2]
  rfl

theorem integrable_expneg {f : Ω → ℝ≥0} (hf : AEMeasurable (fun x => (f x : ℝ)) P) {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun x => Real.exp (-l * f x)) P := by
  refine Integrable.of_bound (Real.measurable_exp.comp_aemeasurable (hf.const_mul (-l))).aestronglyMeasurable 1 (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have := mul_nonneg hl (f x).coe_nonneg
  linarith

end Model

end MoT.S32L1B
