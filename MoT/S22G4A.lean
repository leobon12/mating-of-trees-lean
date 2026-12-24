import MoT.SrfRad

/-!
# 22.G4, part A: the exponential moment of the radial motion on a unit band of times

For `a > 0`, `d ≥ 0` and `κ > a d + a²` the supremum of `exp (a R^{2,d})` over `[m, m+1]` has a mean at most `C e^{κ m}` (`radial`). The norm of a
vector is at most `θ > 1` times its largest product with finitely many unit vectors (`net`), and each product is a sum of independent Brownian
motions with drift; so neither the density of the norm nor a polynomial factor is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S22G4

/-! ## One Brownian motion -/

/-- A countable dense set of times in `[0,1]`. -/
def times : Set ℝ≥0 := range fun q : ℚ => min 1 (Real.toNNReal q)

theorem times_countable : times.Countable := countable_range _

theorem times_le {t : ℝ≥0} (h : t ∈ times) : t ≤ 1 := by
  obtain ⟨q, rfl⟩ := h
  exact min_le_left _ _

theorem mem_closure_times {t : ℝ≥0} (ht : t ≤ 1) : t ∈ closure times := by
  have hs : Function.Surjective Real.toNNReal := fun x => ⟨x, Real.toNNReal_coe⟩
  have hd : DenseRange (fun q : ℚ => Real.toNNReal (q : ℝ)) :=
    hs.denseRange.comp (Rat.denseRange_cast (𝕜 := ℝ)) continuous_real_toNNReal
  have hc : Continuous fun s : ℝ≥0 => min 1 s := by fun_prop
  have h1 : t = min 1 t := (min_eq_right ht).symm
  have h2 : min 1 t ∈ closure ((fun s : ℝ≥0 => min 1 s) '' range fun q : ℚ => Real.toNNReal (q : ℝ)) :=
    image_closure_subset_closure_image hc ⟨t, hd t, rfl⟩
  rw [h1]
  rwa [← range_comp] at h2

/-- `sup_{s ∈ [0,1]} exp (c w(m+s))`, cut at the time `m`. -/
def bandSup (c : ℝ) (m : ℝ≥0) (w : HalfPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * w m)) * ⨆ s ∈ times, ENNReal.ofReal (Real.exp (c * (w (m + s) - w m)))

theorem meas_eval (t : ℝ≥0) : Measurable fun w : HalfPath => w t := ContinuousMap.measurable_eval t

theorem measurable_bandSup (c : ℝ) (m : ℝ≥0) : Measurable (bandSup c m) := by
  refine Measurable.mul ?_ (Measurable.biSup _ times_countable fun s _ => ?_)
  · exact (((meas_eval m).const_mul c).exp).ennreal_ofReal
  · exact ((((meas_eval (m + s)).sub (meas_eval m)).const_mul c).exp).ennreal_ofReal

theorem le_bandSup (c : ℝ) (m : ℝ≥0) (w : HalfPath) {s : ℝ≥0} (hs : s ≤ 1) :
    ENNReal.ofReal (Real.exp (c * w (m + s))) ≤ bandSup c m w := by
  have hcl : IsClosed {s : ℝ≥0 | ENNReal.ofReal (Real.exp (c * (w (m + s) - w m))) ≤
      ⨆ s ∈ times, ENNReal.ofReal (Real.exp (c * (w (m + s) - w m)))} := by
    refine isClosed_le ?_ continuous_const
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have h := closure_minimal (s := times) (fun s hs => le_iSup₂_of_le (f := fun s (_ : s ∈ times) =>
    ENNReal.ofReal (Real.exp (c * (w (m + s) - w m)))) s hs le_rfl) hcl (mem_closure_times hs)
  have e : Real.exp (c * w (m + s)) = Real.exp (c * w m) * Real.exp (c * (w (m + s) - w m)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right h _

/-- The constant of one Brownian motion. -/
def bandConst (c : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c ^ 2 / 2)) * (1 + 2 * ENNReal.ofReal (√(Real.exp (c ^ 2 * (1 : ℝ≥0)) - 1)))

theorem bandConst_lt (c : ℝ) : bandConst c < ⊤ := by unfold bandConst; finiteness

theorem lintegral_bandSup (c : ℝ) (m : ℝ≥0) :
    ∫⁻ w, bandSup c m w ∂wiener ≤ ENNReal.ofReal (Real.exp (c ^ 2 / 2 * m)) * bandConst c := by
  have hB : IsPreBrownianReal (fun t (w : HalfPath) => w t) wiener := isWiener_wiener.toIsPreBrownianReal
  have h1 : ∫⁻ w, ENNReal.ofReal (Real.exp (c * w m)) ∂wiener = ENNReal.ofReal (Real.exp (c ^ 2 / 2 * m)) := by
    have hi := QuantumZipper.E6.swExpMart_integrable hB c m
    have h := QuantumZipper.E6.swExpMart_integral hB c m
    have e : ∀ w : HalfPath, ENNReal.ofReal (Real.exp (c * w m)) =
        ENNReal.ofReal (Real.exp (c ^ 2 / 2 * m)) * ENNReal.ofReal (QuantumZipper.E6.swExpMart (fun t (w : HalfPath) => w t) c m w) := fun w => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, QuantumZipper.E6.swExpMart, ← Real.exp_add]
      congr 2; ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => (Real.exp_pos _).le), h, ENNReal.ofReal_one, mul_one]
  have h2 : ∫⁻ w, ⨆ s ∈ times, ENNReal.ofReal (Real.exp (c * (w (m + s) - w m))) ∂wiener ≤ bandConst c := by
    have h := QuantumZipper.E6.lintegral_iSup_expMart_le (hB.shift m) c 1 times_countable fun t ht => times_le ht
    refine le_trans (le_trans (lintegral_mono fun w => ?_) (lintegral_const_mul' (ENNReal.ofReal (Real.exp (c ^ 2 / 2))) _
      ENNReal.ofReal_ne_top).le) (mul_le_mul_right h _)
    refine iSup₂_le fun s hs => ?_
    refine le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le (f := fun s (_ : s ∈ times) =>
      ENNReal.ofReal (Real.exp (c * (w (m + s) - w m) - c ^ 2 / 2 * s))) s hs le_rfl) _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h3 : (s : ℝ) ≤ 1 := NNReal.coe_le_coe.2 (times_le hs)
    nlinarith [sq_nonneg c]
  have hind : IndepFun (fun w : HalfPath => ENNReal.ofReal (Real.exp (c * w m)))
      (fun w : HalfPath => ⨆ s ∈ times, ENNReal.ofReal (Real.exp (c * (w (m + s) - w m)))) wiener := by
    have hf : Measurable fun p : Iic m → ℝ => ENNReal.ofReal (Real.exp (c * p ⟨m, mem_Iic.2 le_rfl⟩)) := by
      have h3 : Measurable fun p : Iic m → ℝ => p ⟨m, mem_Iic.2 le_rfl⟩ := measurable_pi_apply _
      exact ((h3.const_mul c).exp).ennreal_ofReal
    have hg : Measurable fun p : ℝ≥0 → ℝ => ⨆ s ∈ times, ENNReal.ofReal (Real.exp (c * p s)) :=
      Measurable.biSup _ times_countable fun s _ => by
        have h3 : Measurable fun p : ℝ≥0 → ℝ => p s := measurable_pi_apply _
        exact ((h3.const_mul c).exp).ennreal_ofReal
    exact ((hB.indepFun_shift m).symm).comp hf hg
  unfold bandSup
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' ?_ ?_ hind, h1]
  · exact mul_le_mul_right h2 _
  · exact ((((meas_eval m).const_mul c).exp).ennreal_ofReal).aemeasurable
  · exact (Measurable.biSup _ times_countable fun s _ =>
      ((((meas_eval (m + s)).sub (meas_eval m)).const_mul c).exp).ennreal_ofReal).aemeasurable

/-! ## Finitely many directions -/

theorem net {θ : ℝ} (hθ : 1 < θ) : ∃ F : Finset (EuclideanSpace ℝ (Fin 3)), (∀ p ∈ F, ‖p‖ = 1) ∧
    ∀ g : EuclideanSpace ℝ (Fin 3), ∃ p ∈ F, ‖g‖ ≤ θ * inner ℝ p g := by
  have hθ0 : 0 < θ := one_pos.trans hθ
  have hη : 0 < 1 - θ⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hθ)
  obtain ⟨F, hF, hc⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).elim_nhds_subcover
    (fun p => Metric.ball p (1 - θ⁻¹)) fun p _ => Metric.ball_mem_nhds p hη
  refine ⟨F, fun p hp => by simpa using hF p hp, fun g => ?_⟩
  have key : ∀ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 → ∃ p ∈ F, θ⁻¹ ≤ inner ℝ p e := fun e he => by
    obtain ⟨p, hp, hpe⟩ := mem_iUnion₂.1 (hc (by simpa using he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    refine ⟨p, hp, ?_⟩
    have h1 : ‖e - p‖ < 1 - θ⁻¹ := by simpa [dist_eq_norm] using hpe
    have h2 : inner ℝ (e - p) e ≤ ‖e - p‖ * ‖e‖ := real_inner_le_norm _ _
    have h3 : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    rw [inner_sub_left, h3, he, mul_one] at h2
    linarith
  by_cases hg : g = 0
  · obtain ⟨p, hp, -⟩ := key (EuclideanSpace.single 0 1) (by simp)
    exact ⟨p, hp, by simp [hg]⟩
  · have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
    obtain ⟨p, hp, h⟩ := key (‖g‖⁻¹ • g) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    refine ⟨p, hp, ?_⟩
    rw [inner_smul_right] at h
    have h4 := mul_le_mul_of_nonneg_left h (mul_pos hθ0 hn).le
    have e1 : θ * ‖g‖ * θ⁻¹ = ‖g‖ := by field_simp
    have e2 : θ * ‖g‖ * (‖g‖⁻¹ * inner ℝ p g) = θ * inner ℝ p g := by field_simp
    rwa [e1, e2] at h4

/-! ## The radial motion -/

/-- **The radial motion on a unit band.** `H m` is a measurable bound of `exp (a R^{2,d})` on `[m,m+1]`, with mean at most `C e^{κ m}`. -/
theorem radial {a d κ : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hκ : a * d + a ^ 2 < κ) :
    ∃ (C : ℝ≥0∞) (H : ℕ → (Fin 3 → HalfPath) → ℝ≥0∞), C < ⊤ ∧ (∀ m, Measurable (H m)) ∧
      (∀ (m : ℕ) b (t : ℝ≥0), (m : ℝ) ≤ t → (t : ℝ) ≤ m + 1 → ENNReal.ofReal (Real.exp (a * condPos 2 d b t)) ≤ H m b) ∧
      ∀ m, ∫⁻ b, H m b ∂(Measure.pi fun _ : Fin 3 => wiener) ≤ C * ENNReal.ofReal (Real.exp (κ * m)) := by
  obtain ⟨θ, hθκ, hθ⟩ : ∃ θ : ℝ, θ * (a * d) + θ ^ 2 * a ^ 2 < κ ∧ 1 < θ := by
    have hc : Continuous fun θ : ℝ => θ * (a * d) + θ ^ 2 * a ^ 2 := by fun_prop
    have h := (hc.tendsto 1).eventually_lt_const (u := κ) (by simpa using hκ)
    exact ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi 1))).and self_mem_nhdsWithin).exists
  have hθ0 : 0 < θ := one_pos.trans hθ
  obtain ⟨F, hF, hnet⟩ := net hθ
  set c : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun p i => θ * a * √2 * p i with hc
  set H : ℕ → (Fin 3 → HalfPath) → ℝ≥0∞ := fun m b =>
    ∑ p ∈ F, ENNReal.ofReal (Real.exp (θ * a * d * (m + 1))) * ∏ i, bandSup (c p i) m (b i) with hH
  have hsq : ∀ p ∈ F, p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := fun p hp => by
    have h := EuclideanSpace.real_norm_sq_eq p
    rw [hF p hp, Fin.sum_univ_three, one_pow] at h
    exact h.symm
  refine ⟨∑ p ∈ F, ENNReal.ofReal (Real.exp (θ * a * d)) * ∏ i, bandConst (c p i), H, ?_, fun m => ?_, fun m b t h1 h2 => ?_, fun m => ?_⟩
  · exact ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.prod_lt_top fun i _ => bandConst_lt _)
  · refine Finset.measurable_fun_sum _ fun p _ => Measurable.const_mul ?_ _
    exact Finset.measurable_fun_prod _ fun i _ => (measurable_bandSup _ _).comp (measurable_pi_apply i)
  · set g : EuclideanSpace ℝ (Fin 3) := !₂[√2 * b 0 t + d * t, √2 * b 1 t, √2 * b 2 t] with hg
    have hng : condPos 2 d b t = ‖g‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      unfold condPos
      congr 1
      simp [hg, mul_pow]
    obtain ⟨p, hp, hpg⟩ := hnet g
    have hin : inner ℝ p g = p 0 * (√2 * b 0 t + d * t) + p 1 * (√2 * b 1 t) + p 2 * (√2 * b 2 t) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [hg, mul_comm]
    have hp0 : p 0 ≤ 1 := by nlinarith [hsq p hp, sq_nonneg (p 1), sq_nonneg (p 2)]
    have ht0 : (0 : ℝ) ≤ t := t.2
    have hdt : p 0 * (d * t) ≤ d * (m + 1) :=
      (mul_le_of_le_one_left (mul_nonneg hd ht0) hp0).trans (mul_le_mul_of_nonneg_left h2 hd)
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ≥0, s ≤ 1 ∧ (m : ℝ≥0) + s = t := by
      have h1' : (m : ℝ≥0) ≤ t := by exact_mod_cast h1
      have h2' : t ≤ (m : ℝ≥0) + 1 := by exact_mod_cast h2
      exact ⟨t - m, tsub_le_iff_left.2 h2', add_tsub_cancel_of_le h1'⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun p => ENNReal.ofReal (Real.exp (θ * a * d * (m + 1))) *
      ∏ i, bandSup (c p i) m (b i)) (fun _ _ => zero_le) hp)
    refine le_trans ?_ (mul_le_mul_right (Finset.prod_le_prod fun i _ => le_bandSup (c p i) m (b i) hs) _)
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [hng, Fin.sum_univ_three]
    have h5 := mul_le_mul_of_nonneg_left hpg ha.le
    have h6 := mul_le_mul_of_nonneg_left hdt (mul_pos hθ0 ha).le
    rw [hin] at h5
    simp only [hc]
    nlinarith [h5, h6]
  · have hi : ∀ p ∈ F, ∫⁻ b, ∏ i, bandSup (c p i) m (b i) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤
        ENNReal.ofReal (Real.exp (θ ^ 2 * a ^ 2 * m)) * ∏ i, bandConst (c p i) := fun p hp => by
      have hind := iIndepFun_pi (μ := fun _ : Fin 3 => wiener) (X := fun i => bandSup (c p i) m)
        fun i => (measurable_bandSup _ _).aemeasurable
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind fun i => (measurable_bandSup _ _).comp (measurable_pi_apply i)]
      have he : ∀ i, ∫⁻ b, bandSup (c p i) m (b i) ∂(Measure.pi fun _ : Fin 3 => wiener) = ∫⁻ w, bandSup (c p i) m w ∂wiener := fun i =>
        (measurePreserving_eval (fun _ : Fin 3 => wiener) i).lintegral_comp (measurable_bandSup _ _)
      simp only [he]
      refine le_trans (Finset.prod_le_prod fun i _ => lintegral_bandSup (c p i) m) (le_of_eq ?_)
      rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, Fin.sum_univ_three]
      congr 3
      have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      simp only [hc, mul_pow, h2, NNReal.coe_natCast]
      linear_combination (θ ^ 2 * a ^ 2 * m) * hsq p hp
    have hm : ∀ p ∈ F, Measurable fun b : Fin 3 → HalfPath =>
        ENNReal.ofReal (Real.exp (θ * a * d * (m + 1))) * ∏ i, bandSup (c p i) m (b i) := fun p _ =>
      Measurable.const_mul (Finset.measurable_fun_prod _ fun i _ => (measurable_bandSup _ _).comp (measurable_pi_apply i)) _
    simp only [hH]
    rw [lintegral_finsetSum _ hm, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (mul_le_mul_right (hi p hp) _) ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_right_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
    nlinarith [mul_le_mul_of_nonneg_right hθκ.le (Nat.cast_nonneg (α := ℝ) m)]

end MoT.S22G4
