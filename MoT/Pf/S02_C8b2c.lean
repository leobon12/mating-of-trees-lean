import MoT.Pf.S02_C8b2b

/-!
# The law of the exit point of the gap measure

From the finite dimensional law at one age `t → 0`: the density of the exit point on each boundary ray is `H (p/π) r^{-p-1}`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.Pf.S02_C2i
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8b2

/-- `∫ f_t(z) J_ξ(z) dz`: the density at `ξ` of the exit points of the excursions older than `t`, up to the constant `H`. -/
noncomputable def exitInt (θ t : ℝ) (ξ : ℂ) : ℝ≥0∞ :=
  ∫⁻ z in sector θ, ENNReal.ofReal (entrance (π / θ) t z) * ENNReal.ofReal (exitDens (π / θ) ξ z)

lemma measurable_entrance (p t : ℝ) : Measurable (entrance p t) := by
  have h := measurable_harm p
  unfold entrance
  exact (measurable_const.mul h).mul (by fun_prop)

/-- Near the vertex the exit density is `j(r) h`, with a small relative error. -/
lemma exitDens_near {p δ : ℝ} (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) {ξ z : ℂ} (hξ : 0 < ‖ξ‖)
    (hz : ‖z‖ ≤ δ * ‖ξ‖) (hh : 0 ≤ harm p z) :
    exitVertex p ‖ξ‖ / (1 + δ ^ p) ^ 2 * harm p z ≤ exitDens p ξ z ∧
      exitDens p ξ z ≤ exitVertex p ‖ξ‖ / (1 - δ ^ p) ^ 2 * harm p z := by
  set r : ℝ := ‖ξ‖ with hr
  have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hξ _
  have hδp : δ ^ p < 1 := Real.rpow_lt_one hδ0.le hδ1 hp
  have hδp0 : 0 ≤ δ ^ p := Real.rpow_nonneg hδ0.le _
  have hzp : ‖z ^ (p : ℂ)‖ ≤ δ ^ p * r ^ p := by
    rw [Complex.norm_cpow_real, ← Real.mul_rpow hδ0.le hξ.le]
    exact Real.rpow_le_rpow (norm_nonneg _) hz hp.le
  have hξp : ‖ξ ^ (p : ℂ)‖ = r ^ p := by rw [Complex.norm_cpow_real, ← hr]
  set D : ℝ := ‖z ^ (p : ℂ) - ξ ^ (p : ℂ)‖ with hD
  have hlo : (1 - δ ^ p) * r ^ p ≤ D := by
    have h1 := norm_sub_norm_le (ξ ^ (p : ℂ)) (z ^ (p : ℂ))
    rw [norm_sub_rev, ← hD, hξp] at h1
    linarith
  have hhi : D ≤ (1 + δ ^ p) * r ^ p := by
    have h1 := norm_sub_le (z ^ (p : ℂ)) (ξ ^ (p : ℂ))
    rw [← hD, hξp] at h1
    linarith
  have hlo0 : 0 < (1 - δ ^ p) * r ^ p := mul_pos (by linarith) hrp
  have hD0 : 0 < D := hlo0.trans_le hlo
  set N : ℝ := p * r ^ (p - 1) / π * harm p z with hN
  have hN0 : 0 ≤ N := by
    have := Real.rpow_nonneg hξ.le (p - 1)
    have := Real.pi_pos
    positivity
  have key : ∀ a : ℝ, 0 < a → exitVertex p r / a ^ 2 * harm p z = N / (a * r ^ p) ^ 2 := by
    intro a ha
    have h1 : r ^ (-p - 1) = r ^ (p - 1) / (r ^ p) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hrp.ne'), ← Real.rpow_natCast (r ^ p) 2, ← Real.rpow_mul hξ.le,
        ← Real.rpow_add hξ]
      congr 1
      push_cast
      ring
    unfold exitVertex
    rw [h1, hN]
    field_simp
  have e : exitDens p ξ z = N / D ^ 2 := rfl
  rw [e, key _ (by linarith), key _ (by linarith)]
  exact ⟨div_le_div_of_nonneg_left hN0 (pow_pos hD0 2) (pow_le_pow_left₀ hD0.le hhi 2),
    div_le_div_of_nonneg_left hN0 (pow_pos hlo0 2) (pow_le_pow_left₀ hlo0.le hlo 2)⟩

/-- As `t → 0` the density tends to `j(r)`, wherever it is finite at `t = 1`. -/
lemma tendsto_exitInt {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {ξ : ℂ} (hξ : 0 < ‖ξ‖) (h1 : exitInt θ 1 ξ ≠ ⊤) :
    Tendsto (fun k : ℕ => exitInt θ (1 / (k + 1)) ξ) atTop
      (𝓝 (ENNReal.ofReal (exitVertex (π / θ) ‖ξ‖))) := by
  have hp := one_le_expo hθ
  set p : ℝ := π / θ with hpdef
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hGm := MoT.Pf.S02_C2iii.measurableSet_sector θ
  set r : ℝ := ‖ξ‖ with hr
  set V : ℝ := exitVertex p r with hV
  have hV0 : 0 < V := by
    have := Real.rpow_pos_of_pos hξ (-p - 1)
    have := Real.pi_pos
    rw [hV]; unfold exitVertex; positivity
  have hh0 : ∀ z ∈ sector θ, 0 ≤ harm p z := fun z hz => (MoT.Pf.S02_C3.harm_pos hθ hz).le
  have hf0 : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ sector θ, 0 ≤ entrance p t z := fun t ht z hz => entrance_nonneg' hθ ht hz
  set τ : ℕ → ℝ := fun k => 1 / (k + 1) with hτ
  have hτ0 : ∀ k, 0 < τ k := fun k => by simp only [hτ]; positivity
  have hτ1 : ∀ k, τ k ≤ 1 := fun k => by
    simp only [hτ]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have hJm : Measurable fun z => ENNReal.ofReal (exitDens p ξ z) :=
    ((measurable_exitDens₂ p).comp measurable_prodMk_left).ennreal_ofReal
  -- the mass of `h` under the entrance law is one
  have hone : ∀ t : ℝ, 0 < t → ∫⁻ z in sector θ, ENNReal.ofReal (entrance p t z * harm p z) = 1 := by
    intro t ht
    have h2 : ∫ z in sector θ, entrance p t z * harm p z = 1 := MoT.Pf.S02_C3.integral_entrance_harm hθ ht
    rw [← ofReal_integral_eq_lintegral_ofReal, h2, ENNReal.ofReal_one]
    · exact Integrable.of_integral_ne_zero (by rw [h2]; exact one_ne_zero)
    · exact (ae_restrict_iff' hGm).2 (ae_of_all _ fun z hz => mul_nonneg (hf0 t ht.le z hz) (hh0 z hz))
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ N F φ : ℕ → ℝ≥0∞, Tendsto N atTop (𝓝 1) ∧ Tendsto φ atTop (𝓝 0) ∧
      ∀ k, ENNReal.ofReal (V / (1 + δ ^ p) ^ 2) * N k ≤ exitInt θ (τ k) ξ ∧
        exitInt θ (τ k) ξ ≤ ENNReal.ofReal (V / (1 - δ ^ p) ^ 2) * N k + φ k * exitInt θ 1 ξ ∧
        N k ≤ 1 ∧ N k + F k = 1 := by
    intro δ hδ0 hδ1
    set S : Set ℂ := Metric.ball 0 (δ * r) with hS
    have hSm : MeasurableSet S := measurableSet_ball
    set N : ℕ → ℝ≥0∞ := fun k => ∫⁻ z in sector θ ∩ S, ENNReal.ofReal (entrance p (τ k) z * harm p z) with hN
    set F : ℕ → ℝ≥0∞ := fun k => ∫⁻ z in sector θ \ S, ENNReal.ofReal (entrance p (τ k) z * harm p z) with hF
    set a : ℝ := (δ * r) ^ 2 / 2 with ha
    have ha0 : 0 < a := by
      have : 0 < δ * r := mul_pos hδ0 hξ
      positivity
    set φr : ℕ → ℝ := fun k => (τ k) ^ (-p - 1) * Real.exp (-a * (1 / τ k - 1)) with hφr
    have hφlim : Tendsto φr atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1) a ha0).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have h3 := h2.mul_const (Real.exp a)
      rw [zero_mul] at h3
      refine h3.congr fun k => ?_
      have hk : (0 : ℝ) < k + 1 := by positivity
      have e1 : (τ k) ^ (-p - 1) = ((k : ℝ) + 1) ^ (p + 1) := by
        simp only [hτ]
        rw [one_div, Real.inv_rpow hk.le, ← Real.rpow_neg hk.le]
        congr 1; ring
      have e2 : 1 / τ k = (k : ℝ) + 1 := by simp only [hτ, one_div_one_div]
      simp only [hφr, Function.comp_apply, e1, e2]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hfar : ∀ k, ∀ z ∈ sector θ \ S, entrance p (τ k) z ≤ φr k * entrance p 1 z := by
      intro k z hz
      have hzr : δ * r ≤ ‖z‖ := by
        have := hz.2
        simp only [hS, Metric.mem_ball, dist_zero_right, not_lt] at this
        exact this
      have h2 : a ≤ ‖z‖ ^ 2 / 2 := by
        have : (δ * r) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (mul_pos hδ0 hξ).le hzr 2
        rw [ha]; linarith
      have h3 : 0 ≤ 1 / τ k - 1 := by
        rw [sub_nonneg, le_div_iff₀ (hτ0 k), one_mul]; exact hτ1 k
      have h4 : Real.exp (-‖z‖ ^ 2 / (2 * τ k))
          ≤ Real.exp (-a * (1 / τ k - 1)) * Real.exp (-‖z‖ ^ 2 / (2 * 1)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have e : -‖z‖ ^ 2 / (2 * τ k) = -(‖z‖ ^ 2 / 2) * (1 / τ k - 1) + -‖z‖ ^ 2 / (2 * 1) := by
          field_simp [(hτ0 k).ne']
          ring
        rw [e]
        exact add_le_add (mul_le_mul_of_nonneg_right (neg_le_neg h2) h3) le_rfl
      have hb : 0 ≤ bConst p := by
        unfold bConst
        have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < p + 1)
        positivity
      have h5 : 0 ≤ bConst p * (τ k) ^ (-p - 1) * harm p z :=
        mul_nonneg (mul_nonneg hb (Real.rpow_nonneg (hτ0 k).le _)) (hh0 z hz.1)
      unfold entrance
      refine (mul_le_mul_of_nonneg_left h4 h5).trans (le_of_eq ?_)
      simp only [hφr, Real.one_rpow]
      ring
    have hφ0 : ∀ k, 0 ≤ φr k := fun k => mul_nonneg (Real.rpow_nonneg (hτ0 k).le _) (Real.exp_pos _).le
    have hsplit : ∀ (g : ℂ → ℝ≥0∞), ∫⁻ z in sector θ, g z
        = (∫⁻ z in sector θ ∩ S, g z) + ∫⁻ z in sector θ \ S, g z := fun g =>
      (lintegral_inter_add_diff g (sector θ) hSm).symm
    have hNF : ∀ k, N k + F k = 1 := fun k => by
      rw [← hone (τ k) (hτ0 k), hsplit]
    have hfh : ∀ t : ℝ, Measurable fun z => ENNReal.ofReal (entrance p t z * harm p z) := fun t =>
      ((measurable_entrance p t).mul (measurable_harm p)).ennreal_ofReal
    have hFle : ∀ k, F k ≤ ENNReal.ofReal (φr k) := by
      intro k
      calc F k ≤ ∫⁻ z in sector θ \ S, ENNReal.ofReal (φr k) * ENNReal.ofReal (entrance p 1 z * harm p z) := by
            refine setLIntegral_mono ((hfh 1).const_mul _) fun z hz => ?_
            rw [← ENNReal.ofReal_mul (hφ0 k), ← mul_assoc]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hfar k z hz) (hh0 z hz.1))
        _ ≤ ENNReal.ofReal (φr k) * 1 := by
            rw [lintegral_const_mul _ (hfh 1), ← hone 1 one_pos]
            exact mul_le_mul_right (lintegral_mono_set diff_subset) _
        _ = _ := mul_one _
    have hφ' : Tendsto (fun k => ENNReal.ofReal (φr k)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hφlim
      rwa [ENNReal.ofReal_zero] at this
    have hFlim : Tendsto F atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ' (fun _ => zero_le) hFle
    have hNlim : Tendsto N atTop (𝓝 1) := by
      have h2 : ∀ k, N k = 1 - F k := fun k => by
        rw [← hNF k, ENNReal.add_sub_cancel_right]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFle k)
      have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hFlim (Or.inl ENNReal.one_ne_top)
      rw [tsub_zero] at h3
      exact h3.congr fun k => (h2 k).symm
    refine ⟨N, F, fun k => ENNReal.ofReal (φr k), hNlim, hφ', fun k => ?_⟩
    have hnear : ∀ z ∈ sector θ ∩ S, ‖z‖ ≤ δ * r := fun z hz => by
      have := hz.2
      simp only [hS, Metric.mem_ball, dist_zero_right] at this
      exact this.le
    have hlow : ENNReal.ofReal (V / (1 + δ ^ p) ^ 2) * N k
        ≤ ∫⁻ z in sector θ ∩ S, ENNReal.ofReal (entrance p (τ k) z) * ENNReal.ofReal (exitDens p ξ z) := by
      rw [← lintegral_const_mul _ (hfh _)]
      refine setLIntegral_mono ((measurable_entrance p _).ennreal_ofReal.mul hJm) fun z hz => ?_
      have h2 := (exitDens_near hp0 hδ0 hδ1 hξ (hnear z hz) (hh0 z hz.1)).1
      have h3 := hf0 (τ k) (hτ0 k).le z hz.1
      have h4 : 0 ≤ V / (1 + δ ^ p) ^ 2 := by positivity
      rw [← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul h3]
      refine ENNReal.ofReal_le_ofReal ?_
      calc V / (1 + δ ^ p) ^ 2 * (entrance p (τ k) z * harm p z)
          = entrance p (τ k) z * (V / (1 + δ ^ p) ^ 2 * harm p z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3
    have hupp : ∫⁻ z in sector θ ∩ S, ENNReal.ofReal (entrance p (τ k) z) * ENNReal.ofReal (exitDens p ξ z)
        ≤ ENNReal.ofReal (V / (1 - δ ^ p) ^ 2) * N k := by
      rw [← lintegral_const_mul _ (hfh _)]
      refine setLIntegral_mono ((hfh _).const_mul _) fun z hz => ?_
      have h2 := (exitDens_near hp0 hδ0 hδ1 hξ (hnear z hz) (hh0 z hz.1)).2
      have h3 := hf0 (τ k) (hτ0 k).le z hz.1
      have h4 : 0 ≤ V / (1 - δ ^ p) ^ 2 := div_nonneg hV0.le (sq_nonneg _)
      rw [← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul h3]
      refine ENNReal.ofReal_le_ofReal ?_
      calc entrance p (τ k) z * exitDens p ξ z
          ≤ entrance p (τ k) z * (V / (1 - δ ^ p) ^ 2 * harm p z) := mul_le_mul_of_nonneg_left h2 h3
        _ = _ := by ring
    have hfarI : ∫⁻ z in sector θ \ S, ENNReal.ofReal (entrance p (τ k) z) * ENNReal.ofReal (exitDens p ξ z)
        ≤ ENNReal.ofReal (φr k) * exitInt θ 1 ξ := by
      unfold exitInt
      rw [← hpdef, ← lintegral_const_mul (f := fun z => ENNReal.ofReal (entrance p 1 z)
        * ENNReal.ofReal (exitDens p ξ z)) _ ((measurable_entrance p 1).ennreal_ofReal.mul hJm)]
      refine (setLIntegral_mono (((measurable_entrance p 1).ennreal_ofReal.mul hJm).const_mul _)
        fun z hz => ?_).trans (lintegral_mono_set diff_subset)
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (hφ0 k)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfar k z hz)) _
    have hI : exitInt θ (τ k) ξ
        = (∫⁻ z in sector θ ∩ S, ENNReal.ofReal (entrance p (τ k) z) * ENNReal.ofReal (exitDens p ξ z))
          + ∫⁻ z in sector θ \ S, ENNReal.ofReal (entrance p (τ k) z) * ENNReal.ofReal (exitDens p ξ z) :=
      hsplit _
    refine ⟨?_, ?_, ?_, hNF k⟩
    · rw [hI]; exact hlow.trans le_self_add
    · rw [hI]; exact add_le_add hupp hfarI
    · rw [← hNF k]; exact le_self_add
  have hpow : Tendsto (fun δ : ℝ => δ ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp0.le)).tendsto
    rw [Real.zero_rpow hp0.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hδev : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · have h2 : Tendsto (fun δ : ℝ => ENNReal.ofReal (V / (1 + δ ^ p) ^ 2)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal V)) := by
      refine ENNReal.tendsto_ofReal ?_
      have := (tendsto_const_nhds (x := V)).div ((hpow.const_add 1).pow 2) (by norm_num)
      rw [add_zero, one_pow, div_one] at this
      exact this
    obtain ⟨δ, hδl, hδ⟩ := ((h2.eventually_const_lt hl).and hδev).exists
    obtain ⟨N, F, φ, hN, hφ, hk⟩ := key δ hδ.1 hδ.2
    have h3 : Tendsto (fun k => ENNReal.ofReal (V / (1 + δ ^ p) ^ 2) * N k) atTop
        (𝓝 (ENNReal.ofReal (V / (1 + δ ^ p) ^ 2))) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (V / (1 + δ ^ p) ^ 2)) hN
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_one] at this
    filter_upwards [h3.eventually_const_lt hδl] with k hk'
    exact hk'.trans_le (hk k).1
  · have h2 : Tendsto (fun δ : ℝ => ENNReal.ofReal (V / (1 - δ ^ p) ^ 2)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal V)) := by
      refine ENNReal.tendsto_ofReal ?_
      have := (tendsto_const_nhds (x := V)).div ((hpow.const_sub 1).pow 2) (by norm_num)
      rw [sub_zero, one_pow, div_one] at this
      exact this
    obtain ⟨δ, hδu, hδ⟩ := ((h2.eventually_lt_const hu).and hδev).exists
    obtain ⟨N, F, φ, hN, hφ, hk⟩ := key δ hδ.1 hδ.2
    have h3 : Tendsto (fun k => ENNReal.ofReal (V / (1 - δ ^ p) ^ 2) + φ k * exitInt θ 1 ξ) atTop
        (𝓝 (ENNReal.ofReal (V / (1 - δ ^ p) ^ 2))) := by
      have := ENNReal.Tendsto.mul_const (b := exitInt θ 1 ξ) hφ (Or.inr h1)
      rw [zero_mul] at this
      simpa only [add_zero] using this.const_add (ENNReal.ofReal (V / (1 - δ ^ p) ^ 2))
    filter_upwards [h3.eventually_lt_const hδu] with k hk'
    refine ((hk k).2.1.trans (add_le_add ?_ le_rfl)).trans_lt hk'
    exact (mul_le_mul_right (hk k).2.2.1 _).trans (mul_one _).le

lemma measurable_exitInt {θ t : ℝ} : Measurable (exitInt θ t) := by
  unfold exitInt
  refine Measurable.lintegral_prod_right' (ν := volume.restrict (sector θ))
    (f := fun q : ℂ × ℂ => ENNReal.ofReal (entrance (π / θ) t q.2) * ENNReal.ofReal (exitDens (π / θ) q.1 q.2)) ?_
  exact ((measurable_entrance _ t).comp measurable_snd).ennreal_ofReal.mul
    (measurable_exitDens₂ _).ennreal_ofReal

/-- One ray of the boundary: if the densities `H ∫ f_t J` give increasing measures, their limit has density `H j(r)`. -/
lemma tendsto_ray {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {c : ℝ → ℂ} (hc : Measurable c) (hcr : ∀ r, 0 < r → ‖c r‖ = r)
    (hfin : ∫⁻ r in Ioi (0 : ℝ), exitInt θ 1 (c r) ≠ ⊤)
    (hfink : ∀ k : ℕ, ∫⁻ r in Ioi (0 : ℝ), exitInt θ (1 / (k + 1)) (c r) ≠ ⊤)
    (hmono : ∀ k : ℕ, ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 0 →
      ∫⁻ r in B, exitInt θ (1 / (k + 1)) (c r) ≤ ∫⁻ r in B, exitInt θ (1 / ((k + 1 : ℕ) + 1)) (c r))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hg1 : ∀ r, g r ≤ 1) :
    Tendsto (fun k : ℕ => ∫⁻ r in Ioi (0 : ℝ), exitInt θ (1 / (k + 1)) (c r) * g r) atTop
      (𝓝 (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitVertex (π / θ) r) * g r)) := by
  have hm : ∀ t : ℝ, Measurable fun r => exitInt θ t (c r) := fun t => measurable_exitInt.comp hc
  have hle : ∀ k : ℕ, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      exitInt θ (1 / (k + 1)) (c r) ≤ exitInt θ (1 / ((k + 1 : ℕ) + 1)) (c r) := by
    intro k
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hm _) fun B hB _ => ?_
    rw [Measure.restrict_restrict hB]
    exact hmono k _ (hB.inter measurableSet_Ioi) inter_subset_right
  refine lintegral_tendsto_of_tendsto_of_monotone (fun k => ((hm _).mul hg).aemeasurable) ?_ ?_
  · filter_upwards [ae_all_iff.2 hle] with r hr
    exact monotone_nat_of_le_succ fun k => mul_le_mul_left (hr k) _
  · filter_upwards [ae_lt_top (hm 1) hfin, ae_restrict_mem measurableSet_Ioi] with r hr hr0
    have hr0' : 0 < r := hr0
    have h := tendsto_exitInt hθ (ξ := c r) (by rw [hcr r hr0']; exact hr0') hr.ne
    rw [hcr r hr0'] at h
    exact ENNReal.Tendsto.mul_const h (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 r)))

attribute [local irreducible] exitDens coneKernel entrance harm in
/-- **The law of the exit point.** -/
theorem map_exit_of {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}
    (hlife : n {q | q.2 = 0} = 0) (htail : ∀ t : ℝ≥0, 0 < t → n {q | t < q.2} < ⊤)
    (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ) (hmk : GapMarkov θ n)
    {H : ℝ} (hH0 : 0 < H)
    (hent : ∀ t : ℝ≥0, 0 < t → ageMeas n t = (volume.restrict (sector θ)).withDensity fun y =>
      ENNReal.ofReal (H * entrance (π / θ) t y)) :
    n.map (fun q => q.1 q.2) = onSides θ fun ξ => H * exitVertex (π / θ) ‖ξ‖ := by
  set p : ℝ := π / θ with hpdef
  have hGm := MoT.Pf.S02_C2iii.measurableSet_sector θ
  set τ : ℕ → ℝ≥0 := fun k => 1 / ((k : ℝ≥0) + 1) with hτ
  have hτ0 : ∀ k, 0 < τ k := fun k => by simp only [hτ]; positivity
  have hτr : ∀ k, ((τ k : ℝ≥0) : ℝ) = 1 / ((k : ℝ) + 1) := fun k => by simp [hτ]
  have hτanti : Antitone τ := fun a b hab =>
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
  set c0 : ℝ → ℂ := fun r => (r : ℂ) with hc0
  set c1 : ℝ → ℂ := fun r => r * Complex.exp (θ * Complex.I) with hc1
  have hc0m : Measurable c0 := Complex.measurable_ofReal
  have hc1m : Measurable c1 := Complex.measurable_ofReal.mul_const _
  have hc0r : ∀ r, 0 < r → ‖c0 r‖ = r := fun r hr => by simp [hc0, abs_of_pos hr]
  have hc1r : ∀ r, 0 < r → ‖c1 r‖ = r := fun r hr => by
    simp [hc1, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  have hc0a : ∀ r, 0 < r → (c0 r).arg = 0 := fun r hr => Complex.arg_ofReal_of_nonneg hr.le
  have hc1a : ∀ r, 0 < r → (c1 r).arg = θ := fun r hr => by
    have h1 : (Complex.exp (θ * Complex.I)).arg = θ := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    simp only [hc1]
    rw [Complex.arg_real_mul _ hr, h1]
  -- the exit points of the excursions older than `τ k`
  set N : ℕ → Set ℂ → ℝ≥0∞ := fun k A => ∫⁻ q in {q | τ k < q.2}, A.indicator 1 (q.1 q.2) ∂n with hN
  have hNeq : ∀ (k : ℕ) (A : Set ℂ), MeasurableSet A →
      N k A = ENNReal.ofReal H * ((∫⁻ r in Ioi (0 : ℝ), exitInt θ (1 / (k + 1)) (c0 r) * A.indicator 1 (c0 r))
        + ∫⁻ r in Ioi (0 : ℝ), exitInt θ (1 / (k + 1)) (c1 r) * A.indicator 1 (c1 r)) := by
    intro k A hA
    have h1A : Measurable (A.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hA
    set K : ℂ → ℝ≥0∞ := fun z => ∫⁻ ξ, A.indicator 1 ξ ∂onSides θ (fun ξ => exitDens p ξ z) with hK
    have hKm : Measurable K :=
      measurable_lintegral_exit (β := ℂ) (Φ := fun a => A.indicator 1 a.2) (h1A.comp measurable_snd) measurable_id
    have e1 : N k A = ∫⁻ z, K z ∂ageMeas n (τ k) := by
      have h := lintegral_exit_eq hθ hpath hmk (fun _ : Fin 1 => τ k) (hτ0 k) (Fin.strictMono_iff_lt_succ.2 fun i => i.elim0)
        (Φ := fun a => A.indicator 1 a.2) (h1A.comp measurable_snd)
      refine h.trans ?_
      exact (lintegral_map hKm (measurable_eval_fst _)).symm
    have hfm : Measurable fun z => ENNReal.ofReal (H * entrance p (τ k) z) :=
      ((measurable_entrance p _).const_mul H).ennreal_ofReal
    rw [e1, hent _ (hτ0 k), lintegral_withDensity_eq_lintegral_mul _ hfm hKm]
    have hside : ∀ c : ℝ → ℂ, Measurable c →
        Measurable (fun a : ℂ × ℝ => ENNReal.ofReal (entrance p (τ k) a.1)
          * ENNReal.ofReal (exitDens p (c a.2) a.1) * A.indicator 1 (c a.2)) := by
      intro c hc
      refine (((measurable_entrance p _).comp measurable_fst).ennreal_ofReal.mul ?_).mul
        (h1A.comp (hc.comp measurable_snd))
      exact ((measurable_exitDens₂ p).comp ((hc.comp measurable_snd).prodMk measurable_fst)).ennreal_ofReal
    have hswap : ∀ c : ℝ → ℂ, Measurable c →
        ∫⁻ z in sector θ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (entrance p (τ k) z)
            * ENNReal.ofReal (exitDens p (c r) z) * A.indicator 1 (c r)
          = ∫⁻ r in Ioi (0 : ℝ), exitInt θ (1 / (k + 1)) (c r) * A.indicator 1 (c r) := by
      intro c hc
      rw [lintegral_lintegral_swap (hside c hc).aemeasurable]
      refine lintegral_congr fun r => ?_
      rw [lintegral_mul_const]
      · rw [hτr]; rfl
      · exact (measurable_entrance p _).ennreal_ofReal.mul
          ((measurable_exitDens₂ p).comp measurable_prodMk_left).ennreal_ofReal
    have hpt : ∀ z ∈ sector θ, ((fun z => ENNReal.ofReal (H * entrance p (τ k) z)) * K) z
        = ENNReal.ofReal H * ((∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (entrance p (τ k) z)
              * ENNReal.ofReal (exitDens p (c0 r) z) * A.indicator 1 (c0 r))
          + ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (entrance p (τ k) z)
              * ENNReal.ofReal (exitDens p (c1 r) z) * A.indicator 1 (c1 r)) := by
      intro z _
      have hgm : Measurable fun ξ => exitDens p ξ z :=
        (measurable_exitDens₂ p).comp (measurable_id.prodMk measurable_const)
      have hpull : ∀ c : ℝ → ℂ, Measurable c →
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (entrance p (τ k) z) * ENNReal.ofReal (exitDens p (c r) z)
              * A.indicator 1 (c r)
            = ENNReal.ofReal (entrance p (τ k) z)
              * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitDens p (c r) z) * A.indicator 1 (c r) := by
        intro c hc
        rw [← lintegral_const_mul]
        · simp only [mul_assoc]
        · exact (hgm.comp hc).ennreal_ofReal.mul (h1A.comp hc)
      rw [Pi.mul_apply, ENNReal.ofReal_mul hH0.le, mul_assoc, hpull c0 hc0m, hpull c1 hc1m, ← mul_add]
      simp only [hK]
      rw [lintegral_onSides hgm h1A]
    rw [setLIntegral_congr_fun hGm hpt, lintegral_const_mul, lintegral_add_left, hswap c0 hc0m, hswap c1 hc1m]
    · exact (hside c0 hc0m).lintegral_prod_right'
    · exact ((hside c0 hc0m).lintegral_prod_right').add ((hside c1 hc1m).lintegral_prod_right')
  have hNmono : ∀ A : Set ℂ, Monotone fun k => N k A := fun A a b hab =>
    lintegral_mono_set fun q hq => lt_of_le_of_lt (hτanti hab) hq
  have hNfin : ∀ (k : ℕ) (A : Set ℂ), N k A ≠ ⊤ := by
    intro k A
    refine ne_top_of_le_ne_top (htail _ (hτ0 k)).ne ?_
    refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun q => ?_).trans (by simp)
    exact indicator_le_self' (fun _ _ => zero_le) _
  have hH' : ENNReal.ofReal H ≠ 0 := by simpa using hH0
  have hfin : ∀ (k : ℕ) (c : ℝ → ℂ), (c = c0 ∨ c = c1) →
      ∫⁻ r in Ioi (0 : ℝ), exitInt θ (1 / (k + 1)) (c r) ≠ ⊤ := by
    intro k c hc htop
    have h := hNfin k univ
    rw [hNeq k univ MeasurableSet.univ] at h
    simp only [indicator_univ, Pi.one_apply, mul_one] at h
    rcases hc with rfl | rfl
    · rw [htop, top_add, ENNReal.mul_top hH'] at h
      exact h rfl
    · rw [htop, add_top, ENNReal.mul_top hH'] at h
      exact h rfl
  have h10 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
  have hmono : ∀ c c' : ℝ → ℂ, ((c = c0 ∧ c' = c1) ∨ (c = c1 ∧ c' = c0)) → ∀ k : ℕ, ∀ B : Set ℝ,
      MeasurableSet B → B ⊆ Ioi 0 →
      ∫⁻ r in B, exitInt θ (1 / (k + 1)) (c r) ≤ ∫⁻ r in B, exitInt θ (1 / ((k + 1 : ℕ) + 1)) (c r) := by
    intro c c' hcc k B hB hB0
    obtain ⟨a, a', haa, hca, hc'a, hcr, hc'r⟩ : ∃ a a' : ℝ, a ≠ a' ∧ (∀ r, 0 < r → (c r).arg = a) ∧
        (∀ r, 0 < r → (c' r).arg = a') ∧ (∀ r, 0 < r → ‖c r‖ = r) ∧ (∀ r, 0 < r → ‖c' r‖ = r) := by
      rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, θ, hθ.1.ne, hc0a, hc1a, hc0r, hc1r⟩
      · exact ⟨θ, 0, hθ.1.ne', hc1a, hc0a, hc1r, hc0r⟩
    set A : Set ℂ := {ξ | ξ.arg = a ∧ ‖ξ‖ ∈ B} with hAdef
    have hA : MeasurableSet A :=
      (measurableSet_eq_fun Complex.measurable_arg measurable_const).inter (measurable_norm hB)
    have hon : ∀ t : ℝ, ∫⁻ r in Ioi (0 : ℝ), exitInt θ t (c r) * A.indicator 1 (c r)
        = ∫⁻ r in B, exitInt θ t (c r) := by
      intro t
      have h1 : ∀ r ∈ Ioi (0 : ℝ), exitInt θ t (c r) * A.indicator 1 (c r)
          = B.indicator (fun r => exitInt θ t (c r)) r := by
        intro r hr
        have hmemA : c r ∈ A ↔ r ∈ B := by
          simp only [hAdef, mem_setOf_eq, hca r hr, hcr r hr, true_and]
        by_cases h : r ∈ B
        · rw [indicator_of_mem h, indicator_of_mem (hmemA.2 h), Pi.one_apply, mul_one]
        · rw [indicator_of_notMem h, indicator_of_notMem (mt hmemA.1 h), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi h1, setLIntegral_indicator hB,
        inter_eq_self_of_subset_left hB0]
    have hoff : ∀ t : ℝ, ∫⁻ r in Ioi (0 : ℝ), exitInt θ t (c' r) * A.indicator 1 (c' r) = 0 := by
      intro t
      have h1 : ∀ r ∈ Ioi (0 : ℝ), exitInt θ t (c' r) * A.indicator 1 (c' r) = 0 := by
        intro r hr
        have : c' r ∉ A := fun h => haa (h.1.symm.trans (hc'a r hr))
        rw [indicator_of_notMem this, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_zero]
    have hval : ∀ j : ℕ, N j A = ENNReal.ofReal H * ∫⁻ r in B, exitInt θ (1 / (j + 1)) (c r) := by
      intro j
      rw [hNeq j A hA]
      rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hon, hoff, add_zero]
      · rw [hon, hoff, zero_add]
    have h := hNmono A (Nat.le_succ k)
    simp only [Nat.succ_eq_add_one] at h
    rw [hval, hval] at h
    exact (ENNReal.mul_le_mul_iff_right hH' ENNReal.ofReal_ne_top).1 h
  refine Measure.ext fun A hA => ?_
  have h1A : Measurable (A.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hA
  have hev : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 q.2 := measurable_eval₂
  set E : Set (C(ℝ≥0, ℂ) × ℝ≥0) := (fun q => q.1 q.2) ⁻¹' A with hE
  set Es : ℕ → Set (C(ℝ≥0, ℂ) × ℝ≥0) := fun k => E ∩ {q | τ k < q.2} with hEs
  have hEm : MeasurableSet E := hev hA
  have hNE : ∀ k, N k A = n (Es k) := by
    intro k
    have e : (fun q : C(ℝ≥0, ℂ) × ℝ≥0 => A.indicator (1 : ℂ → ℝ≥0∞) (q.1 q.2)) = E.indicator 1 := by
      funext q; rfl
    simp only [hN, e]
    rw [lintegral_indicator_one hEm, Measure.restrict_apply hEm]
  have hEmono : Monotone Es := fun a b hab =>
    inter_subset_inter_right _ fun q hq => lt_of_le_of_lt (hτanti hab) hq
  have hsup : n E = ⨆ k, n (Es k) := by
    rw [← hEmono.measure_iUnion]
    have hU : ⋃ k, Es k = E \ {q | q.2 = 0} := by
      ext q
      simp only [hEs, mem_iUnion, mem_inter_iff, mem_setOf_eq, Set.mem_diff, exists_and_left]
      refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => (lt_of_le_of_lt zero_le hk).ne', fun h => ?_⟩
      have h' : (0 : ℝ) < (q.2 : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt h'
      exact ⟨k, NNReal.coe_lt_coe.1 (by rw [hτr]; exact hk)⟩
    rw [hU, measure_sdiff_null hlife]
  have hlim : Tendsto (fun k => N k A) atTop (𝓝 (ENNReal.ofReal H
      * ((∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitVertex p r) * A.indicator 1 (c0 r))
        + ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitVertex p r) * A.indicator 1 (c1 r)))) := by
    have hray : ∀ c : ℝ → ℂ, Measurable c → (∀ r, 0 < r → ‖c r‖ = r) → (c = c0 ∨ c = c1) →
        (∀ k : ℕ, ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 0 →
          ∫⁻ r in B, exitInt θ (1 / (k + 1)) (c r) ≤ ∫⁻ r in B, exitInt θ (1 / ((k + 1 : ℕ) + 1)) (c r)) →
        Tendsto (fun k : ℕ => ∫⁻ r in Ioi (0 : ℝ), exitInt θ (1 / (k + 1)) (c r) * A.indicator 1 (c r)) atTop
          (𝓝 (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitVertex p r) * A.indicator 1 (c r))) := by
      intro c hc hcr hcc hm
      have h0 := hfin 0 c hcc
      rw [h10] at h0
      exact tendsto_ray hθ hc hcr h0 (fun k => hfin k c hcc) hm (g := fun r => A.indicator 1 (c r))
        (h1A.comp hc) fun r => indicator_le_self' (fun _ _ => zero_le) _
    have h0 := hray c0 hc0m hc0r (Or.inl rfl) (hmono c0 c1 (Or.inl ⟨rfl, rfl⟩))
    have h1 := hray c1 hc1m hc1r (Or.inr rfl) (hmono c1 c0 (Or.inr ⟨rfl, rfl⟩))
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal H) (h0.add h1) (Or.inr ENNReal.ofReal_ne_top)
    exact h.congr fun k => (hNeq k A hA).symm
  have hval : n E = ENNReal.ofReal H
      * ((∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitVertex p r) * A.indicator 1 (c0 r))
        + ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitVertex p r) * A.indicator 1 (c1 r)) := by
    have h := tendsto_atTop_iSup (hNmono A)
    rw [hsup, ← iSup_congr hNE]
    exact tendsto_nhds_unique h hlim
  rw [Measure.map_apply hev hA, ← hE, hval]
  have hgm : Measurable fun ξ : ℂ => H * exitVertex p ‖ξ‖ := by
    unfold exitVertex
    exact measurable_const.mul (measurable_const.mul (measurable_norm.pow_const _))
  rw [← lintegral_indicator_one hA, lintegral_onSides hgm h1A, mul_add]
  have hside : ∀ c : ℝ → ℂ, Measurable c → (∀ r, 0 < r → ‖c r‖ = r) →
      ENNReal.ofReal H * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (exitVertex p r) * A.indicator 1 (c r)
        = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (H * exitVertex p ‖c r‖) * A.indicator 1 (c r) := by
    intro c hc hcr
    have hm : Measurable fun r : ℝ => ENNReal.ofReal (exitVertex p r) * A.indicator 1 (c r) := by
      refine Measurable.mul (Measurable.ennreal_ofReal ?_) (h1A.comp hc)
      unfold exitVertex
      exact measurable_const.mul (measurable_id.pow_const _)
    rw [← lintegral_const_mul _ hm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [hcr r hr, ENNReal.ofReal_mul hH0.le, mul_assoc]
  rw [hside c0 hc0m hc0r, hside c1 hc1m hc1r]

end MoT.Pf.S02_C8b2
