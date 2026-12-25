import Mathlib

/-! # A finite sum of measures of finite Riesz energy on the plane has finite energy

The kernel `|z - v|^{-p}`, `0 < p < 2`, is a constant times `∫ |u - z|^{-α} |u - v|^{-α} du` with `α = p / 2 + 1`. Hence the
energy of `σ` is a constant times the square norm of its potential, and the square of a finite sum is at most a constant times
the sum of the squares. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace MoT.N23.Energy

def ker (α : ℝ) (u z : ℂ) : ℝ≥0∞ := edist u z ^ (-α)

theorem meas_ker (α : ℝ) {β : Type*} [MeasurableSpace β] {f g : β → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun b => ker α (f b) (g b) :=
  (hf.edist hg).pow_const _

def J (α : ℝ) (z v : ℂ) : ℝ≥0∞ := ∫⁻ u, ker α u z * ker α u v

private theorem ker_scale {α : ℝ} {a : ℂ} (ha : a ≠ 0) (w c z : ℂ) :
    ker α (a * w + z) (a * c + z) = ‖a‖ₑ ^ (-α) * ker α w c := by
  unfold ker
  rw [edist_add_right, edist_eq_enorm_sub, ← mul_sub, enorm_mul, edist_eq_enorm_sub,
    ENNReal.mul_rpow_of_ne_top enorm_ne_top enorm_ne_top]

theorem J_scale {α : ℝ} {z v : ℂ} (hzv : z ≠ v) : J α z v = edist z v ^ (2 - 2 * α) * J α 0 1 := by
  set a := v - z with ha_def
  have ha : a ≠ 0 := sub_ne_zero.2 hzv.symm
  have hn : (0 : ℝ) < Complex.normSq a := Complex.normSq_pos.2 ha
  have hdet : LinearMap.det (LinearMap.mulLeft ℝ a) = Complex.normSq a := by
    have : LinearMap.det (LinearMap.mulLeft ℝ a) = Algebra.norm ℝ a := rfl
    rw [this, Algebra.norm_complex_apply]
  have hmap : Measure.map (fun w => a * w) volume = ENNReal.ofReal (Complex.normSq a)⁻¹ • (volume : Measure ℂ) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) (f := LinearMap.mulLeft ℝ a)
      (by rw [hdet]; exact hn.ne')
    rw [hdet, abs_of_pos (inv_pos.2 hn)] at h
    exact h
  set F : ℂ → ℝ≥0∞ := fun u => ker α (u + z) z * ker α (u + z) v with hF
  have hFm : Measurable F := by
    have h1 : Measurable fun u : ℂ => ker α (u + z) z :=
      meas_ker α (measurable_add_const z) measurable_const
    have h2 : Measurable fun u : ℂ => ker α (u + z) v :=
      meas_ker α (measurable_add_const z) measurable_const
    exact h1.mul h2
  have h1 : J α z v = ∫⁻ u, F u := (lintegral_add_right_eq_self (fun u => ker α u z * ker α u v) z).symm
  have h2 : ∫⁻ w, F (a * w) = ENNReal.ofReal (Complex.normSq a)⁻¹ * ∫⁻ u, F u := by
    rw [← lintegral_map hFm (measurable_const_mul a), hmap, lintegral_smul_measure, smul_eq_mul]
  have h3 : ∫⁻ w, F (a * w) = ‖a‖ₑ ^ (-α) * ‖a‖ₑ ^ (-α) * J α 0 1 := by
    have e : ∀ w, F (a * w) = ‖a‖ₑ ^ (-α) * ‖a‖ₑ ^ (-α) * (ker α w 0 * ker α w 1) := by
      intro w
      have e0 := ker_scale (α := α) ha w 0 z
      have e1 := ker_scale (α := α) ha w 1 z
      rw [mul_zero, zero_add] at e0
      rw [mul_one, show a + z = v by rw [ha_def]; ring] at e1
      show ker α (a * w + z) z * ker α (a * w + z) v = _
      rw [e0, e1]
      ring
    simp_rw [e]
    have hm : Measurable fun w : ℂ => ker α w 0 * ker α w 1 :=
      (meas_ker α measurable_id measurable_const).mul (meas_ker α measurable_id measurable_const)
    rw [lintegral_const_mul _ hm]
    rfl
  have hone : ENNReal.ofReal (Complex.normSq a) * ENNReal.ofReal (Complex.normSq a)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hn.le, mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one]
  have hsq : ENNReal.ofReal (Complex.normSq a) = ‖a‖ₑ ^ (2 : ℝ) := by
    rw [Complex.normSq_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg a), ofReal_norm_eq_enorm, ← ENNReal.rpow_natCast]
    norm_num
  have h0 : ‖a‖ₑ ≠ 0 := by simpa using ha
  have he : edist z v = ‖a‖ₑ := by rw [edist_comm, edist_eq_enorm_sub]
  calc J α z v = ENNReal.ofReal (Complex.normSq a) * ∫⁻ w, F (a * w) := by
        rw [h1, h2, ← mul_assoc, hone, one_mul]
    _ = edist z v ^ (2 - 2 * α) * J α 0 1 := by
        rw [h3, hsq, he, ← mul_assoc, ← mul_assoc, ← ENNReal.rpow_add _ _ h0 enorm_ne_top,
          ← ENNReal.rpow_add _ _ h0 enorm_ne_top]
        ring_nf

private def rad (α y : ℝ) : ℝ := y ^ (-α) * (1 + y) ^ (-α)

private theorem lintegral_rad {α : ℝ} (h1 : 1 < α) (h2 : α < 2) : ∫⁻ w : ℂ, ENNReal.ofReal (rad α ‖w‖) < ⊤ := by
  have hint : Integrable (fun w : ℂ => rad α ‖w‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := rad α), Complex.finrank_real_complex]
    have hm : Measurable fun y : ℝ => y ^ (2 - 1) • rad α y := by
      unfold rad
      fun_prop
    have hpos : ∀ y : ℝ, 0 < y → ‖y ^ (2 - 1) • rad α y‖ = y * (y ^ (-α) * (1 + y) ^ (-α)) := by
      intro y hy
      have : 0 ≤ y * (y ^ (-α) * (1 + y) ^ (-α)) := by positivity
      rw [show y ^ (2 - 1) • rad α y = y * (y ^ (-α) * (1 + y) ^ (-α)) by simp [rad], Real.norm_of_nonneg this]
    have hmul : ∀ y : ℝ, 0 < y → y * y ^ (-α) = y ^ (1 - α) := by
      intro y hy
      rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_one]
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    refine IntegrableOn.union ?_ ?_
    · have hg : IntegrableOn (fun y : ℝ => y ^ (1 - α)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine Integrable.mono' hg hm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => ?_)
      rw [hpos y hy.1, ← mul_assoc, hmul y hy.1]
      refine mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _) ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hy.1]) (by linarith)
    · have hg : IntegrableOn (fun y : ℝ => y ^ (1 - 2 * α)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
      refine Integrable.mono' hg hm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y (hy : 1 < y) => ?_)
      have hy0 : 0 < y := one_pos.trans hy
      rw [hpos y hy0, ← mul_assoc, hmul y hy0, show 1 - 2 * α = (1 - α) + (-α) by ring, Real.rpow_add hy0]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy0.le _)
      exact Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (by linarith)
  exact hint.lintegral_lt_top

private theorem ker_bound {α : ℝ} (hα : 0 < α) {w c d : ℂ} (hc : w ≠ c) (hsum : 1 ≤ ‖w - c‖ + ‖w - d‖)
    (hle : ‖w - c‖ ≤ ‖w - d‖) :
    ker α w c * ker α w d ≤ ENNReal.ofReal (3 ^ α) * ENNReal.ofReal (rad α ‖w - c‖) := by
  set r := ‖w - c‖ with hr
  set s := ‖w - d‖ with hs
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have hs0 : 0 < s := hr0.trans_le hle
  have hk : ∀ e : ℂ, 0 < ‖w - e‖ → ker α w e = ENNReal.ofReal (‖w - e‖ ^ (-α)) := by
    intro e he
    unfold ker
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos he]
  rw [hk c hr0, hk d hs0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 ^ α)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (1 + r) / 3 ≤ s := by linarith
  have h4 : s ^ (-α) ≤ 3 ^ α * (1 + r) ^ (-α) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
  calc r ^ (-α) * s ^ (-α) ≤ r ^ (-α) * (3 ^ α * (1 + r) ^ (-α)) :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hr0.le _)
    _ = 3 ^ α * rad α r := by
        unfold rad
        ring

theorem J_one_lt_top {α : ℝ} (h1 : 1 < α) (h2 : α < 2) : J α 0 1 < ⊤ := by
  set g : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (rad α ‖w‖) with hg
  have hgm : Measurable g := by
    unfold g rad
    fun_prop
  have hb : ∀ᵐ w : ℂ, ker α w 0 * ker α w 1 ≤ ENNReal.ofReal (3 ^ α) * (g w + g (w - 1)) := by
    have h0 : ∀ᵐ w : ℂ, w ≠ 0 := by simp [ae_iff, measure_singleton]
    have h01 : ∀ᵐ w : ℂ, w ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0, h01] with w hw0 hw1
    have hsum : 1 ≤ ‖w - 0‖ + ‖w - 1‖ := by
      have := norm_sub_le w (w - 1)
      rw [sub_sub_cancel, norm_one] at this
      rwa [sub_zero]
    rcases le_total ‖w - 0‖ ‖w - 1‖ with h | h
    · refine (ker_bound (by linarith) hw0 hsum h).trans (mul_le_mul_right ?_ _)
      rw [sub_zero]
      exact le_self_add
    · rw [mul_comm]
      refine (ker_bound (by linarith) hw1 (by rwa [add_comm]) h).trans (mul_le_mul_right ?_ _)
      exact le_add_self
  refine (lintegral_mono_ae hb).trans_lt ?_
  have h3 : ∫⁻ w, g w < ⊤ := lintegral_rad h1 h2
  rw [lintegral_const_mul _ (show Measurable fun w => g w + g (w - 1) from hgm.add (hgm.comp (measurable_sub_const 1))),
    lintegral_add_left hgm, lintegral_sub_right_eq_self g 1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h3, h3⟩)

theorem J_one_ne_zero {α : ℝ} (hα : 0 < α) : J α 0 1 ≠ 0 := by
  intro h
  have hm : Measurable fun u : ℂ => ker α u 0 * ker α u 1 :=
    (meas_ker α measurable_id measurable_const).mul (meas_ker α measurable_id measurable_const)
  have h0 := (lintegral_eq_zero_iff hm).1 h
  have hk : ∀ u c : ℂ, ker α u c ≠ 0 := by
    intro u c hz
    rcases ENNReal.rpow_eq_zero_iff.1 hz with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · exact edist_ne_top u c h
  obtain ⟨u, hu⟩ := h0.exists
  exact mul_ne_zero (hk u 0) (hk u 1) hu

private theorem atom_null {p : ℝ} (hp : 0 < p) (σ : Measure ℂ)
    (h : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂σ ∂σ < ⊤) (a : ℂ) : σ {a} = 0 := by
  by_contra h0
  have h1 : ∫⁻ z in {a}, ∫⁻ v in {a}, edist z v ^ (-p) ∂σ ∂σ ≤ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂σ ∂σ :=
    (lintegral_mono fun z => setLIntegral_le_lintegral _ _).trans (setLIntegral_le_lintegral _ _)
  rw [lintegral_singleton, lintegral_singleton, edist_self,
    ENNReal.zero_rpow_of_neg (by linarith : -p < 0), ENNReal.top_mul h0, ENNReal.top_mul h0] at h1
  exact (h1.trans_lt h).false

private theorem sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) ≤ (s.card : ℝ≥0∞) * s.card * ∑ i ∈ s, f i * f i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image f hs
  have h : ∑ i ∈ s, f i ≤ s.card * f k := by
    refine (Finset.sum_le_card_nsmul s f (f k) hmax).trans_eq ?_
    rw [nsmul_eq_mul]
  calc (∑ i ∈ s, f i) * (∑ i ∈ s, f i) ≤ (s.card * f k) * (s.card * f k) := mul_le_mul' h h
    _ = s.card * s.card * (f k * f k) := by ring
    _ ≤ s.card * s.card * ∑ i ∈ s, f i * f i :=
        mul_le_mul_right (Finset.single_le_sum (f := fun i => f i * f i) (fun _ _ => zero_le) hk) _

/-- **A finite sum of finite measures of finite `p`-energy has finite `p`-energy**, `0 < p < 2`. -/
theorem energy_sum {ι : Type*} (s : Finset ι) (σ : ι → Measure ℂ) [∀ i, SFinite (σ i)] {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (h : ∀ i ∈ s, ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂(σ i) ∂(σ i) < ⊤) :
    ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂(∑ i ∈ s, σ i) ∂(∑ i ∈ s, σ i) < ⊤ := by
  set α := p / 2 + 1 with hα
  have h1 : 1 < α := by linarith
  have h2 : α < 2 := by linarith
  have hpα : 2 - 2 * α = -p := by rw [hα]; ring
  set c := J α 0 1 with hc
  have hc0 : c ≠ 0 := J_one_ne_zero (by linarith)
  have hct : c ≠ ⊤ := (J_one_lt_top h1 h2).ne
  set S := ∑ i ∈ s, σ i with hS
  have : SFinite S := by
    rw [hS, ← Measure.sum_coe_finset]
    infer_instance
  set U : Measure ℂ → ℂ → ℝ≥0∞ := fun τ u => ∫⁻ z, ker α u z ∂τ with hU
  have hker2 : Measurable fun q : ℂ × ℂ => ker α q.1 q.2 := meas_ker α measurable_fst measurable_snd
  have hUm : ∀ τ : Measure ℂ, SFinite τ → Measurable (U τ) := fun τ _ => hker2.lintegral_prod_right'
  -- the energy of `J` is the square norm of the potential
  have hsq : ∀ τ : Measure ℂ, SFinite τ → ∫⁻ z, ∫⁻ v, J α z v ∂τ ∂τ = ∫⁻ u, U τ u * U τ u := by
    intro τ hτ
    have hin : ∀ z, ∫⁻ v, J α z v ∂τ = ∫⁻ u, ker α u z * U τ u := by
      intro z
      unfold J
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun u => ?_
        exact lintegral_const_mul _ (meas_ker α measurable_const measurable_id)
      · refine Measurable.aemeasurable ?_
        exact (meas_ker α measurable_snd measurable_const).mul (meas_ker α measurable_snd measurable_fst)
    simp_rw [hin]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun u => ?_
      exact lintegral_mul_const _ (meas_ker α measurable_const measurable_id)
    · refine Measurable.aemeasurable ?_
      exact (meas_ker α measurable_snd measurable_fst).mul ((hUm τ hτ).comp measurable_snd)
  have hle : ∀ z v : ℂ, J α z v ≤ c * edist z v ^ (-p) := by
    intro z v
    by_cases hzv : z = v
    · rw [hzv, edist_self, ENNReal.zero_rpow_of_neg (by linarith : -p < 0), ENNReal.mul_top hc0]
      exact le_top
    · rw [J_scale hzv, hpα, mul_comm]
  have hat : ∀ i ∈ s, ∀ a, σ i {a} = 0 := fun i hi a => atom_null hp _ (h i hi) a
  have hSat : ∀ a, S {a} = 0 := fun a => by
    rw [hS, Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi => hat i hi a
  have hlow : c * ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂S ∂S ≤ ∫⁻ u, U S u * U S u := by
    rw [← hsq S this, ← lintegral_const_mul' _ _ hct]
    refine lintegral_mono fun z => ?_
    rw [← lintegral_const_mul' _ _ hct]
    refine lintegral_mono_ae ?_
    have hne : ∀ᵐ v ∂S, v ≠ z := by
      rw [ae_iff]
      simpa using hSat z
    filter_upwards [hne] with v hv
    rw [J_scale (Ne.symm hv), hpα, mul_comm]
  have hUS : ∀ u, U S u = ∑ i ∈ s, U (σ i) u := fun u => by
    simp only [hU, hS, lintegral_finsetSum_measure]
  have hfin : ∀ i ∈ s, ∫⁻ u, U (σ i) u * U (σ i) u < ⊤ := by
    intro i hi
    rw [← hsq (σ i) inferInstance]
    refine lt_of_le_of_lt (?_ : _ ≤ c * ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂(σ i) ∂(σ i)) (ENNReal.mul_lt_top hct.lt_top (h i hi))
    rw [← lintegral_const_mul' _ _ hct]
    refine lintegral_mono fun z => ?_
    rw [← lintegral_const_mul' _ _ hct]
    exact lintegral_mono fun v => hle z v
  have hbig : ∫⁻ u, U S u * U S u < ⊤ := by
    have hm : ∀ i ∈ s, Measurable fun u => U (σ i) u * U (σ i) u := fun i _ =>
      (hUm _ inferInstance).mul (hUm _ inferInstance)
    refine (lintegral_mono (g := fun u => (s.card : ℝ≥0∞) * s.card * ∑ i ∈ s, U (σ i) u * U (σ i) u)
      fun u => ?_).trans_lt ?_
    · rw [hUS u]
      exact sq_sum_le s fun i => U (σ i) u
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)),
      lintegral_finsetSum s hm]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _))
      (ENNReal.sum_lt_top.2 hfin)
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hc0, top_le_iff] at hlow
  exact hbig.ne hlow

end MoT.N23.Energy
