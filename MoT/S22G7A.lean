import MoT.S22G7AE
import MoT.SfcItemsDef

/-!
# 22.G7a: the field part of `p ≤ 4/k` (text 30-gap 167-222)

Under the tilt by `e^{-q T_y}`, `y = (2/γ) log(1/δ) + C₀`, five bad events have probability at most `1/10` each: the left
half of the radial path is not bounded by `M` up to `t` or `T_y < t`; the right half is not bounded; the lateral field has a small disk of the net; one of the two lengths
up to `e^{-T_y}` is at least `δ`. Off them `dist ≥ e^{-T_y}/2`, and the tilt has the mean `δ^{4/k} e^{-2C₀/γ}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S22G7A

open Anc S04L4 S04L5 S03S2 MoT.Sfc

variable {γ : ℝ}

/-- Off the bad events the distance is at least `e^{-T_y}/2`. -/
theorem off_bad (hγ : γ ∈ Ioo 0 2) {d y δ L M a ρ : ℝ} (hd : 0 ≤ d) (hy : 0 < y) {τ : ℝ≥0} (hτ : Real.log 8 ≤ τ) {t : Set ℂ}
    (hK : ∀ z ∈ t, ∀ w ∈ Metric.closedBall z ρ, |Real.log ‖w‖| ≤ τ) (hL : Real.exp (-(γ / 2 * y)) * L ≤ δ) :
    ∀ᵐ z ∂Pr d, ¬ (Lev.lastVisit z.1.2 y < τ ∨ z.1.2 ∈ Hi τ M) → z.1.1 ∉ Hi τ M →
      (¬ ∃ w ∈ t, qArea γ (latField γ z.2) (Metric.closedBall w ρ) < ENNReal.ofReal a) →
      (∀ s, ¬ ENNReal.ofReal L ≤ Lam γ s (S04L2.fwdT y (Lev.lastVisit z.1.2 y, z.1.2), lat y (z.1.2, z.2))) →
      Real.exp (-(Lev.lastVisit z.1.2 y : ℝ)) / 2 ≤ dist γ δ (Real.exp (-(γ * M)) * a) ρ t (fld γ z) := by
  filter_upwards [ae_tme d, ae_gd hd, Measure.quasiMeasurePreserving_snd.ae (ae_Gl hγ), Measure.quasiMeasurePreserving_snd.ae (ae_area hγ),
    ae_dil hγ d y] with z hT hG hY hA hD h1 h2 h3 h4
  push Not at h1 h3 h4
  refine half_le_dist (Real.exp_pos _) ?_ (fun w hw => ?_) fun s => ?_
  · have h5 : (τ : ℝ) ≤ Lev.lastVisit z.1.2 y := NNReal.coe_le_coe.2 h1.1
    calc Real.exp (-(Lev.lastVisit z.1.2 y : ℝ)) ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  · refine le_trans ?_ (area_ge hγ hA hT Metric.isClosed_closedBall.measurableSet (hK w hw) fun x hx => two_bound hG h2 h1.2 hx)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right (h3 w hw) _
  · have h5 := len_last hγ s hy hG hT hY hD
    refine lt_of_eq_of_lt h5 (lt_of_lt_of_le ?_ (ENNReal.ofReal_le_ofReal hL))
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top (h4 s)

/-- `e^{-q T} ≤ 2^q f^q` if `f ≥ e^{-T}/2`. -/
theorem wt_le {q y f : ℝ} (hq : 0 < q) {r : HalfPath} (h : Real.exp (-(Lev.lastVisit r y : ℝ)) / 2 ≤ f) :
    wt q y r ≤ ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (f ^ q) := by
  have hE := Real.exp_pos (-(Lev.lastVisit r y : ℝ))
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow two_pos.le (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show -q * (Lev.lastVisit r y : ℝ) = -(Lev.lastVisit r y : ℝ) * q by ring, Real.exp_mul]
  exact Real.rpow_le_rpow hE.le (by linarith) hq.le

/-- **The estimate**, with all constants given. -/
theorem core (hγ : γ ∈ Ioo 0 2) {d q y δ L M a ρ : ℝ} (hd : 0 ≤ d) (hq : 0 < q) (hM : M < y) (hy : 0 < y) {τ : ℝ≥0} (hτ : Real.log 8 ≤ τ)
    {t : Set ℂ} (ht : t.Finite) (hK : ∀ z ∈ t, ∀ w ∈ Metric.closedBall z ρ, |Real.log ‖w‖| ≤ τ) (hL : Real.exp (-(γ / 2 * y)) * L ≤ δ)
    {ε : ℝ≥0∞} (hε : ε * 5 = 2⁻¹) (b1 : Cl 2 (√(d ^ 2 + 4 * q)) (Hi τ M) ≤ ε) (b2 : Dl 2 d (Hi τ M) ≤ ε)
    (b3 : gaussField hWin latH {Y | ∃ w ∈ t, qArea γ (latField γ Y) (Metric.closedBall w ρ) < ENNReal.ofReal a} ≤ ε)
    (b4 : ∀ s, (Cl 2 d).prod (gaussField hWin latH) {z | ENNReal.ofReal L ≤ Lam γ s z} ≤ ε) :
    Zt d q y * 2⁻¹ ≤ ENNReal.ofReal (2 ^ q) * ∫⁻ z, ENNReal.ofReal (dist γ δ (Real.exp (-(γ * M)) * a) ρ t (fld γ z) ^ q) ∂Pr d := by
  set D : HField → ℝ := dist γ δ (Real.exp (-(γ * M)) * a) ρ t with hDd
  have mfld : Measurable (fld γ) := (measurable_fieldOf γ).comp ((measurable_two.comp measurable_fst).prodMk measurable_snd)
  set A : Set HField := {Y | ∃ w ∈ t, qArea γ (latField γ Y) (Metric.closedBall w ρ) < ENNReal.ofReal a} with hA
  have mA : MeasurableSet A := by
    have e : A = ⋃ w ∈ t, {Y | qArea γ (latField γ Y) (Metric.closedBall w ρ) < ENNReal.ofReal a} := by ext Y; simp [hA]
    rw [e]
    exact ht.measurableSet_biUnion fun w _ => measurableSet_lt
      ((measurable_area γ Metric.isClosed_closedBall.measurableSet).comp (measurable_latField γ)) measurable_const
  set R : Set HalfPath := {x | Lev.lastVisit x y < τ ∨ x ∈ Hi τ M} with hR
  have mR : MeasurableSet R := (measurableSet_lt (S04L2.measurable_lastVisit y) measurable_const).union (measurableSet_Hi τ M)
  let B : Side → Set (HalfPath × HField) := fun s => {z | ENNReal.ofReal L ≤ Lam γ s z}
  have mB : ∀ s, MeasurableSet (B s) := fun s => measurableSet_le measurable_const (measurable_Lam γ s)
  let j : (HalfPath × HalfPath) × HField → HalfPath × HField := fun z => (S04L2.fwdT y (Lev.lastVisit z.1.2 y, z.1.2), lat y (z.1.2, z.2))
  have mj : Measurable j := by
    have h1 : Measurable fun r : HalfPath => S04L2.fwdT y (Lev.lastVisit r y, r) :=
      (S04L2.continuous_fwdT y).measurable.comp ((S04L2.measurable_lastVisit y).prodMk measurable_id)
    exact (h1.comp measurable_fst.snd).prodMk ((measurable_lat y).comp (measurable_fst.snd.prodMk measurable_snd))
  have mw := measurable_wS q y
  let g0 : (HalfPath × HalfPath) × HField → ℝ≥0∞ := fun z => ENNReal.ofReal (D (fld γ z) ^ q)
  let g1 : (HalfPath × HalfPath) × HField → ℝ≥0∞ := fun z => wS q y z * R.indicator 1 z.1.2
  let g2 : (HalfPath × HalfPath) × HField → ℝ≥0∞ := fun z => wS q y z * (Hi τ M).indicator 1 z.1.1
  let g3 : (HalfPath × HalfPath) × HField → ℝ≥0∞ := fun z => wS q y z * A.indicator 1 z.2
  let g4 : Side → (HalfPath × HalfPath) × HField → ℝ≥0∞ := fun s z => wS q y z * (B s).indicator 1 (j z)
  have m0 : Measurable g0 := (((measurable_dist ht).comp mfld).pow_const q).ennreal_ofReal
  have m1 : Measurable g1 := mw.mul ((measurable_one.indicator mR).comp measurable_fst.snd)
  have m2 : Measurable g2 := mw.mul ((measurable_one.indicator (measurableSet_Hi τ M)).comp measurable_fst.fst)
  have m3 : Measurable g3 := mw.mul ((measurable_one.indicator mA).comp measurable_snd)
  have m4 : ∀ s, Measurable (g4 s) := fun s => mw.mul ((measurable_one.indicator (mB s)).comp mj)
  have key : ∀ᵐ z ∂Pr d, wS q y z ≤ ENNReal.ofReal (2 ^ q) * g0 z + (g1 z + (g2 z + (g3 z + (g4 .left z + g4 .right z)))) := by
    filter_upwards [off_bad (a := a) (M := M) hγ hd hy hτ hK hL] with z hz
    by_cases h1 : z.1.2 ∈ R
    · have : g1 z = wS q y z := by show _ * R.indicator 1 z.1.2 = _; rw [indicator_of_mem h1, Pi.one_apply, mul_one]
      rw [this]; exact le_self_add.trans le_add_self
    by_cases h2 : z.1.1 ∈ Hi τ M
    · have : g2 z = wS q y z := by show _ * (Hi τ M).indicator 1 z.1.1 = _; rw [indicator_of_mem h2, Pi.one_apply, mul_one]
      rw [this]; exact (le_self_add.trans le_add_self).trans le_add_self
    by_cases h3 : z.2 ∈ A
    · have : g3 z = wS q y z := by show _ * A.indicator 1 z.2 = _; rw [indicator_of_mem h3, Pi.one_apply, mul_one]
      rw [this]; exact ((le_self_add.trans le_add_self).trans le_add_self).trans le_add_self
    have h4 : ∀ s, j z ∈ B s → g4 s z = wS q y z := fun s h => by
      show _ * (B s).indicator 1 (j z) = _; rw [indicator_of_mem h, Pi.one_apply, mul_one]
    by_cases h5 : j z ∈ B .left
    · rw [h4 _ h5]; exact (((le_self_add.trans le_add_self).trans le_add_self).trans le_add_self).trans le_add_self
    by_cases h6 : j z ∈ B .right
    · rw [h4 _ h6]; exact (((le_add_self.trans le_add_self).trans le_add_self).trans le_add_self).trans le_add_self
    exact (wt_le hq (hz h1 h2 h3 fun s => by cases s; exacts [h5, h6])).trans le_self_add
  have hI := lintegral_mono_ae key
  rw [wS_one hd hq hy, lintegral_add_left (m0.const_mul _), lintegral_add_left m1, lintegral_add_left m2, lintegral_add_left m3,
    lintegral_add_left (m4 _), lintegral_const_mul _ m0] at hI
  have c1 : ∫⁻ z, g1 z ∂Pr d ≤ Zt d q y * ε := (bad_left hd hq hy τ hM).trans (mul_le_mul_right b1 _)
  have c2 : ∫⁻ z, g2 z ∂Pr d ≤ Zt d q y * ε := (bad_right hd hq hy (measurableSet_Hi τ M)).le.trans (mul_le_mul_right b2 _)
  have c3 : ∫⁻ z, g3 z ∂Pr d ≤ Zt d q y * ε := (bad_lat hd hq hy mA).le.trans (mul_le_mul_right b3 _)
  have c4 : ∀ s, ∫⁻ z, g4 s z ∂Pr d ≤ Zt d q y * ε := fun s => (bad_len hd hq hy s L).le.trans (mul_le_mul_right (b4 s) _)
  have hsum : ∫⁻ z, g1 z ∂Pr d + (∫⁻ z, g2 z ∂Pr d + (∫⁻ z, g3 z ∂Pr d + (∫⁻ z, g4 .left z ∂Pr d + ∫⁻ z, g4 .right z ∂Pr d))) ≤
      Zt d q y * 2⁻¹ := by
    refine (add_le_add c1 (add_le_add c2 (add_le_add c3 (add_le_add (c4 _) (c4 _))))).trans_eq ?_
    rw [← hε]; ring
  have hZ : Zt d q y * 2⁻¹ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have h7 : Zt d q y * 2⁻¹ + Zt d q y * 2⁻¹ ≤ ENNReal.ofReal (2 ^ q) * ∫⁻ z, g0 z ∂Pr d + Zt d q y * 2⁻¹ := by
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    exact hI.trans (by gcongr)
  exact (ENNReal.add_le_add_iff_right hZ).1 h7

/-- The exponent: `√(d² + 4q) = (6 - k)/γ`. -/
theorem sqrt_eq (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) :
    (√(wedgeDrift γ (2 - γ ^ 2 / 2) ^ 2 + 4 * (kappa' γ / 2 - 2)) - wedgeDrift γ (2 - γ ^ 2 / 2)) / 2 = 2 / γ := by
  have h0 := hγ.1.ne'
  have e : wedgeDrift γ (2 - γ ^ 2 / 2) ^ 2 + 4 * (kappa' γ / 2 - 2) = ((6 - γ ^ 2) / γ) ^ 2 := by
    unfold wedgeDrift kappa'; field_simp; ring
  rw [e, Real.sqrt_sq (div_nonneg (by linarith) hγ.1.le)]
  unfold wedgeDrift; field_simp; ring

/-- **22.G7, the field part**. -/
theorem n22_G7a : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) {B : Set ℂ} (hB : IsCompact B) {ρ : ℝ} (hρ : 0 < ρ)
    (hBρ : ∀ z ∈ B, Metric.closedBall z ρ ⊆ QuantumZipper.H),
    ∃ c₁ c δ₀ : ℝ, 0 < c₁ ∧ 0 < c ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ f : HField → ℝ, Measurable f ∧ (∀ h₀, f h₀ ∈ Ico (0 : ℝ) (1 / 4)) ∧
      (∀ᵐ h₀ ∂thickField γ (2 - γ ^ 2 / 2), 0 < f h₀ → (∀ i, bankLen γ h₀ i (Ioc 0 (f h₀)) < ENNReal.ofReal δ) ∧
        ∀ z ∈ B, ENNReal.ofReal c₁ ≤ qArea γ h₀ (Metric.closedBall z ρ)) ∧
      c * δ ^ (4 / γ ^ 2) ≤ ∫ h₀, f h₀ ^ (kappa' γ / 2 - 2) ∂thickField γ (2 - γ ^ 2 / 2) := by
  intro γ hγ hk B hB ρ hρ hBρ
  have h0 := hγ.1
  set d := wedgeDrift γ (2 - γ ^ 2 / 2) with hdd
  set q := kappa' γ / 2 - 2 with hqd
  have hW : γ ^ 2 / 2 ≤ 2 - γ ^ 2 / 2 := by linarith
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.2 hW) h0.le
  have hq : 0 < q := by
    have : 4 < kappa' γ := by unfold kappa'; rw [lt_div_iff₀ (by positivity)]; linarith
    rw [hqd]; linarith
  -- the net
  obtain ⟨t, htB, ht, hcov⟩ := hB.finite_cover_balls (half_pos hρ)
  have hsub : ∀ z ∈ t, Metric.closedBall z (ρ / 2) ⊆ points hWin := fun z hz =>
    (Metric.closedBall_subset_closedBall (half_le_self hρ.le)).trans (hBρ z (htB hz))
  have hKc : IsCompact (⋃ z ∈ t, Metric.closedBall z (ρ / 2)) := ht.isCompact_biUnion fun z _ => isCompact_closedBall z _
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (f := fun z : ℂ => Real.log ‖z‖)
    (ContinuousOn.log continuous_norm.continuousOn fun z hz => by
      obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 hz
      exact norm_ne_zero_iff.2 (half_nz (hsub w hw h)))
  set τ : ℝ≥0 := (max C (Real.log 8)).toNNReal with hτd
  have hτ8 : Real.log 8 ≤ τ := (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have hK : ∀ z ∈ t, ∀ w ∈ Metric.closedBall z (ρ / 2), |Real.log ‖w‖| ≤ τ := fun z hz w hw =>
    (hC w (mem_iUnion₂.2 ⟨z, hz, hw⟩)).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
  -- the constants
  set ε : ℝ≥0∞ := 10⁻¹ with hεd
  have hε0 : 0 < ε := ENNReal.inv_pos.2 (by norm_num)
  have hε : ε * 5 = 2⁻¹ := by
    rw [hεd, show (10 : ℝ≥0∞) = 2 * 5 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  obtain ⟨M₁, hM₁⟩ := small_Hi (Cl 2 (√(d ^ 2 + 4 * q))) τ hε0
  obtain ⟨M₂, hM₂⟩ := small_Hi (Dl 2 d) τ hε0
  set M := max (max M₁ M₂) 0 with hMd
  obtain ⟨a, ha, b3⟩ := small_area hγ ht (half_pos hρ) hsub hε0
  obtain ⟨L, hL1, b4⟩ := small_Lam hγ hW hε0
  set C₀ := max (M + 1) (2 / γ * Real.log L) with hC₀
  refine ⟨Real.exp (-(γ * M)) * a, Real.exp (-(2 / γ * C₀)) / (2 * 2 ^ q), 1, mul_pos (Real.exp_pos _) ha, by positivity, one_pos, fun δ hδ =>
    ⟨dist γ δ (Real.exp (-(γ * M)) * a) (ρ / 2) t, measurable_dist ht, dist_mem, ae_of_all _ fun h hf => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := dist_spec hf
    refine ⟨h1, fun z hz => ?_⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hcov hz)
    refine (h2 w hw).trans (measure_mono (Metric.closedBall_subset_closedBall' ?_))
    have : Dist.dist w z < ρ / 2 := by rw [dist_comm]; exact hzw
    linarith
  · set y := 2 / γ * Real.log (1 / δ) + C₀ with hyd
    have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ.1]; linarith [hδ.2])
    have hMy : M < y := by
      have h1 : 0 < 2 / γ * Real.log (1 / δ) := by positivity
      have h2 : M + 1 ≤ C₀ := le_max_left _ _
      rw [hyd]; linarith
    have hy : 0 < y := (le_max_right _ _).trans_lt hMy
    have hLy : Real.exp (-(γ / 2 * y)) * L ≤ δ := by
      have h1 : Real.log L ≤ γ / 2 * C₀ := by
        have := mul_le_mul_of_nonneg_left (le_max_right (M + 1) (2 / γ * Real.log L)) (half_pos h0).le
        rwa [show γ / 2 * (2 / γ * Real.log L) = Real.log L by field_simp] at this
      calc Real.exp (-(γ / 2 * y)) * L = Real.exp (-(γ / 2 * y)) * Real.exp (Real.log L) := by rw [Real.exp_log (by linarith)]
        _ = Real.exp (-(γ / 2 * y) + Real.log L) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 (by
            have : γ / 2 * y = -Real.log δ + γ / 2 * C₀ := by
              rw [hyd, one_div, Real.log_inv]; field_simp
            linarith)
        _ = δ := Real.exp_log hδ.1
    have hc := core hγ hd hq hMy hy hτ8 ht hK hLy hε (hM₁ M ((le_max_left _ _).trans (le_max_left _ _)))
      (hM₂ M ((le_max_right _ _).trans (le_max_left _ _))) b3 b4
    set D := dist γ δ (Real.exp (-(γ * M)) * a) (ρ / 2) t with hD
    have hDm : ∀ h, D h ∈ Ico (0 : ℝ) (1 / 4) := dist_mem
    have mDq : Measurable fun h => ENNReal.ofReal (D h ^ q) := ((measurable_dist ht).pow_const q).ennreal_ofReal
    have hi : Integrable (fun h => D h ^ q) (thickField γ (2 - γ ^ 2 / 2)) := by
      refine Integrable.of_bound ((measurable_dist ht).pow_const q).aestronglyMeasurable 1 (ae_of_all _ fun h => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hDm h).1 _)]
      exact Real.rpow_le_one (hDm h).1 (by linarith [(hDm h).2]) hq.le
    have h8 := (mp_fld γ (2 - γ ^ 2 / 2)).lintegral_comp mDq
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun h => Real.rpow_nonneg (hDm h).1 _)] at h8
    rw [h8, ← ENNReal.ofReal_mul (by positivity)] at hc
    have h9 : Zt d q y * 2⁻¹ = ENNReal.ofReal (Real.exp (-(2 / γ * y)) * 2⁻¹) := by
      unfold Zt
      rw [sqrt_eq hγ hk, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [h9, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun h => Real.rpow_nonneg (hDm h).1 _))] at hc
    have h10 : Real.exp (-(2 / γ * y)) = Real.exp (-(2 / γ * C₀)) * δ ^ (4 / γ ^ 2) := by
      rw [Real.rpow_def_of_pos hδ.1, ← Real.exp_add, hyd, one_div, Real.log_inv]
      congr 1; field_simp; ring
    rw [h10] at hc
    have h2q : (0 : ℝ) < 2 ^ q := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

end MoT.S22G7A
