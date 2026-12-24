import MoT.Pf.S02_C3
import MoT.Pf.S02_C4

/-!
# Number 2.C6 (Lemma 2.3, second part): gaps and simultaneous records exist when `θ > π/2`

Second moment method for the good times `t ∈ [1,2]` at which `B_s - B_t` stays in a closed cone narrower than the
sector, `s ∈ [0,t]`, and `-B_t` lies in a disk. The bounds are those of the killed kernel of the narrower sector,
applied to the reversed path. A good time is a simultaneous running minimum of both coordinates, and the last return
of the reversed path to its value there is an ancestor.
-/

universe u

noncomputable section

namespace MoT.Pf.S02_C6

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate RealInnerProductSpace
open MoT.Lev InteractingSLE MoT.Pf.S02_C2i MoT.Pf.S02_C2ii MoT.Pf.S02_C2iii MoT.Pf.S02_C3

/-! ## Rotation of planar Brownian motion -/

lemma charFun_planarGaussian (v : ℝ≥0) (t : ℂ) :
    charFun (planarGaussian v) t = Complex.exp (-((v : ℂ) * (‖t‖ : ℂ) ^ 2 / 2)) := by
  have h1 : ∀ s : ℝ, ∫ x, Complex.exp ((s : ℂ) * x * Complex.I) ∂(gaussianReal 0 v)
      = Complex.exp (-((v : ℂ) * (s : ℂ) ^ 2 / 2)) := by
    intro s
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have h2 : ∀ p : ℝ × ℝ, Complex.exp ((⟪Complex.measurableEquivRealProd.symm p, t⟫ : ℂ) * Complex.I)
      = Complex.exp ((t.re : ℂ) * p.1 * Complex.I) * Complex.exp ((t.im : ℂ) * p.2 * Complex.I) := by
    intro p
    have e : ⟪Complex.measurableEquivRealProd.symm p, t⟫ = t.re * p.1 + t.im * p.2 := by
      rw [Complex.inner]
      simp [Complex.mul_re, Complex.measurableEquivRealProd, Complex.equivRealProd]
    rw [← Complex.exp_add, e]
    push_cast
    ring_nf
  rw [charFun_apply, planarGaussian, integral_map_equiv]
  simp only [h2]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((t.re : ℂ) * x * Complex.I))
    (fun y : ℝ => Complex.exp ((t.im : ℂ) * y * Complex.I)), h1, h1, ← Complex.exp_add]
  congr 1
  have e : (‖t‖ : ℂ) ^ 2 = (t.re : ℂ) ^ 2 + (t.im : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
    push_cast
    ring
  rw [e]
  ring

lemma planarGaussian_map_mul {c : ℂ} (hc : ‖c‖ = 1) (v : ℝ≥0) :
    (planarGaussian v).map (fun z => c * z) = planarGaussian v := by
  have : IsProbabilityMeasure ((planarGaussian v).map (fun z => c * z)) :=
    ⟨by rw [Measure.map_apply (measurable_const_mul c) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h : ∀ x : ℂ, ⟪c * x, t⟫ = ⟪x, conj c * t⟫ := by
    intro x
    simp only [Complex.inner, map_mul]
    congr 1
    ring
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp only [h]
  rw [← charFun_apply, charFun_planarGaussian, charFun_planarGaussian, norm_mul, Complex.norm_conj, hc, one_mul]

lemma isPlanarBrownian_move {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {c : ℂ} (hc : ‖c‖ = 1) (v : ℂ) :
    IsPlanarBrownian 𝓕 (fun t ω => c * (v + B t ω)) P := by
  have e : ∀ s t : ℝ≥0, (fun ω => c * (v + B t ω) - c * (v + B s ω)) = (fun z => c * z) ∘ fun ω => B t ω - B s ω := by
    intro s t
    funext ω
    simp only [Function.comp]
    ring
  refine ⟨fun t => ((hB.measurable t).const_add v).const_mul c,
    fun ω => continuous_const.mul (continuous_const.add (hB.continuous ω)), fun s t hst => ?_, fun s t hst => ?_⟩
  · rw [e, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hB.indep s t hst)
      (MeasurableSpace.comap_mono (measurable_const_mul c).comap_le)
  · rw [e, ← Measure.map_map (measurable_const_mul c)
      (show Measurable fun ω => B t ω - B s ω from (hB.measurable' t).sub (hB.measurable' s)),
      hB.map_sub s t hst, planarGaussian_map_mul hc]

/-! ## The narrower cone -/

/-- The rotation which takes the narrower sector of aperture `θ'`, with the bisector of the sector of aperture `θ`,
to the sector of aperture `θ'`. -/
def turn (θ θ' : ℝ) : ℂ := Complex.exp (((-((θ - θ') / 2) : ℝ) : ℂ) * Complex.I)

/-- The unit vector of the bisector. -/
def mid (θ : ℝ) : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)

/-- The closed narrower cone. -/
def cone (θ θ' : ℝ) : Set ℂ := {y | 0 ≤ (turn θ θ' * y).im ∧ 0 ≤ (MoT.Pf.S02_C3.refl θ' (turn θ θ' * y)).im}

lemma norm_turn (θ θ' : ℝ) : ‖turn θ θ'‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma norm_mid (θ : ℝ) : ‖mid θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma turn_mul_mid (θ θ' : ℝ) : turn θ θ' * mid θ = mid θ' := by
  unfold turn mid
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma refl_mid (θ : ℝ) : MoT.Pf.S02_C3.refl θ (mid θ) = mid θ := by
  unfold MoT.Pf.S02_C3.refl mid
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma mid_im (θ : ℝ) : (mid θ).im = Real.sin (θ / 2) := Complex.exp_ofReal_mul_I_im _

lemma mid_im_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 0 < (mid θ).im := by
  rw [mid_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])

lemma arg_mid {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : (mid θ).arg = θ / 2 := by
  unfold mid
  rw [Complex.exp_mul_I]
  have := Complex.arg_mul_cos_add_sin_mul_I (r := 1) one_pos (θ := θ / 2)
    ⟨by linarith [Real.pi_pos, hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  rwa [Complex.ofReal_one, one_mul] at this

lemma turn_add (θ θ' r : ℝ) (y : ℂ) :
    turn θ θ' * (y + (r : ℂ) * mid θ) = turn θ θ' * y + (r : ℂ) * mid θ' := by
  rw [mul_add, mul_left_comm, turn_mul_mid]

lemma refl_add (θ r : ℝ) (a : ℂ) : MoT.Pf.S02_C3.refl θ (a + (r : ℂ) * mid θ)
    = MoT.Pf.S02_C3.refl θ a + (r : ℂ) * mid θ := by
  have h := refl_mid θ
  unfold MoT.Pf.S02_C3.refl at h ⊢
  rw [map_add, map_mul, Complex.conj_ofReal, mul_add, mul_left_comm, h]

/-- Adding a positive multiple of the bisector takes the closed cone into the open narrower sector. -/
lemma add_mem_open {θ θ' r : ℝ} (hθ' : θ' ∈ Ioo 0 π) (hr : 0 < r) {y : ℂ} (hy : y ∈ cone θ θ') :
    turn θ θ' * (y + (r : ℂ) * mid θ) ∈ sector θ' := by
  rw [MoT.Pf.S02_C3.mem_sector_iff hθ', turn_add, refl_add]
  simp only [Complex.add_im, Complex.im_ofReal_mul]
  have := mul_pos hr (mid_im_pos hθ')
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma add_mem_cone {θ θ' r : ℝ} (hθ' : θ' ∈ Ioo 0 π) (hr : 0 ≤ r) {y : ℂ} (hy : y ∈ cone θ θ') :
    y + (r : ℂ) * mid θ ∈ cone θ θ' := by
  have := mul_nonneg hr (mid_im_pos hθ').le
  refine ⟨?_, ?_⟩
  · rw [turn_add]
    simp only [Complex.add_im, Complex.im_ofReal_mul]
    linarith [hy.1]
  · rw [turn_add, refl_add]
    simp only [Complex.add_im, Complex.im_ofReal_mul]
    linarith [hy.2]

lemma mem_cone_of_open {θ θ' : ℝ} (hθ' : θ' ∈ Ioo 0 π) {y : ℂ} (hy : turn θ θ' * y ∈ sector θ') :
    y ∈ cone θ θ' := by
  rw [MoT.Pf.S02_C3.mem_sector_iff hθ'] at hy
  exact ⟨hy.1.le, hy.2.le⟩

lemma isClosed_cone (θ θ' : ℝ) : IsClosed (cone θ θ') := by
  have h1 : Continuous fun y : ℂ => turn θ θ' * y := continuous_const.mul continuous_id
  exact (isClosed_le continuous_const (Complex.continuous_im.comp h1)).inter
    (isClosed_le continuous_const (Complex.continuous_im.comp ((isometry_refl θ').continuous.comp h1)))

/-- The closed narrower cone, without its vertex, is inside the open sector. -/
lemma eq_zero_or_mem_sector {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 π) (hθ' : θ' ∈ Ioo 0 π) (hlt : θ' < θ) {y : ℂ}
    (hy : y ∈ cone θ θ') : y = 0 ∨ y ∈ sector θ := by
  rcases eq_or_ne y 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  set z : ℂ := turn θ θ' * y with hz
  have hz0 : z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) h0
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have ha0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hy.1
  have haθ : z.arg ≤ θ' := by
    by_contra h
    push Not at h
    have h2 := hy.2
    rw [← hz, refl_polar, Complex.im_ofReal_mul] at h2
    have h3 : (Complex.cos ((θ' - z.arg : ℝ) : ℂ) + Complex.sin ((θ' - z.arg : ℝ) : ℂ) * Complex.I).im
        = Real.sin (θ' - z.arg) := by
      rw [Complex.add_im, Complex.mul_I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, zero_add]
    rw [h3] at h2
    have h4 : Real.sin (θ' - z.arg) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Complex.arg_le_pi z, hθ'.1])
    exact not_le.2 (mul_neg_of_pos_of_neg hzn h4) h2
  set α : ℝ := (θ - θ') / 2 with hα
  have hy' : y = (‖z‖ : ℂ) * (Complex.cos ((z.arg + α : ℝ) : ℂ) + Complex.sin ((z.arg + α : ℝ) : ℂ) * Complex.I) := by
    have h1 : y = Complex.exp ((α : ℂ) * Complex.I) * z := by
      rw [hz]
      unfold turn
      rw [← mul_assoc, ← Complex.exp_add, ← hα]
      have e : (α : ℂ) * Complex.I + ((-α : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [e, Complex.exp_zero, one_mul]
    conv_lhs => rw [h1, ← Complex.norm_mul_exp_arg_mul_I z]
    rw [← Complex.exp_mul_I, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have harg : y.arg = z.arg + α := by
    rw [hy']
    exact Complex.arg_mul_cos_add_sin_mul_I hzn
      ⟨by linarith [Real.pi_pos, hα, hlt], by linarith [hθ.2, hα]⟩
  exact ⟨by rw [harg]; linarith, by rw [harg]; linarith⟩

/-! ## The disk -/

lemma continuous_unwhiten (σ ρ : ℝ) : Continuous (MoT.Pf.S02_C0.unwhiten σ ρ) := by
  unfold MoT.Pf.S02_C0.unwhiten
  fun_prop

/-- A disk around a point of the bisector on which both coordinates of `A⁻¹` exceed `1`, and whose rotation is
inside the narrower sector. -/
lemma exists_disk {σ ρ θ' : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hθ' : θ' ∈ Ioo 0 π) :
    ∃ m r : ℝ, 0 < m ∧ 0 < r ∧ r ≤ m * (mid θ').im ∧
      ∀ y ∈ Metric.closedBall ((m : ℂ) * mid (angle ρ)) r,
        1 < (MoT.Pf.S02_C0.unwhiten σ ρ y).1 ∧ 1 < (MoT.Pf.S02_C0.unwhiten σ ρ y).2 := by
  have hθ := MoT.Pf.S02_C0.angle_mem hρ
  set w := mid (angle ρ) with hw
  have hwS : w ∈ sector (angle ρ) := by
    have := arg_mid hθ
    exact ⟨by rw [hw, this]; linarith [hθ.1], by rw [hw, this]; linarith [hθ.1]⟩
  rw [← MoT.Pf.S02_C0.whiten_image_quadrant hσ hρ] at hwS
  obtain ⟨q, hq, hqw⟩ := hwS
  have hun : MoT.Pf.S02_C0.unwhiten σ ρ w = q := by rw [← hqw, MoT.Pf.S02_C0.unwhiten_whiten hσ hρ]
  set m : ℝ := 2 / q.1 + 2 / q.2 with hm
  have hq1 : 0 < q.1 := hq.1
  have hq2 : 0 < q.2 := hq.2
  have hm0 : 0 < m := by positivity
  have hlin : MoT.Pf.S02_C0.unwhiten σ ρ ((m : ℂ) * w) = (m * q.1, m * q.2) := by
    rw [← hun]
    unfold MoT.Pf.S02_C0.unwhiten
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Prod.mk.injEq]
    constructor <;> ring
  have hbig : (m : ℂ) * w ∈ {y : ℂ | 1 < (MoT.Pf.S02_C0.unwhiten σ ρ y).1 ∧ 1 < (MoT.Pf.S02_C0.unwhiten σ ρ y).2} := by
    show 1 < (MoT.Pf.S02_C0.unwhiten σ ρ ((m : ℂ) * w)).1 ∧ 1 < (MoT.Pf.S02_C0.unwhiten σ ρ ((m : ℂ) * w)).2
    rw [hlin]
    have h1 : 2 ≤ m * q.1 := by
      have e : m * q.1 = 2 + 2 / q.2 * q.1 := by rw [hm, add_mul, div_mul_cancel₀ _ hq1.ne']
      have : 0 ≤ 2 / q.2 * q.1 := by positivity
      linarith
    have h2 : 2 ≤ m * q.2 := by
      have e : m * q.2 = 2 / q.1 * q.2 + 2 := by rw [hm, add_mul, div_mul_cancel₀ _ hq2.ne']
      have : 0 ≤ 2 / q.1 * q.2 := by positivity
      linarith
    exact ⟨by show 1 < m * q.1; linarith, by show 1 < m * q.2; linarith⟩
  have hopen : IsOpen {y : ℂ | 1 < (MoT.Pf.S02_C0.unwhiten σ ρ y).1 ∧ 1 < (MoT.Pf.S02_C0.unwhiten σ ρ y).2} :=
    (isOpen_lt continuous_const (continuous_unwhiten σ ρ).fst).inter
      (isOpen_lt continuous_const (continuous_unwhiten σ ρ).snd)
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hopen _ hbig
  have hmk : 0 < m * (mid θ').im := mul_pos hm0 (mid_im_pos hθ')
  refine ⟨m, min (r0 / 2) (m * (mid θ').im), hm0, lt_min (by linarith) hmk, min_le_right _ _, fun y hy => ?_⟩
  refine hball (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) ?_))
  exact (min_le_left _ _).trans_lt (by linarith)

/-! ## The two probability bounds -/

/-- Staying in the closed cone, shifted by `ε`. -/
lemma staying_le {θ θ' : ℝ} (hθ' : θ' ∈ Ioo 0 π) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian 𝓕 X P → (∀ ω, X 0 ω = 0) → ∀ ε : ℝ, 0 < ε → ∀ τ : ℝ≥0, 0 < τ →
        P {ω | ∀ u ≤ τ, X u ω + (ε : ℂ) * mid θ ∈ cone θ θ'}
          ≤ ENNReal.ofReal (K * ε ^ (π / θ') * (τ : ℝ) ^ (-(π / θ') / 2)) := by
  obtain ⟨c, C, hc, hC, h⟩ := survival_bisector.{u} hθ'
  have hp0 : 0 ≤ π / θ' := (div_pos Real.pi_pos hθ'.1).le
  refine ⟨C * (2 * Real.sqrt 2) ^ (π / θ'), by positivity, fun Ω mΩ P 𝓕 X hX h0 ε hε τ hτ => ?_⟩
  have := hX.isProbabilityMeasure
  set V : ℝ≥0 → Ω → ℂ := fun t ω => turn θ θ' * (((2 * ε : ℝ) : ℂ) * mid θ + X t ω) with hV
  have hVB : IsPlanarBrownian 𝓕 V P := isPlanarBrownian_move hX (norm_turn _ _) _
  have hV0 : ∀ ω, V 0 ω = ((2 * ε : ℝ) : ℂ) * Complex.exp (((θ' / 2 : ℝ) : ℂ) * Complex.I) := by
    intro ω
    simp only [hV, h0, add_zero]
    rw [mul_left_comm, turn_mul_mid, mid]
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hsub : {ω | ∀ u ≤ τ, X u ω + (ε : ℂ) * mid θ ∈ cone θ θ'}
      ⊆ {ω | ((τ / 2 : ℝ≥0) : ℝ≥0∞) < exitTime (sector θ') (V · ω)} := by
    intro ω hω
    have h1 : (τ : ℝ≥0∞) ≤ exitTime (sector θ') (V · ω) := by
      refine le_iInf₂ fun t ht => ?_
      by_contra hlt
      have htτ : t ≤ τ := by exact_mod_cast (not_le.1 hlt).le
      refine ht ?_
      have h2 := add_mem_open hθ' hε (hω t htτ)
      have e : X t ω + (ε : ℂ) * mid θ + (ε : ℂ) * mid θ = ((2 * ε : ℝ) : ℂ) * mid θ + X t ω := by
        push_cast
        ring
      rwa [e] at h2
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (NNReal.half_lt_self hτ.ne')) h1
  have h3 := (h Ω mΩ P 𝓕 V hVB (2 * ε) (by positivity) hV0 (τ / 2) (half_pos hτ)).2
  have e : (2 * ε / Real.sqrt ((τ / 2 : ℝ≥0) : ℝ)) ^ (π / θ')
      = (2 * Real.sqrt 2) ^ (π / θ') * ε ^ (π / θ') * (τ : ℝ) ^ (-(π / θ') / 2) := by
    have e1 : 2 * ε / Real.sqrt ((τ / 2 : ℝ≥0) : ℝ) = 2 * Real.sqrt 2 * ε * (Real.sqrt τ)⁻¹ := by
      rw [NNReal.coe_div, NNReal.coe_ofNat, Real.sqrt_div hτ'.le]
      have := (Real.sqrt_pos.2 hτ').ne'
      field_simp
    have e2 : (Real.sqrt τ)⁻¹ ^ (π / θ') = (τ : ℝ) ^ (-(π / θ') / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ'.le, ← Real.rpow_mul hτ'.le]
      congr 1
      ring
    rw [e1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hε.le, e2]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq ?_
  rw [e]
  ring

/-- Staying in the closed cone, shifted by `ε`, and ending in the disk. -/
lemma staying_ge {θ θ' m r : ℝ} (hθ' : θ' ∈ Ioo 0 π) (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m * (mid θ').im) :
    ∃ k ε₁ : ℝ, 0 < k ∧ 0 < ε₁ ∧
    ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian 𝓕 X P → (∀ ω, X 0 ω = 0) → ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ τ : ℝ≥0, 1 ≤ τ → τ ≤ 2 →
        ENNReal.ofReal (k * ε ^ (π / θ'))
          ≤ P {ω | (∀ u ≤ τ, X u ω + (ε : ℂ) * mid θ ∈ cone θ θ') ∧
              X τ ω ∈ Metric.closedBall ((m : ℂ) * mid θ) r} := by
  have hθ'0 := hθ'.1
  set p : ℝ := π / θ' with hp
  have hp0 : 0 < p := div_pos Real.pi_pos hθ'0
  set J : Set ℂ := Metric.closedBall ((m : ℂ) * mid θ') (r / 2) with hJ
  have hJS : J ⊆ sector θ' := by
    intro y hy
    rw [hJ, Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 : ∀ z : ℂ, ‖z - (m : ℂ) * mid θ'‖ ≤ r / 2 → 0 < z.im := by
      intro z hz
      have h2 := (Complex.abs_im_le_norm (z - (m : ℂ) * mid θ')).trans hz
      rw [Complex.sub_im, Complex.im_ofReal_mul, abs_le] at h2
      linarith [h2.1]
    rw [MoT.Pf.S02_C3.mem_sector_iff hθ']
    refine ⟨h1 y hy, h1 _ ?_⟩
    have e : MoT.Pf.S02_C3.refl θ' y - (m : ℂ) * mid θ'
        = MoT.Pf.S02_C3.refl θ' y - MoT.Pf.S02_C3.refl θ' ((m : ℂ) * mid θ') := by
      have := refl_add θ' m 0
      have h0 : MoT.Pf.S02_C3.refl θ' 0 = 0 := by simp [MoT.Pf.S02_C3.refl]
      rw [zero_add, h0, zero_add] at this
      rw [this]
    rw [e, ← dist_eq_norm, (isometry_refl θ').dist_eq, dist_eq_norm]
    exact hy
  have hJne : J.Nonempty := ⟨_, Metric.mem_closedBall_self (by linarith)⟩
  have hJc : IsCompact J := isCompact_closedBall _ _
  set R : ℝ := m + r with hR
  have hJR : ∀ y ∈ J, ‖y‖ ≤ R := by
    intro y hy
    rw [hJ, Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 : ‖(m : ℂ) * mid θ'‖ = m := by
      rw [norm_mul, norm_mid, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
    have := norm_le_norm_add_norm_sub' y ((m : ℂ) * mid θ')
    rw [h1] at this
    linarith
  have hharm : ContinuousOn (harm p) J := by
    intro y hy
    have hyS := hJS hy
    have hsl : y ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨(hyS.2.trans hθ'.2).ne, fun h => ?_⟩
      exact (norm_pos_of_mem hyS).ne' (by rw [h, norm_zero])
    have h1 : ContinuousAt (fun z : ℂ => z.arg) y := Complex.continuousAt_arg hsl
    have h2 : ContinuousAt (fun z : ℂ => ‖z‖ ^ p) y :=
      (Real.continuousAt_rpow_const _ _ (Or.inr hp0.le)).comp continuous_norm.continuousAt
    exact (h2.mul (Real.continuous_sin.continuousAt.comp (h1.const_mul p))).continuousWithinAt
  obtain ⟨y0, hy0, hmin⟩ := hJc.exists_isMinOn hJne hharm
  set h0 : ℝ := harm p y0 with hh0
  have hh0pos : 0 < h0 := harm_pos hθ' (hJS hy0)
  have hb : 0 < bConst p := by
    unfold bConst
    have := Real.Gamma_pos_of_pos (show 0 < p + 1 by linarith)
    have := Real.pi_pos
    positivity
  set e0 : ℝ := bConst p * 2 ^ (-p - 1) * h0 * Real.exp (-R ^ 2 / 2) with he0
  have he0pos : 0 < e0 := by positivity
  have hent : ∀ t ∈ Icc (1 : ℝ) 2, ∀ y ∈ J, e0 ≤ entrance p t y := by
    intro t ht y hy
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    have h1 : (2 : ℝ) ^ (-p - 1) ≤ t ^ (-p - 1) := Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
    have h2 : h0 ≤ harm p y := hmin hy
    have h3 : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-‖y‖ ^ 2 / (2 * t)) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hJR y hy) 2) two_pos (by linarith [ht.1])
    unfold entrance
    rw [he0]
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hb.le) h2 hh0pos.le ?_) h3 (Real.exp_pos _).le ?_
    · exact mul_nonneg hb.le (Real.rpow_nonneg ht0.le _)
    · exact mul_nonneg (mul_nonneg hb.le (Real.rpow_nonneg ht0.le _)) (hh0pos.le.trans h2)
  have huni := (Metric.tendstoUniformlyOn_iff.1
    (tendsto_coneKernel_div_harm (t₀ := 1) (t₁ := 2) (R := R) hθ' one_pos)) (e0 / 2) (by positivity)
  have htend : Tendsto (fun δ : ℝ => (δ : ℂ) * mid θ') (𝓝[>] 0) (𝓝[sector θ'] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun δ : ℝ => (δ : ℂ) * mid θ' := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have harg : ((δ : ℂ) * mid θ').arg = θ' / 2 := by rw [Complex.arg_real_mul _ hδ, arg_mid hθ']
      exact ⟨by rw [harg]; linarith, by rw [harg]; linarith⟩
  obtain ⟨u0, hu0, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (htend.eventually huni)
  have hvol : 0 < volume J := by
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume ((m : ℂ) * mid θ') (by linarith : 0 < r / 2))
      (measure_mono Metric.ball_subset_closedBall)
  have hvolt : volume J ≠ ⊤ := hJc.measure_lt_top.ne
  set V0 : ℝ := (volume J).toReal with hV0
  have hV0pos : 0 < V0 := ENNReal.toReal_pos hvol.ne' hvolt
  refine ⟨e0 / 2 * V0, min u0 (r / 2), by positivity, lt_min hu0 (by linarith),
    fun Ω mΩ P 𝓕 X hX h00 ε hε hle τ hτ1 hτ2 => ?_⟩
  have := hX.isProbabilityMeasure
  set x : ℂ := (ε : ℂ) * mid θ' with hx
  set V : ℝ≥0 → Ω → ℂ := fun t ω => turn θ θ' * ((ε : ℂ) * mid θ + X t ω) with hV
  have hVB : IsPlanarBrownian 𝓕 V P := isPlanarBrownian_move hX (norm_turn _ _) _
  have hVx : ∀ ω, V 0 ω = x := by
    intro ω
    simp only [hV, h00, add_zero]
    rw [mul_left_comm, turn_mul_mid]
  have hxS : x ∈ sector θ' := by
    have harg : x.arg = θ' / 2 := by rw [hx, Complex.arg_real_mul _ hε, arg_mid hθ']
    exact ⟨by rw [harg]; linarith, by rw [harg]; linarith⟩
  have hharmx : harm p x = ε ^ p := by
    have hs : p * (θ' / 2) = π / 2 := by rw [hp]; field_simp
    unfold harm
    rw [hx, norm_mul, norm_mid, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le, Complex.arg_real_mul _ hε,
      arg_mid hθ', hs, Real.sin_pi_div_two, mul_one]
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos hτ1
  have hτR : (τ : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨by exact_mod_cast hτ1, by exact_mod_cast hτ2⟩
  have hker : ∀ y ∈ J, ENNReal.ofReal (e0 / 2 * ε ^ p) ≤ ENNReal.ofReal (coneKernel θ' τ x y) := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hsub ⟨hε, hle.trans (min_le_left _ _)⟩ ((τ : ℝ), y) ⟨hτR, hJS hy, hJR y hy⟩
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := hent τ hτR y hy
    have h3 : e0 / 2 ≤ coneKernel θ' τ x y / harm p x := by
      have h4 := h1.2
      rw [← hp, ← hx] at h4
      linarith
    rw [hharmx] at h3
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hε _)).1 h3
  set A : Set Ω := {ω | (τ : ℝ≥0∞) < exitTime (sector θ') (V · ω)} ∩ V τ ⁻¹' J with hA
  have hAsub : A ⊆ {ω | (∀ u ≤ τ, X u ω + (ε : ℂ) * mid θ ∈ cone θ θ') ∧
      X τ ω ∈ Metric.closedBall ((m : ℂ) * mid θ) r} := by
    rintro ω ⟨h1, h2⟩
    constructor
    · intro u hu
      have h3 : V u ω ∈ sector θ' := mem_of_lt_exitTime (γ := fun t => V t ω)
        (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) h1)
      rw [add_comm]
      exact mem_cone_of_open hθ' h3
    · have h3 : ‖V τ ω - (m : ℂ) * mid θ'‖ ≤ r / 2 := by
        rw [← dist_eq_norm]
        exact h2
      have e : V τ ω - (m : ℂ) * mid θ'
          = turn θ θ' * ((X τ ω - (m : ℂ) * mid θ) + (ε : ℂ) * mid θ) := by
        rw [← turn_mul_mid θ θ']
        simp only [hV]
        ring
      rw [e, norm_mul, norm_turn, one_mul] at h3
      have h4 : ‖(ε : ℂ) * mid θ‖ = ε := by
        rw [norm_mul, norm_mid, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le]
      have h5 := norm_le_add_norm_add (X τ ω - (m : ℂ) * mid θ) ((ε : ℂ) * mid θ)
      rw [h4] at h5
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [hle.trans (min_le_right _ _)]
  have hPA : P A = ∫⁻ y in J, ENNReal.ofReal (coneKernel θ' τ x y) := by
    have hden := C2_killed_density hθ' hVB hVx hxS τ hτ0
    have h1 := DFunLike.congr_fun hden J
    have hJm : MeasurableSet J := measurableSet_closedBall
    rw [Measure.map_apply (hVB.measurable' τ) hJm, Measure.restrict_apply (hVB.measurable' τ hJm),
      withDensity_apply _ hJm, Measure.restrict_restrict hJm, inter_eq_left.2 hJS] at h1
    rw [hA, inter_comm]
    exact h1
  refine le_trans ?_ (measure_mono hAsub)
  rw [hPA]
  refine le_trans ?_ (setLIntegral_mono' measurableSet_closedBall hker)
  rw [setLIntegral_const]
  have e : volume J = ENNReal.ofReal V0 := (ENNReal.ofReal_toReal hvolt).symm
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-! ## Reversal -/

/-- The path of `B` run backwards from `τ` is a planar Brownian motion up to time `τ`. -/
lemma exists_reversed {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {σ ρ : ℝ} (hσ : 0 < σ)
    (hρ : -1 < ρ ∧ ρ < 1) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) {B : ℝ≥0 → Ω → ℂ}
    (hae : ∀ᵐ ω ∂P, ∀ t, B t ω = whiten σ ρ (Z t ω)) (τ : ℝ≥0) :
    ∃ (𝓗 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℂ), IsPlanarBrownian 𝓗 X P ∧ (∀ ω, X 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ u ≤ τ, X u ω = B (τ - u) ω - B τ ω := by
  have hU := MoT.Pf.S02_C0.isPlanarBM_neg (MoT.Pf.S02_C0.isPlanarBM_reverse hZ τ)
  obtain ⟨U', 𝓗, hU', hUf, haeU⟩ := MoT.Pf.S02_C0.exists_isIncrFilt hσ hρ hU
  obtain ⟨X, hX, hX0, haeX⟩ := MoT.Pf.S02_C0.isPlanarBrownian_whiten hσ hρ hU' hUf
  refine ⟨𝓗, X, hX, hX0, ?_⟩
  filter_upwards [hae, haeU, haeX] with ω h1 h2 h3 u hu
  rw [h3, h2, h1, h1, ← MoT.Pf.S02_C0.whiten_sub]
  congr 1
  rw [max_eq_right hu, min_eq_left hu, neg_sub]

/-! ## The second moment -/

/-- A condition of closed type which holds on a dense sequence holds everywhere. -/
lemma forall_of_dense {f : ℝ≥0 → ℂ} (hf : Continuous f) {C : Set ℂ} (hC : IsClosed C)
    (h : ∀ n, f (TopologicalSpace.denseSeq ℝ≥0 n) ∈ C) (v : ℝ≥0) : f v ∈ C := by
  have h1 : IsClosed (f ⁻¹' C) := hC.preimage hf
  have h2 : range (TopologicalSpace.denseSeq ℝ≥0) ⊆ f ⁻¹' C := by
    rintro _ ⟨n, rfl⟩
    exact h n
  exact h1.closure_subset_iff.2 h2 (TopologicalSpace.denseRange_denseSeq ℝ≥0 v)

lemma lintegral_rpow_sub_le (a : ℝ) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    ∫⁻ t in Icc (1 : ℝ) 2, ENNReal.ofReal (|t - s| ^ a) ≤ ∫⁻ u in Icc (-1 : ℝ) 1, ENNReal.ofReal (|u| ^ a) := by
  set f : ℝ → ℝ≥0∞ := (Icc (-1 : ℝ) 1).indicator fun u => ENNReal.ofReal (|u| ^ a) with hf
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc, ← hf,
    ← lintegral_sub_right_eq_self f s]
  refine lintegral_mono fun t => ?_
  by_cases ht : t ∈ Icc (1 : ℝ) 2
  · have h1 : t - s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    rw [indicator_of_mem ht, hf, indicator_of_mem h1]
  · rw [indicator_of_notMem ht]
    exact zero_le

lemma lintegral_abs_rpow_lt_top {a : ℝ} (ha : -1 < a) :
    ∫⁻ u in Icc (-1 : ℝ) 1, ENNReal.ofReal (|u| ^ a) < ⊤ := by
  have h1 : IntervalIntegrable (fun u : ℝ => |u| ^ a) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' ha).congr fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    show u ^ a = |u| ^ a
    rw [abs_of_pos hu.1]
  have h2 : IntervalIntegrable (fun u : ℝ => |u| ^ a) volume (-1) 0 := by
    have := (IntervalIntegrable.iff_comp_neg).1 h1
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  have h3 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1 (h2.trans h1)
  exact h3.setLIntegral_lt_top

/-- From `(E Y)² ≤ P(Y > 0) E Y²`. -/
lemma sq_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {Y : Ω → ℝ≥0∞} (hY : Measurable Y) :
    (∫⁻ ω, Y ω ∂P) ^ 2 ≤ P {ω | 0 < Y ω} * ∫⁻ ω, Y ω ^ 2 ∂P := by
  set A : Set Ω := {ω | 0 < Y ω} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hY
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 2) (q := 2) (f := A.indicator 1) (g := Y)
    Real.HolderConjugate.two_two ((measurable_const.indicator hAm).aemeasurable) hY.aemeasurable
  have e1 : ∫⁻ ω, (A.indicator (1 : Ω → ℝ≥0∞) * Y) ω ∂P = ∫⁻ ω, Y ω ∂P := by
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · simp [indicator_of_mem hω]
    · have : Y ω = 0 := le_zero_iff.1 (not_lt.1 hω)
      simp [this]
  have e2 : ∫⁻ ω, (A.indicator 1 ω : ℝ≥0∞) ^ (2 : ℝ) ∂P = P A := by
    rw [← lintegral_indicator_one hAm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [e1, e2] at h
  have h' := pow_le_pow_left₀ zero_le h 2
  have e3 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, e3, e3] at h'
  simpa only [ENNReal.rpow_two] using h'

/-- With positive probability there is `t ∈ [1,2]` at which `Z_s - Z_t` is zero or in the open quadrant for all
`s ≤ t`, and both coordinates of `Z_t` are below `-1`. -/
lemma exists_cone_record {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) :
    0 < P {ω | ∃ t ∈ Icc (1 : ℝ≥0) 2, (∀ s ≤ t, Z s ω - Z t ω = 0 ∨ Z s ω - Z t ω ∈ quadrant) ∧
      (Z t ω).1 < -1 ∧ (Z t ω).2 < -1} := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hθ := MoT.Pf.S02_C0.angle_mem hρ'
  set θ : ℝ := angle ρ with hθdef
  have hθ2 : π / 2 < θ := by
    have h1 : θ = π - Real.arccos ρ := by rw [hθdef, angle, Real.arccos_neg]
    have h2 := Real.arccos_lt_pi_div_two.2 hρ.1
    linarith
  set θ' : ℝ := (π / 2 + θ) / 2 with hθ'def
  have hθ'θ : θ' < θ := by rw [hθ'def]; linarith
  have hθ'2 : π / 2 < θ' := by rw [hθ'def]; linarith
  have hθ' : θ' ∈ Ioo 0 π := ⟨by linarith [Real.pi_pos], hθ'θ.trans hθ.2⟩
  set p : ℝ := π / θ' with hp
  have hp0 : 0 < p := div_pos Real.pi_pos hθ'.1
  have hp2 : p < 2 := by
    rw [hp, div_lt_iff₀ hθ'.1]
    linarith
  obtain ⟨m, r, hm, hr, hrm, hdisk⟩ := exists_disk hσ hρ' hθ'
  rw [← hθdef] at hdisk
  set w : ℂ := mid θ with hw
  set J : Set ℂ := Metric.closedBall ((m : ℂ) * w) r with hJ
  obtain ⟨K, hK0, hup⟩ := staying_le.{u} (θ := θ) hθ'
  obtain ⟨k, ε₁, hk, hε₁, hlow⟩ := staying_ge.{u} (θ := θ) hθ' hm hr hrm
  obtain ⟨Z', 𝓖, hZ', hZf, haeZ⟩ := MoT.Pf.S02_C0.exists_isIncrFilt hσ hρ' hZ
  obtain ⟨B, hB, hB0, haeB'⟩ := MoT.Pf.S02_C0.isPlanarBrownian_whiten hσ hρ' hZ' hZf
  have haeB : ∀ᵐ ω ∂P, ∀ t, B t ω = whiten σ ρ (Z t ω) := by
    filter_upwards [haeB', haeZ] with ω h1 h2 t
    rw [h1, h2]
  have hinc := MoT.Pf.S02_C0.incProc_planar hB
  -- the good events
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  set G : ℝ → ℝ → Set Ω := fun ε t =>
    {ω | (∀ n, B (min (d n) t.toNNReal) ω - B t.toNNReal ω + (ε : ℂ) * w ∈ cone θ θ') ∧
      -B t.toNNReal ω ∈ J} with hG
  have hGall : ∀ ε t ω, ω ∈ G ε t → ∀ u ≤ t.toNNReal, B u ω - B t.toNNReal ω + (ε : ℂ) * w ∈ cone θ θ' := by
    intro ε t ω h u hu
    have hf : Continuous fun v => B (min v t.toNNReal) ω - B t.toNNReal ω + (ε : ℂ) * w :=
      (((hB.continuous ω).comp (continuous_id.min continuous_const)).sub continuous_const).add continuous_const
    have := forall_of_dense hf (isClosed_cone θ θ') h.1 u
    simpa only [min_eq_left hu] using this
  have hBm : Measurable fun q : ℝ≥0 × Ω => B q.1 q.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := B) (fun ω => hB.continuous ω)
      (fun t => hB.measurable' t)
  have hGm : ∀ ε, MeasurableSet {q : ℝ × Ω | q.2 ∈ G ε q.1} := by
    intro ε
    have h1 : Measurable fun q : ℝ × Ω => B q.1.toNNReal q.2 :=
      hBm.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
    have h2 : ∀ n, Measurable fun q : ℝ × Ω => B (min (d n) q.1.toNNReal) q.2 := fun n =>
      hBm.comp ((measurable_const.min measurable_fst.real_toNNReal).prodMk measurable_snd)
    have e : {q : ℝ × Ω | q.2 ∈ G ε q.1}
        = (⋂ n, (fun q : ℝ × Ω => B (min (d n) q.1.toNNReal) q.2 - B q.1.toNNReal q.2 + (ε : ℂ) * w) ⁻¹'
            cone θ θ') ∩ (fun q : ℝ × Ω => -B q.1.toNNReal q.2) ⁻¹' J := by
      ext q
      simp only [hG, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    rw [e]
    exact (MeasurableSet.iInter fun n => (((h2 n).sub h1).add_const _) (isClosed_cone θ θ').measurableSet).inter
      (h1.neg measurableSet_closedBall)
  have hGm' : ∀ ε t, MeasurableSet (G ε t) := fun ε t => measurable_prodMk_left (x := t) (hGm ε)
  have hGmono : ∀ ε ε' t, ε ≤ ε' → G ε t ⊆ G ε' t := by
    intro ε ε' t h ω hω
    refine ⟨fun n => ?_, hω.2⟩
    have := add_mem_cone (θ := θ) hθ' (sub_nonneg.2 h) (hω.1 n)
    have e : B (min (d n) t.toNNReal) ω - B t.toNNReal ω + (ε : ℂ) * w + ((ε' - ε : ℝ) : ℂ) * mid θ
        = B (min (d n) t.toNNReal) ω - B t.toNNReal ω + (ε' : ℂ) * w := by
      rw [← hw]
      push_cast
      ring
    rwa [e] at this
  have htn : ∀ t ∈ Icc (1 : ℝ) 2, (1 : ℝ≥0) ≤ t.toNNReal ∧ t.toNNReal ≤ 2 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have := Real.toNNReal_le_toNNReal ht.1
      rwa [Real.toNNReal_one] at this
    · have := Real.toNNReal_le_toNNReal ht.2
      rwa [Real.toNNReal_ofNat] at this
  -- the first moment
  have h1low : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc (1 : ℝ) 2, ENNReal.ofReal (k * ε ^ p) ≤ P (G ε t) := by
    intro ε hε hle t ht
    obtain ⟨ht1, ht2⟩ := htn t ht
    obtain ⟨𝓗, X, hX, hX0, haeX⟩ := exists_reversed hσ hρ' hZ haeB t.toNNReal
    refine (hlow Ω mΩ P 𝓗 X hX hX0 ε hε hle t.toNNReal ht1 ht2).trans (measure_mono_ae ?_)
    filter_upwards [haeX] with ω hω h
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun n => ?_, ?_⟩
    · have h3 := h1 (t.toNNReal - min (d n) t.toNNReal) tsub_le_self
      rwa [hω _ tsub_le_self, tsub_tsub_cancel_of_le (min_le_right _ _)] at h3
    · rwa [hω _ le_rfl, tsub_self, hB0, zero_sub] at h2
  -- staying bounds for `B` reversed at `t`, down to the time `s`
  have hrev : ∀ ε : ℝ, 0 < ε → ∀ s t : ℝ≥0, s < t →
      P {ω | ∀ n, B (max (t - d n) s) ω - B t ω + (ε : ℂ) * w ∈ cone θ θ'}
        ≤ ENNReal.ofReal (K * ε ^ p * ((t - s : ℝ≥0) : ℝ) ^ (-p / 2)) := by
    intro ε hε s t hst
    obtain ⟨𝓗, X, hX, hX0, haeX⟩ := exists_reversed hσ hρ' hZ haeB t
    refine le_trans (measure_mono_ae ?_) (hup Ω mΩ P 𝓗 X hX hX0 ε hε (t - s) (tsub_pos_of_lt hst))
    filter_upwards [haeX] with ω hω h u hu
    have hf : Continuous fun v => B (max (t - v) s) ω - B t ω + (ε : ℂ) * w :=
      (((hB.continuous ω).comp ((continuous_const.sub continuous_id).max continuous_const)).sub
        continuous_const).add continuous_const
    have h2 := forall_of_dense hf (isClosed_cone θ θ') h u
    have hut : u ≤ t := hu.trans tsub_le_self
    have h3 : s ≤ t - u := by
      have := tsub_le_tsub_left hu t
      rwa [tsub_tsub_cancel_of_le hst.le] at this
    rw [max_eq_left h3] at h2
    rwa [hω u hut]
  -- the second moment
  have hpair : ∀ ε : ℝ, 0 < ε → ∀ s ∈ Icc (1 : ℝ) 2, ∀ t ∈ Icc (1 : ℝ) 2, s < t →
      P (G ε s ∩ G ε t) ≤ ENNReal.ofReal (K ^ 2 * (ε ^ p) ^ 2) * ENNReal.ofReal (|t - s| ^ (-p / 2)) := by
    intro ε hε s hs t ht hst
    obtain ⟨hs1, -⟩ := htn s hs
    set a := s.toNNReal with ha
    set b := t.toNNReal with hb
    have has : (a : ℝ) = s := Real.coe_toNNReal s (by linarith [hs.1])
    have hbt : (b : ℝ) = t := Real.coe_toNNReal t (by linarith [ht.1])
    have hab : a < b := by
      rw [← NNReal.coe_lt_coe, has, hbt]
      exact hst
    set H : Set Ω := {ω | ∀ n, B (max (b - d n) a) ω - B b ω + (ε : ℂ) * w ∈ cone θ θ'} with hH
    have hsub : G ε s ∩ G ε t ⊆ G ε s ∩ H := by
      rintro ω ⟨h1, h2⟩
      refine ⟨h1, fun n => ?_⟩
      exact hGall ε t ω h2 _ (max_le tsub_le_self hab.le)
    have hGa : MeasurableSet[𝓖 a] (G ε s) := by
      have hBa : ∀ v ≤ a, Measurable[𝓖 a] (B v) := fun v hv => (hB.measurable v).mono (𝓖.mono hv) le_rfl
      have e : G ε s = (⋂ n, (fun ω => B (min (d n) a) ω - B a ω + (ε : ℂ) * w) ⁻¹' cone θ θ') ∩
          (fun ω => -B a ω) ⁻¹' J := by
        ext ω
        simp only [hG, ← ha, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
      rw [e]
      exact (MeasurableSet.iInter fun n => (((hBa _ (min_le_right _ _)).sub (hBa a le_rfl)).add_const _)
        (isClosed_cone θ θ').measurableSet).inter ((hBa a le_rfl).neg measurableSet_closedBall)
    have hHf : MeasurableSet[MeasurableSpace.comap (MoT.Pf.S02_C0.incPath B a) MeasurableSpace.pi] H := by
      refine ⟨{f : ℝ≥0 → ℂ | ∀ n, f (max (b - d n) a - a) - f (b - a) + (ε : ℂ) * w ∈ cone θ θ'}, ?_, ?_⟩
      · have e : {f : ℝ≥0 → ℂ | ∀ n, f (max (b - d n) a - a) - f (b - a) + (ε : ℂ) * w ∈ cone θ θ'}
            = ⋂ n, (fun f : ℝ≥0 → ℂ => f (max (b - d n) a - a) - f (b - a) + (ε : ℂ) * w) ⁻¹' cone θ θ' := by
          ext f
          simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
        rw [e]
        have hm : ∀ n, Measurable fun f : ℝ≥0 → ℂ => f (max (b - d n) a - a) - f (b - a) + (ε : ℂ) * w :=
          fun n => ((measurable_pi_apply (max (b - d n) a - a)).sub (measurable_pi_apply (b - a))).add_const _
        exact MeasurableSet.iInter fun n => hm n (isClosed_cone θ θ').measurableSet
      · ext ω
        have e : ∀ n, MoT.Pf.S02_C0.incPath B a ω (max (b - d n) a - a) - MoT.Pf.S02_C0.incPath B a ω (b - a)
            = B (max (b - d n) a) ω - B b ω := by
          intro n
          unfold MoT.Pf.S02_C0.incPath
          rw [add_tsub_cancel_of_le (le_max_right _ _), add_tsub_cancel_of_le hab.le, sub_sub_sub_cancel_right]
        simp only [hH, mem_preimage, mem_ofPred_eq, e]
    have hindep : P (G ε s ∩ H) = P (G ε s) * P H :=
      Indep_iff _ _ _ |>.1 (hinc.fut a) _ _ hGa hHf
    have hPs : P (G ε s) ≤ ENNReal.ofReal (K * ε ^ p) := by
      obtain ⟨𝓗, X, hX, hX0, haeX⟩ := exists_reversed hσ hρ' hZ haeB a
      have ha0 : 0 < a := lt_of_lt_of_le one_pos hs1
      refine le_trans (measure_mono_ae ?_) ((hup Ω mΩ P 𝓗 X hX hX0 ε hε a ha0).trans
        (ENNReal.ofReal_le_ofReal ?_))
      · filter_upwards [haeX] with ω hω h u hu
        rw [hω u hu]
        exact hGall ε s ω h _ tsub_le_self
      · refine mul_le_of_le_one_right (mul_nonneg hK0 (Real.rpow_nonneg hε.le _)) ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos (by rw [has]; exact hs.1) (by linarith)
    have hPH := hrev ε hε a b hab
    have hsubr : ((b - a : ℝ≥0) : ℝ) = |t - s| := by
      rw [NNReal.coe_sub hab.le, has, hbt, abs_of_pos (sub_pos.2 hst)]
    rw [hsubr] at hPH
    refine (measure_mono hsub).trans (hindep.le.trans ((mul_le_mul' hPs hPH).trans_eq ?_))
    have h0 : 0 ≤ K * ε ^ p := mul_nonneg hK0 (Real.rpow_nonneg hε.le _)
    rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  -- the occupation time of the good set
  set Y : ℝ → Ω → ℝ≥0∞ := fun ε ω => ∫⁻ t in Icc (1 : ℝ) 2, (G ε t).indicator 1 ω with hY
  have hind : ∀ ε, Measurable fun q : ℝ × Ω => (G ε q.1).indicator (1 : Ω → ℝ≥0∞) q.2 := by
    intro ε
    have e : (fun q : ℝ × Ω => (G ε q.1).indicator (1 : Ω → ℝ≥0∞) q.2)
        = {q : ℝ × Ω | q.2 ∈ G ε q.1}.indicator 1 := by
      funext q
      by_cases h : q.2 ∈ G ε q.1
      · rw [indicator_of_mem h, indicator_of_mem (show q ∈ {q : ℝ × Ω | q.2 ∈ G ε q.1} from h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (show q ∉ {q : ℝ × Ω | q.2 ∈ G ε q.1} from h)]
    rw [e]
    exact measurable_const.indicator (hGm ε)
  have hYm : ∀ ε, Measurable (Y ε) := fun ε => (hind ε).lintegral_prod_left'
  have hswap : ∀ ε (g : Ω → ℝ≥0∞), Measurable g →
      ∫⁻ ω, g ω * Y ε ω ∂P = ∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ ω, g ω * (G ε t).indicator 1 ω ∂P := by
    intro ε g hg
    have h1 : ∀ ω, g ω * Y ε ω = ∫⁻ t in Icc (1 : ℝ) 2, g ω * (G ε t).indicator 1 ω := fun ω =>
      (lintegral_const_mul (g ω) ((hind ε).comp measurable_prodMk_right)).symm
    simp only [h1]
    exact lintegral_lintegral_swap ((hg.comp measurable_fst).mul ((hind ε).comp measurable_swap)).aemeasurable
  have hEY : ∀ ε, ∫⁻ ω, Y ε ω ∂P = ∫⁻ t in Icc (1 : ℝ) 2, P (G ε t) := by
    intro ε
    have h := hswap ε (fun _ => 1) measurable_const
    simp only [one_mul] at h
    rw [h]
    exact lintegral_congr fun t => lintegral_indicator_one (hGm' ε t)
  have hEY2 : ∀ ε, ∫⁻ ω, Y ε ω ^ 2 ∂P
      = ∫⁻ s in Icc (1 : ℝ) 2, ∫⁻ t in Icc (1 : ℝ) 2, P (G ε s ∩ G ε t) := by
    intro ε
    have h1 : ∫⁻ ω, Y ε ω ^ 2 ∂P = ∫⁻ s in Icc (1 : ℝ) 2, ∫⁻ ω, Y ε ω * (G ε s).indicator 1 ω ∂P := by
      simp only [pow_two]
      exact hswap ε (Y ε) (hYm ε)
    rw [h1]
    refine lintegral_congr fun s => ?_
    have h2 := hswap ε ((G ε s).indicator 1) (measurable_const.indicator (hGm' ε s))
    simp only [mul_comm (Y ε _)]
    rw [h2]
    refine lintegral_congr fun t => ?_
    rw [← lintegral_indicator_one ((hGm' ε s).inter (hGm' ε t))]
    refine lintegral_congr fun ω => ?_
    by_cases h1 : ω ∈ G ε s <;> by_cases h2 : ω ∈ G ε t <;> simp [h1, h2]
  set I : ℝ≥0∞ := ∫⁻ u in Icc (-1 : ℝ) 1, ENNReal.ofReal (|u| ^ (-p / 2)) with hI
  have hIt : I ≠ ⊤ := (lintegral_abs_rpow_lt_top (by linarith)).ne
  set c : ℝ≥0∞ := ENNReal.ofReal (k ^ 2) / (ENNReal.ofReal (K ^ 2) * I) with hc
  have hc0 : 0 < c :=
    ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIt)
  have hmain : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → c ≤ P {ω | 0 < Y ε ω} := by
    intro ε hε hle
    have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε _
    have hfirst : ENNReal.ofReal (k * ε ^ p) ≤ ∫⁻ ω, Y ε ω ∂P := by
      rw [hEY]
      refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc (h1low ε hε hle))
      rw [setLIntegral_const, Real.volume_Icc]
      norm_num
    have hsecond : ∫⁻ ω, Y ε ω ^ 2 ∂P ≤ ENNReal.ofReal (K ^ 2 * (ε ^ p) ^ 2) * I := by
      rw [hEY2]
      have h1 : ∀ s ∈ Icc (1 : ℝ) 2, ∫⁻ t in Icc (1 : ℝ) 2, P (G ε s ∩ G ε t)
          ≤ ENNReal.ofReal (K ^ 2 * (ε ^ p) ^ 2) * I := by
        intro s hs
        have h2 : ∀ᵐ t : ℝ, t ∈ Icc (1 : ℝ) 2 → P (G ε s ∩ G ε t)
            ≤ ENNReal.ofReal (K ^ 2 * (ε ^ p) ^ 2) * ENNReal.ofReal (|t - s| ^ (-p / 2)) := by
          filter_upwards [Measure.ae_ne volume s] with t hts ht
          rcases lt_or_gt_of_ne hts with h | h
          · rw [inter_comm, abs_sub_comm]
            exact hpair ε hε t ht s hs h
          · exact hpair ε hε s hs t ht h
        refine (setLIntegral_mono_ae' measurableSet_Icc h2).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (lintegral_rpow_sub_le _ hs)
      refine (setLIntegral_mono' measurableSet_Icc h1).trans ?_
      rw [setLIntegral_const, Real.volume_Icc]
      norm_num
    have h := (pow_le_pow_left₀ zero_le hfirst 2).trans ((sq_lintegral_le P (hYm ε)).trans
      (mul_le_mul' le_rfl hsecond))
    have e1 : ENNReal.ofReal (k * ε ^ p) ^ 2 = ENNReal.ofReal (k ^ 2) * ENNReal.ofReal ((ε ^ p) ^ 2) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow]
    have e2 : P {ω | 0 < Y ε ω} * (ENNReal.ofReal (K ^ 2 * (ε ^ p) ^ 2) * I)
        = (P {ω | 0 < Y ε ω} * (ENNReal.ofReal (K ^ 2) * I)) * ENNReal.ofReal ((ε ^ p) ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      ring
    rw [e1, e2] at h
    have h' := (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 (by positivity : 0 < (ε ^ p) ^ 2)).ne'
      ENNReal.ofReal_ne_top).1 h
    rw [hc]
    exact ENNReal.div_le_of_le_mul h'
  -- the limit `ε → 0`
  set εs : ℕ → ℝ := fun n => ε₁ / (n + 1) with hεs
  have hεpos : ∀ n, 0 < εs n := fun n => by positivity
  have hεle : ∀ n, εs n ≤ ε₁ := fun n =>
    div_le_self hε₁.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hεanti : Antitone εs := fun a b h =>
    div_le_div_of_nonneg_left hε₁.le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  set A : ℕ → Set Ω := fun n => {ω | 0 < Y (εs n) ω} with hA
  have hAanti : Antitone A := by
    intro a b h ω hω
    refine lt_of_lt_of_le hω (lintegral_mono fun t => ?_)
    exact indicator_le_indicator_of_subset (hGmono _ _ t (hεanti h)) (fun _ => zero_le) ω
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_lt measurable_const (hYm _)
  have hPA : c ≤ P (⋂ n, A n) := by
    rw [hAanti.measure_iInter (fun n => (hAm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun n => hmain _ (hεpos n) (hεle n)
  refine lt_of_lt_of_le hc0 (hPA.trans (measure_mono_ae ?_))
  filter_upwards [haeB] with ω hω hmem
  set Γ : ℕ → Set ℝ := fun n => {t | t ∈ Icc (1 : ℝ) 2 ∧ ω ∈ G (εs n) t} with hΓ
  have hΓne : ∀ n, (Γ n).Nonempty := by
    intro n
    have h1 : 0 < Y (εs n) ω := mem_iInter.1 hmem n
    by_contra h
    refine h1.ne' (setLIntegral_eq_zero measurableSet_Icc fun t ht => ?_)
    exact indicator_of_notMem (fun hω' => h ⟨t, ht, hω'⟩) _
  have hΓcl : ∀ n, IsClosed (Γ n) := by
    intro n
    have hBt : Continuous fun t : ℝ => B t.toNNReal ω := (hB.continuous ω).comp continuous_real_toNNReal
    have e : Γ n = Icc (1 : ℝ) 2 ∩ ((⋂ i, (fun t : ℝ => B (min (d i) t.toNNReal) ω - B t.toNNReal ω +
        (εs n : ℂ) * w) ⁻¹' cone θ θ') ∩ (fun t : ℝ => -B t.toNNReal ω) ⁻¹' J) := by
      ext t
      simp only [hΓ, hG, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    rw [e]
    refine isClosed_Icc.inter ((isClosed_iInter fun i => (isClosed_cone θ θ').preimage ?_).inter
      (Metric.isClosed_closedBall.preimage hBt.neg))
    exact (((hB.continuous ω).comp (continuous_const.min continuous_real_toNNReal)).sub hBt).add continuous_const
  have hne : (⋂ n, Γ n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Γ (fun n t ht => ?_) hΓne
      (isCompact_Icc.of_isClosed_subset (hΓcl 0) fun t ht => ht.1) hΓcl
    exact ⟨ht.1, hGmono _ _ t (hεanti n.le_succ) ht.2⟩
  obtain ⟨t, ht⟩ := hne
  have htI : t ∈ Icc (1 : ℝ) 2 := (mem_iInter.1 ht 0).1
  have htG : ∀ n, ω ∈ G (εs n) t := fun n => (mem_iInter.1 ht n).2
  refine ⟨t.toNNReal, htn t htI, fun s hs => ?_, ?_⟩
  · have hcone : B s ω - B t.toNNReal ω ∈ cone θ θ' := by
      have hlim : Tendsto (fun n => B s ω - B t.toNNReal ω + (εs n : ℂ) * w) atTop
          (𝓝 (B s ω - B t.toNNReal ω)) := by
        have h1 : Tendsto εs atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε₁
          simpa only [mul_one_div, mul_zero] using this
        have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const w
        have h3 := h2.const_add (B s ω - B t.toNNReal ω)
        simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero] using h3
      exact (isClosed_cone θ θ').mem_of_tendsto hlim (Eventually.of_forall fun n => hGall _ t ω (htG n) s hs)
    rw [hω, hω, ← MoT.Pf.S02_C0.whiten_sub] at hcone
    rcases eq_zero_or_mem_sector hθ hθ' hθ'θ hcone with h | h
    · left
      have := congrArg (MoT.Pf.S02_C0.unwhiten σ ρ) h
      rw [MoT.Pf.S02_C0.unwhiten_whiten hσ hρ', ← MoT.Pf.S02_C0.whiten_zero σ ρ,
        MoT.Pf.S02_C0.unwhiten_whiten hσ hρ'] at this
      exact this
    · right
      rw [hθdef, ← MoT.Pf.S02_C0.whiten_image_quadrant hσ hρ'] at h
      obtain ⟨q, hq, hqe⟩ := h
      have := congrArg (MoT.Pf.S02_C0.unwhiten σ ρ) hqe
      rw [MoT.Pf.S02_C0.unwhiten_whiten hσ hρ', MoT.Pf.S02_C0.unwhiten_whiten hσ hρ'] at this
      rwa [this] at hq
  · have h1 := hdisk _ (htG 0).2
    have e : -B t.toNNReal ω = whiten σ ρ (-(Z t.toNNReal ω)) := by
      rw [hω, ← zero_sub, ← zero_sub (Z _ ω), MoT.Pf.S02_C0.whiten_sub, MoT.Pf.S02_C0.whiten_zero]
    rw [e, MoT.Pf.S02_C0.unwhiten_whiten hσ hρ'] at h1
    simp only [Prod.fst_neg, Prod.snd_neg] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-! ## Lemma 2.3, second part -/

/-- **Lemma 2.3**, second part: for `θ > π/2`, that is `ρ > 0`, with positive probability there is a gap, and with
positive probability there is `t ∈ [1,2]` at which both coordinates are running minima below `-1`. -/
theorem lemma_2_3_gap {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    0 < P {ω | ∃ a b, IsGap (ancFree (path Z ω)) a b} ∧
      0 < P {ω | ∃ t ∈ Icc (1 : ℝ≥0) 2, t ∈ simMin (path Z ω) ∧ (Z t ω).1 < -1 ∧ (Z t ω).2 < -1} := by
  constructor
  swap
  · refine lt_of_lt_of_le (exists_cone_record hσ hρ hZ) (measure_mono ?_)
    rintro ω ⟨t, ht, h, h1, h2⟩
    refine ⟨t, ht, fun s hs => ?_, h1, h2⟩
    rcases h s hs with h0 | h0
    · rw [sub_eq_zero] at h0
      exact ⟨le_of_eq (congrArg Prod.fst h0).symm, le_of_eq (congrArg Prod.snd h0).symm⟩
    · have ha : 0 < (Z s ω).1 - (Z t ω).1 := h0.1
      have hb : 0 < (Z s ω).2 - (Z t ω).2 := h0.2
      exact ⟨(sub_pos.1 ha).le, (sub_pos.1 hb).le⟩
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hU := MoT.Pf.S02_C0.isPlanarBM_neg (MoT.Pf.S02_C0.isPlanarBM_reverse hZ 2)
  refine lt_of_lt_of_le (exists_cone_record hσ hρ hU) (measure_mono_ae ?_)
  filter_upwards [hZ.cont, MoT.Pf.S02_C0.ae_eval_zero hZ, MoT.Pf.S02_C0.ae_oscillates hσ hZ,
    MoT.Pf.S02_C4.ae_unbounded_ancFree hσ hZ] with ω hc h0 hosc hunb h
  obtain ⟨t, ht, hrec, hneg, -⟩ := h
  have ht2 : t ≤ 2 := ht.2
  set z : ℝ≥0 → ℝ × ℝ := path Z ω with hz
  have hzc : Continuous z := hc
  have hz0 : z 0 = 0 := h0
  set v₁ : ℝ≥0 := 2 - t with hv₁
  have hUv : ∀ v ≤ (2 : ℝ≥0), -(Z (max (2 - v) 2) ω - Z (2 - min (2 - v) 2) ω) = z v - z 2 := by
    intro v hv
    rw [max_eq_right tsub_le_self, min_eq_left tsub_le_self, tsub_tsub_cancel_of_le hv, neg_sub]
    rfl
  have hUt : -(Z (max t 2) ω - Z (2 - min t 2) ω) = z v₁ - z 2 := by
    rw [max_eq_right ht2, min_eq_left ht2, neg_sub]
    rfl
  have hv₁2 : v₁ ≤ 2 := tsub_le_self
  have hstep : ∀ v ∈ Icc v₁ 2, z v - z v₁ = 0 ∨ z v - z v₁ ∈ quadrant := by
    intro v hv
    have hsv : 2 - v ≤ t := by
      have := tsub_le_tsub_left hv.1 2
      rwa [hv₁, tsub_tsub_cancel_of_le ht2] at this
    have h1 := hrec (2 - v) hsv
    simp only [hUv v hv.2, hUt, sub_sub_sub_cancel_right] at h1
    exact h1
  have hend : z 2 ≠ z v₁ := by
    intro h
    rw [hUt, h, sub_self] at hneg
    norm_num at hneg
  set S : Set ℝ≥0 := {v | v ∈ Icc v₁ 2 ∧ z v = z v₁} with hS
  have hScl : IsClosed S := isClosed_Icc.inter (isClosed_eq hzc continuous_const)
  have hSne : S.Nonempty := ⟨v₁, ⟨le_rfl, hv₁2⟩, rfl⟩
  have hSbd : BddAbove S := ⟨2, fun v hv => hv.1.2⟩
  set v₀ := sSup S with hv₀
  have hv₀S : v₀ ∈ S := hScl.csSup_mem hSne hSbd
  have hv₀2 : v₀ < 2 := by
    refine lt_of_le_of_ne hv₀S.1.2 fun h => ?_
    exact hend (h ▸ hv₀S.2)
  have hpos : ∀ v ∈ Ioc v₀ 2, (z v₀).1 < (z v).1 ∧ (z v₀).2 < (z v).2 := by
    intro v hv
    have hvI : v ∈ Icc v₁ 2 := ⟨hv₀S.1.1.trans hv.1.le, hv.2⟩
    rcases hstep v hvI with h | h
    · rw [sub_eq_zero] at h
      exact absurd (le_csSup hSbd (show v ∈ S from ⟨hvI, h⟩)) (not_le.2 hv.1)
    · rw [hv₀S.2]
      exact ⟨sub_pos.1 h.1, sub_pos.1 h.2⟩
  have hv₀0 : 0 < v₀ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    obtain ⟨u, hu, hu0⟩ := (hosc 2 two_pos).2.1
    have h1 := (hpos u (h ▸ ⟨hu.1, hu.2.le⟩)).1
    rw [h, hz0] at h1
    exact lt_asymm h1 hu0
  have h2F : (2 : ℝ≥0) ∉ ancFree z := fun h => h v₀ hv₀0 ⟨hv₀2, hpos⟩
  have hFc : IsClosed (ancFree z) := MoT.Pf.S02_C4.isClosed_ancFree hzc
  have hL : (ancFree z ∩ Iic 2).Nonempty := ⟨0, MoT.Pf.S02_C4.zero_mem_ancFree, (show (0 : ℝ≥0) ≤ 2 from zero_le)⟩
  have hLbd : BddAbove (ancFree z ∩ Iic 2) := ⟨2, fun v hv => hv.2⟩
  have ha := (hFc.inter isClosed_Iic).csSup_mem hL hLbd
  have hR : (ancFree z ∩ Ici 2).Nonempty := by
    obtain ⟨u, hu, h2u⟩ := not_bddAbove_iff.1 hunb 2
    exact ⟨u, hu, h2u.le⟩
  have hRbd : BddBelow (ancFree z ∩ Ici 2) := ⟨2, fun v hv => hv.2⟩
  have hb := (hFc.inter isClosed_Ici).csInf_mem hR hRbd
  set a := sSup (ancFree z ∩ Iic 2) with hadef
  set b := sInf (ancFree z ∩ Ici 2) with hbdef
  have ha2 : a < 2 := lt_of_le_of_ne ha.2 fun h => h2F (h ▸ ha.1)
  have hb2 : 2 < b := lt_of_le_of_ne hb.2 fun h => h2F (h.symm ▸ hb.1)
  refine ⟨a, b, ha2.trans hb2, ha.1, hb.1, fun u hu huF => ?_⟩
  rcases le_total u 2 with h | h
  · exact not_le.2 hu.1 (le_csSup hLbd ⟨huF, h⟩)
  · exact not_le.2 hu.2 (csInf_le hRbd ⟨huF, h⟩)

end MoT.Pf.S02_C6
