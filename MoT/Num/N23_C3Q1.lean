import MoT.Num.N23_C3Def
import QuantumZipper.Proofs.RS.OnePointWeighted
import QuantumZipper.Proofs.RS.TransienceCanon
import IGBlueprint.Lib.GapPath
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! # The tilt identity for the angle seen from a point -/

set_option autoImplicit false
noncomputable section

/-! ## Polynomials in the cosine of the tilted angle

The generator `(1/2) ∂² + a cot ∂` maps `p (cos θ)` to `(gop a p) (cos θ)`, where `gop a` keeps the degree of the polynomial `p`
and has the distinct eigenvalues `-n (n + 2 a) / 2`. Two finite measures on `(0,π)` with the same integrals of the
eigenpolynomials agree. -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Polynomial
open scoped NNReal ENNReal Real

namespace MoT.N23.TiltId

/-- The generator `(1/2) ∂² + a cot ∂` in the variable `cos θ`. -/
def gop (a : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C (1 / 2) * (1 - X ^ 2) * derivative (derivative p) - C (1 / 2 + a) * X * derivative p

/-- The eigenvalues, up to the sign. -/
def gev (a : ℝ) (n : ℕ) : ℝ := n * (n + 2 * a) / 2

theorem coeff_gop (a : ℝ) (p : ℝ[X]) (k : ℕ) :
    (gop a p).coeff k = -gev a k * p.coeff k + (k + 2) * (k + 1) / 2 * p.coeff (k + 2) := by
  have e : gop a p = C (1 / 2) * derivative (derivative p) - C (1 / 2) * (derivative (derivative p) * X ^ 2)
      - C (1 / 2 + a) * (derivative p * X) := by unfold gop; ring
  rw [e, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
  rcases k with _ | _ | k
  · rw [if_neg (by omega), coeff_mul_X_zero, coeff_derivative, coeff_derivative]
    simp only [gev]
    push_cast
    ring
  · rw [if_neg (by omega), coeff_mul_X, coeff_derivative, coeff_derivative, coeff_derivative]
    simp only [gev]
    push_cast
    ring
  · rw [if_pos (by omega), coeff_mul_X, show k + 1 + 1 - 2 = k by omega, coeff_derivative, coeff_derivative,
      coeff_derivative, coeff_derivative]
    simp only [gev]
    push_cast
    ring

theorem gop_add (a : ℝ) (p q : ℝ[X]) : gop a (p + q) = gop a p + gop a q := by
  simp only [gop, derivative_add]; ring

/-- Away from the eigenvalues of lower degree, `gop a + m` can be inverted in lower degree. -/
theorem gop_solve (a : ℝ) (n : ℕ) : ∀ m : ℝ, (∀ k < n, m ≠ gev a k) → ∀ q : ℝ[X],
    (∀ k, n ≤ k → q.coeff k = 0) → ∃ p : ℝ[X], (∀ k, n ≤ k → p.coeff k = 0) ∧ gop a p + C m * p = q := by
  induction n with
  | zero =>
    intro m _ q hq
    refine ⟨0, fun k _ => coeff_zero k, ?_⟩
    have : q = 0 := Polynomial.ext fun k => by rw [hq k (Nat.zero_le k), coeff_zero]
    rw [this]
    simp [gop]
  | succ n ih =>
    intro m hm q hq
    have h1 : m - gev a n ≠ 0 := sub_ne_zero.2 (hm n n.lt_succ_self)
    set b := q.coeff n / (m - gev a n) with hb
    have hb1 : b * (m - gev a n) = q.coeff n := div_mul_cancel₀ _ h1
    obtain ⟨p, hp, hpe⟩ := ih m (fun k hk => hm k (hk.trans n.lt_succ_self))
      (q - (gop a (C b * X ^ n) + C m * (C b * X ^ n))) (by
        intro k hk
        simp only [coeff_sub, coeff_add, coeff_gop, coeff_C_mul, coeff_X_pow]
        rw [if_neg (show k + 2 ≠ n by omega)]
        rcases eq_or_lt_of_le hk with h | h
        · subst h
          rw [if_pos rfl]
          linear_combination -hb1
        · rw [if_neg (show k ≠ n by omega), hq k h]
          ring)
    refine ⟨C b * X ^ n + p, fun k hk => ?_, ?_⟩
    · rw [coeff_add, coeff_C_mul, coeff_X_pow, if_neg (show k ≠ n by omega), hp k (by omega)]
      ring
    · rw [gop_add]
      linear_combination hpe

/-- In every degree there is a monic eigenpolynomial. -/
theorem exists_eigen {a : ℝ} (ha : 0 < a) (n : ℕ) : ∃ p : ℝ[X], p.coeff n = 1 ∧ (∀ k, n < k → p.coeff k = 0) ∧
    gop a p = -C (gev a n) * p := by
  have hne : ∀ k < n, gev a n ≠ gev a k := by
    intro k hk
    have h1 : (k : ℝ) < n := by exact_mod_cast hk
    have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
    refine ne_of_gt ?_
    unfold gev
    nlinarith
  obtain ⟨p, hp, hpe⟩ := gop_solve a n (gev a n) hne (-(gop a (X ^ n) + C (gev a n) * X ^ n)) (by
    intro k hk
    simp only [coeff_neg, coeff_add, coeff_gop, coeff_C_mul, coeff_X_pow]
    rw [if_neg (show k + 2 ≠ n by omega)]
    rcases eq_or_lt_of_le hk with h | h
    · subst h
      rw [if_pos rfl]; ring
    · rw [if_neg (show k ≠ n by omega)]; ring)
  refine ⟨X ^ n + p, ?_, fun k hk => ?_, ?_⟩
  · rw [coeff_add, coeff_X_pow, if_pos rfl, hp n le_rfl, add_zero]
  · rw [coeff_add, coeff_X_pow, if_neg (show k ≠ n by omega), hp k hk.le, add_zero]
  · rw [gop_add]
    linear_combination hpe

theorem integrable_poly {m : Measure ℝ} [IsFiniteMeasure m] (hm : ∀ᵐ x ∂m, x ∈ Icc (-1 : ℝ) 1) (p : ℝ[X]) :
    Integrable (fun x => p.eval x) m := by
  have h : IntegrableOn (fun x => p.eval x) (Icc (-1 : ℝ) 1) m :=
    p.continuous.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at h

/-- The eigenpolynomials fix all polynomial moments. -/
theorem integral_poly_eq {a : ℝ} (ha : 0 < a) {m n : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hm : ∀ᵐ x ∂m, x ∈ Icc (-1 : ℝ) 1) (hn : ∀ᵐ x ∂n, x ∈ Icc (-1 : ℝ) 1)
    (h : ∀ (p : ℝ[X]) (l : ℝ), gop a p = -C l * p → ∫ x, p.eval x ∂m = ∫ x, p.eval x ∂n) (q : ℝ[X]) :
    ∫ x, q.eval x ∂m = ∫ x, q.eval x ∂n := by
  have key : ∀ (N : ℕ) (q : ℝ[X]), (∀ k, N ≤ k → q.coeff k = 0) → ∫ x, q.eval x ∂m = ∫ x, q.eval x ∂n := by
    intro N
    induction N with
    | zero =>
      intro q hq
      have : q = 0 := Polynomial.ext fun k => by rw [hq k (Nat.zero_le k), coeff_zero]
      simp [this]
    | succ N ih =>
      intro q hq
      obtain ⟨p, hp1, hp2, hp3⟩ := exists_eigen ha N
      have hr := ih (q - C (q.coeff N) * p) (by
        intro k hk
        rw [coeff_sub, coeff_C_mul]
        rcases eq_or_lt_of_le hk with h | h
        · subst h; rw [hp1]; ring
        · rw [hp2 k h, hq k h]; ring)
      have hs := h p _ hp3
      have e : ∀ m' : Measure ℝ, IsFiniteMeasure m' → (∀ᵐ x ∂m', x ∈ Icc (-1 : ℝ) 1) →
          ∫ x, q.eval x ∂m' = ∫ x, (q - C (q.coeff N) * p).eval x ∂m' + q.coeff N * ∫ x, p.eval x ∂m' := by
        intro m' _ hm'
        rw [← integral_const_mul, ← integral_add (integrable_poly hm' _) ((integrable_poly hm' _).const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [eval_sub, eval_mul, eval_C]
        ring
      rw [e m inferInstance hm, e n inferInstance hn, hr, hs]
  refine key (q.natDegree + 1) q fun k hk => coeff_eq_zero_of_natDegree_lt (by omega)

/-- Finite measures on `[-1,1]` with the same integrals of the eigenpolynomials agree. -/
theorem eq_of_eigen {a : ℝ} (ha : 0 < a) {m n : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hm : ∀ᵐ x ∂m, x ∈ Icc (-1 : ℝ) 1) (hn : ∀ᵐ x ∂n, x ∈ Icc (-1 : ℝ) 1)
    (h : ∀ (p : ℝ[X]) (l : ℝ), gop a p = -C l * p → ∫ x, p.eval x ∂m = ∫ x, p.eval x ∂n) : m = n := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hb : ∀ ε : ℝ, 0 < ε → |∫ x, f x ∂m - ∫ x, f x ∂n| ≤ ε * (m.real univ + n.real univ) := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f f.continuous.continuousOn ε hε
    have hd : ∀ m' : Measure ℝ, IsFiniteMeasure m' → (∀ᵐ x ∂m', x ∈ Icc (-1 : ℝ) 1) →
        |∫ x, f x ∂m' - ∫ x, p.eval x ∂m'| ≤ ε * m'.real univ := by
      intro m' _ hm'
      rw [← integral_sub (f.integrable m') (integrable_poly hm' p), ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le_const (hm'.mono fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hp x hx).le
    have h1 := hd m inferInstance hm
    have h2 := hd n inferInstance hn
    rw [integral_poly_eq ha hm hn h p] at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  by_contra hne
  have hd : 0 < |∫ x, f x ∂m - ∫ x, f x ∂n| := abs_pos.2 (sub_ne_zero.2 hne)
  set d := |∫ x, f x ∂m - ∫ x, f x ∂n|
  set M := m.real univ + n.real univ with hM
  have hM0 : 0 ≤ M := add_nonneg measureReal_nonneg measureReal_nonneg
  have h1 := hb (d / (2 * (M + 1))) (by positivity)
  have h2 : d / (2 * (M + 1)) * M ≤ d / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- Finite measures on `(0,π)` with the same integrals of the eigenpolynomials of the cosine agree. -/
theorem angle_ext {a : ℝ} (ha : 0 < a) {m n : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hm : ∀ᵐ x ∂m, x ∈ Ioo 0 π) (hn : ∀ᵐ x ∂n, x ∈ Ioo 0 π)
    (h : ∀ (p : ℝ[X]) (l : ℝ), gop a p = -C l * p →
      ∫ x, p.eval (Real.cos x) ∂m = ∫ x, p.eval (Real.cos x) ∂n) : m = n := by
  have hc := Real.measurable_cos
  have hmap : m.map Real.cos = n.map Real.cos := by
    haveI := Measure.isFiniteMeasure_map m Real.cos
    haveI := Measure.isFiniteMeasure_map n Real.cos
    refine eq_of_eigen ha ?_ ?_ fun p l hp => ?_
    · exact (ae_map_iff hc.aemeasurable measurableSet_Icc).2
        (ae_of_all _ fun x => ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩)
    · exact (ae_map_iff hc.aemeasurable measurableSet_Icc).2
        (ae_of_all _ fun x => ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩)
    · rw [integral_map hc.aemeasurable p.continuous.aestronglyMeasurable,
        integral_map hc.aemeasurable p.continuous.aestronglyMeasurable]
      exact h p l hp
  have hback : ∀ m' : Measure ℝ, (∀ᵐ x ∂m', x ∈ Ioo 0 π) → (m'.map Real.cos).map Real.arccos = m' := by
    intro m' hm'
    rw [Measure.map_map Real.measurable_arccos hc]
    conv_rhs => rw [← Measure.map_id (μ := m')]
    exact Measure.map_congr (hm'.mono fun x hx => Real.arccos_cos hx.1.le hx.2.le)
  rw [← hback m hm, hmap, hback n hn]

end MoT.N23.TiltId

end

/-! ## The polynomial moments of the tilted angle

For an eigenpolynomial `p` of `gop a` with eigenvalue `-l`, the integral of `p (cos θ_s)` is `exp (-l s) p (cos x)`. -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Polynomial QuantumZipper
open scoped NNReal ENNReal Real

namespace MoT.N23.TiltId

theorem stay {E : Type*} [TopologicalSpace E] {f : ℝ≥0 → E} (hf : Continuous f) {K : Set E} (hK : IsClosed K)
    (h0 : f 0 ∈ K) {t : ℝ≥0} (h : ∀ s < t, f s ∈ K) : f t ∈ K := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h1 | hpos
  · rwa [← h1]
  · have := (hK.preimage hf).closure_subset_iff.2 (fun s (hs : s ∈ Iio t) => h s hs)
    rw [closure_Iio' (a := t) ⟨0, hpos⟩] at this
    exact this (le_refl t)

/-- The local Dynkin formula up to the hitting time of a closed set, from a deterministic start. -/
theorem stopped_const {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : E → E} {Lb : ℝ≥0} {Mb : ℝ} (hb : LipschitzWith Lb b) (hbM : ∀ x, ‖b x‖ ≤ Mb)
    {u e : E} {U : ℝ≥0 → Ω → E}
    (hU : ∀ ω (t : ℝ≥0), U t ω = u + (∫ r in (0 : ℝ)..t, b (U r.toNNReal ω)) + B t ω • e)
    {O Cl K : Set E} (hO : IsOpen O) (hCl : IsClosed Cl) (hK : IsClosed K) (hKO : K ⊆ O)
    {F : E → ℝ} (hF : ContDiffOn ℝ 3 F O) (hLF : ∀ x ∈ K, x ∉ Cl → dynkinGen b e F x = 0)
    (T : ℝ≥0) (hUK : ∀ ω (t : ℝ≥0), t ≤ T → (∀ s < t, U s ω ∉ Cl) → U t ω ∈ K)
    {M : ℝ} (hFM : ∀ x ∈ K, |F x| ≤ M) :
    Measurable (fun ω => U (hittingBtwn U Cl 0 T ω) ω) ∧ (∀ ω, U (hittingBtwn U Cl 0 T ω) ω ∈ K) ∧
      ∫ ω, F (U (hittingBtwn U Cl 0 T ω) ω) ∂P = F u := by
  have hPm : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hUc : ∀ ω, Continuous (U · ω) := Dynkin.continuous_of_integralEq hBc hb.continuous hbM hU
  have hU0 : ∀ ω, U 0 ω = u := fun ω => by rw [hU ω 0, hB0 ω]; simp
  set 𝓕 := NonSwallow.bmFilt hBm with h𝓕
  have hUm : ∀ t, Measurable[𝓕 t] (U t) :=
    Dynkin.measurable_of_integralEq 𝓕 (NonSwallow.bmFilt_adapted hBm) hBc hb hbM hU hUc
  have hprog : IsStronglyProgressive 𝓕 U :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hUm t).stronglyMeasurable) hUc
  have hst : IsStoppingTime 𝓕 (fun ω => ((hittingBtwn U Cl 0 T ω : ℝ≥0) : WithTop ℝ≥0)) :=
    ItoLite.isStoppingTime_hittingBtwn_of_isClosed hUm hUc hCl T
  have hm' : Measurable[hst.measurableSpace] fun ω => U (hittingBtwn U Cl 0 T ω) ω :=
    measurable_stoppedValue hprog hst
  refine ⟨hm'.mono hst.measurableSpace_le le_rfl, fun ω =>
    hUK ω _ (hittingBtwn_le ω) (fun s hs => notMem_of_lt_hittingBtwn hs zero_le), ?_⟩
  have h := Girsanov.integral_mul_localDynkin_stopped_eq hB hBc 𝓕 (NonSwallow.bmFilt_adapted hBm)
    (NonSwallow.bmFilt_le_past hBm) hb hbM hU hO hCl hK hKO hF hLF T hUK hFM
    (isStoppingTime_const 𝓕 (0 : ℝ≥0)) hst (fun ω => WithTop.coe_le_coe.2 zero_le)
    (fun ω => le_rfl) (Y := fun _ => 1) measurable_const (fun _ => zero_le_one) (CY := 1) (fun _ => le_rfl)
  have e : ∀ ω, (1 : ℝ) * F (stoppedValue U (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) ω) = F u := fun ω => by
    show 1 * F (U 0 ω) = _
    rw [one_mul, hU0 ω]
  calc ∫ ω, F (U (hittingBtwn U Cl 0 T ω) ω) ∂P
      = ∫ ω, (1 : ℝ) * F (stoppedValue U (fun ω => ((hittingBtwn U Cl 0 T ω : ℝ≥0) : WithTop ℝ≥0)) ω) ∂P := by
        simp only [one_mul]; rfl
    _ = _ := h
    _ = ∫ _, F u ∂P := integral_congr_ae (ae_of_all _ e)
    _ = F u := by simp

theorem contDiff_poly (p : ℝ[X]) (n : WithTop ℕ∞) : ContDiff ℝ n (fun x : ℝ => p.eval x) := by
  simpa using p.contDiff_aeval (𝕜 := ℝ) n

theorem hasDerivAt_poly_cos (p : ℝ[X]) (y : ℝ) :
    HasDerivAt (fun y => p.eval (Real.cos y)) (-(Real.sin y) * (derivative p).eval (Real.cos y)) y := by
  have := (p.hasDerivAt (Real.cos y)).comp y (Real.hasDerivAt_cos y)
  rwa [mul_comm] at this

theorem hasDerivAt_poly_cos' (p : ℝ[X]) (y : ℝ) :
    HasDerivAt (fun y => -(Real.sin y) * (derivative p).eval (Real.cos y))
      (Real.sin y ^ 2 * (derivative (derivative p)).eval (Real.cos y)
        - Real.cos y * (derivative p).eval (Real.cos y)) y := by
  have := (Real.hasDerivAt_sin y).neg.mul (hasDerivAt_poly_cos (derivative p) y)
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- The generator identity for the angle. -/
theorem gop_angle {a l y : ℝ} {p : ℝ[X]} (hp : gop a p = -C l * p) (hy : Real.sin y ≠ 0) :
    a * Real.cot y * (-(Real.sin y) * (derivative p).eval (Real.cos y))
      + 1 / 2 * (Real.sin y ^ 2 * (derivative (derivative p)).eval (Real.cos y)
        - Real.cos y * (derivative p).eval (Real.cos y)) = -l * p.eval (Real.cos y) := by
  have h := congrArg (fun q : ℝ[X] => q.eval (Real.cos y)) hp
  simp only [gop, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_neg] at h
  rw [← h, Real.cot_eq_cos_div_sin, Real.sin_sq]
  field_simp
  ring

/-- The test function on time and angle. -/
def tF (l : ℝ) (p : ℝ[X]) (x : ℝ × ℝ) : ℝ := Real.exp (l * x.1) * p.eval (Real.cos x.2)

theorem contDiff_tF (l : ℝ) (p : ℝ[X]) (n : WithTop ℕ∞) : ContDiff ℝ n (tF l p) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
    ((contDiff_poly p n).comp (Real.contDiff_cos.comp contDiff_snd))

theorem dynkinGen_tF {a l : ℝ} {p : ℝ[X]} (hp : gop a p = -C l * p) {b : ℝ → ℝ} {t y : ℝ} (hy : Real.sin y ≠ 0)
    (hb : b y = a * Real.cot y) :
    dynkinGen (fun x : ℝ × ℝ => ((1 : ℝ), b x.2)) ((0 : ℝ), (1 : ℝ)) (tF l p) (t, y) = 0 := by
  have h1 : fderiv ℝ (tF l p) (t, y) ((1 : ℝ), b y)
      = l * Real.exp (l * t) * p.eval (Real.cos y)
        + Real.exp (l * t) * (b y * (-(Real.sin y) * (derivative p).eval (Real.cos y))) := by
    rw [FrozenMart.fderiv_apply_eq_deriv_line ((contDiff_tF l p 1).contDiffAt.differentiableAt (by norm_num))]
    have e1 : HasDerivAt (fun s : ℝ => Real.exp (l * (t + s * 1))) (l * Real.exp (l * t)) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const 1).const_add t).const_mul l).exp
      refine this.congr_deriv ?_
      simp [mul_comm]
    have e2 : HasDerivAt (fun s : ℝ => p.eval (Real.cos (y + s * b y)))
        (b y * (-(Real.sin y) * (derivative p).eval (Real.cos y))) 0 := by
      have h0 : HasDerivAt (fun s : ℝ => y + s * b y) (b y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b y)).const_add y
      have := (hasDerivAt_poly_cos p y).comp_of_eq (0 : ℝ) h0 (by simp)
      refine this.congr_deriv ?_
      ring
    have := (e1.mul e2).deriv
    simp only [zero_mul, add_zero] at this
    exact this
  have h2 : iteratedFDeriv ℝ 2 (tF l p) (t, y) ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))]
      = Real.exp (l * t) * (Real.sin y ^ 2 * (derivative (derivative p)).eval (Real.cos y)
        - Real.cos y * (derivative p).eval (Real.cos y)) := by
    rw [FrozenMart.iteratedFDeriv_two_eq_deriv_deriv_line (contDiff_tF l p 2).contDiffAt]
    have hs : ∀ r : ℝ, HasDerivAt (fun r : ℝ => y + r) 1 r := fun r => by
      simpa using (hasDerivAt_id r).const_add y
    have e0 : (fun r : ℝ => tF l p ((t, y) + r • ((0 : ℝ), (1 : ℝ))))
        = fun r : ℝ => Real.exp (l * t) * p.eval (Real.cos (y + r)) := by
      funext r; simp [tF]
    have e1 : deriv (fun r : ℝ => Real.exp (l * t) * p.eval (Real.cos (y + r)))
        = fun r : ℝ => Real.exp (l * t) * (-(Real.sin (y + r)) * (derivative p).eval (Real.cos (y + r))) := by
      funext r
      have := ((hasDerivAt_poly_cos p (y + r)).comp r (hs r)).const_mul (Real.exp (l * t))
      rw [mul_one] at this
      exact this.deriv
    rw [e0, e1]
    have := ((hasDerivAt_poly_cos' p y).comp_of_eq (0 : ℝ) (hs 0) (by simp)).const_mul (Real.exp (l * t))
    rw [mul_one] at this
    exact this.deriv
  show fderiv ℝ (tF l p) (t, y) ((1 : ℝ), b y) + 1 / 2 * _ = 0
  rw [h1, h2, hb]
  linear_combination Real.exp (l * t) * gop_angle hp hy

section Tilt

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem integral_time_pair {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 t)) :
    ∫ r in (0 : ℝ)..t, ((1 : ℝ), g r) = (t, ∫ r in (0 : ℝ)..t, g r) := by
  have hi : IntegrableOn g (Ioc 0 t) := (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_pair (integrable_const _) hi]
  simp [ht]

/-- The tamed problem: the drift is frozen at distance `d` from the ends. -/
theorem tilt_tamed (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    (hB0 : ∀ ω, B 0 ω = 0) {a l : ℝ} (ha : 0 < a) {p : ℝ[X]} (hp : gop a p = -C l * p) {x d : ℝ} (hd : 0 < d)
    (hdx : d < x) (hxd : x < π - d) (T : ℝ≥0) {M : ℝ}
    (hM : ∀ y ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) π, |tF l p y| ≤ M) :
    ∃ G : Ω → ℝ, Measurable G ∧ (∀ ω, |G ω| ≤ M) ∧ ∫ ω, G ω ∂P = p.eval (Real.cos x) ∧
      ∀ (ω : Ω) (f : ℝ → ℝ), Continuous f → (∀ t ∈ Icc (0 : ℝ) T, d < f t ∧ f t < π - d) →
        (∀ t ∈ Icc (0 : ℝ) T, f t = x + B t.toNNReal ω + a * ∫ u in (0 : ℝ)..t, Real.cot (f u)) →
        G ω = Real.exp (l * T) * p.eval (Real.cos (f T)) := by
  have hdπ : 2 * d < π := by linarith
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  set b : ℝ → ℝ := fun y => IGBlueprint.Lib.GapPath.gDrift a 0 (2 * d) (2 * y) with hbdef
  have hbL : LipschitzWith _ b :=
    (IGBlueprint.Lib.GapPath.lipschitzWith_gDrift (m := 0) ha.le (by linarith) hdπ).comp
      (show LipschitzWith ‖(2 : ℝ)‖₊ (fun y : ℝ => 2 * y) from lipschitzWith_smul (2 : ℝ))
  obtain ⟨Mb, hMb⟩ := (IGBlueprint.Lib.GapPath.admissible_gDrift (m := 0) ha.le (by linarith : 0 < 2 * d) hdπ).2
  have hbA : IGBlueprint.Lib.GapPath.Admissible b := ⟨⟨_, hbL⟩, Mb, fun y => hMb _⟩
  have hbe : ∀ y ∈ Icc d (π - d), b y = a * Real.cot y := by
    intro y hy
    simp only [hbdef]
    rw [IGBlueprint.Lib.GapPath.gDrift_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩, sub_zero,
      mul_div_cancel_left₀ y (two_ne_zero)]
  have hMb0 : 0 ≤ Mb := (abs_nonneg _).trans (hMb 0)
  set w : Ω → ℝ → ℝ := fun ω r => B r.toNNReal ω with hw
  have hwc : ∀ ω, Continuous (w ω) := fun ω => (hBc ω).comp continuous_real_toNNReal
  set U : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => ((t : ℝ), IGBlueprint.Lib.GapPath.pathSol b x (w ω) t) with hUdef
  have hU : ∀ ω (t : ℝ≥0), U t ω = ((0 : ℝ), x)
      + (∫ r in (0 : ℝ)..t, (fun x : ℝ × ℝ => ((1 : ℝ), b x.2)) (U r.toNNReal ω)) + B t ω • ((0 : ℝ), (1 : ℝ)) := by
    intro ω t
    have e : ∫ r in (0 : ℝ)..t, (fun x : ℝ × ℝ => ((1 : ℝ), b x.2)) (U r.toNNReal ω)
        = ∫ r in (0 : ℝ)..t, ((1 : ℝ), b (IGBlueprint.Lib.GapPath.pathSol b x (w ω) r)) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le t.coe_nonneg] at hr
      simp only [hUdef, Real.coe_toNNReal r hr.1]
    rw [e, integral_time_pair (g := fun r => b (IGBlueprint.Lib.GapPath.pathSol b x (w ω) r)) t.coe_nonneg
      (hbL.continuous.comp_continuousOn (IGBlueprint.Lib.GapPath.continuousOn_pathSol hbA (hwc ω) t.coe_nonneg))]
    refine Prod.ext ?_ ?_
    · simp [hUdef]
    · have := IGBlueprint.Lib.GapPath.pathSol_eq (x := x) hbA (hwc ω) t.coe_nonneg
      simp only [hUdef, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [this]
      simp only [hw, Real.toNNReal_coe]
      ring
  have hcL : LipschitzWith _ (fun x : ℝ × ℝ => ((1 : ℝ), b x.2)) :=
    (LipschitzWith.const (1 : ℝ)).prodMk (hbL.comp LipschitzWith.prod_snd)
  have hcM : ∀ x : ℝ × ℝ, ‖((1 : ℝ), b x.2)‖ ≤ 1 + Mb := fun x => by
    rw [Prod.norm_mk]
    refine max_le (by simpa using hMb0) ?_
    rw [Real.norm_eq_abs]
    exact (hMb _).trans (by linarith)
  have hUc : ∀ ω, Continuous (U · ω) := Dynkin.continuous_of_integralEq hBc hcL.continuous hcM hU
  have hU0 : ∀ ω, U 0 ω = ((0 : ℝ), x) := fun ω => by rw [hU ω 0, hB0 ω]; simp
  set Cl : Set (ℝ × ℝ) := {y | y.2 ≤ d} ∪ {y | π - d ≤ y.2} with hCl
  have hClc : IsClosed Cl := (isClosed_le continuous_snd continuous_const).union
    (isClosed_le continuous_const continuous_snd)
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) T ×ˢ Icc d (π - d) with hK
  have hKc : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have hKs : K ⊆ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) π :=
    prod_mono le_rfl (Icc_subset_Icc hd.le (by linarith))
  have hUK : ∀ ω (t : ℝ≥0), t ≤ T → (∀ s < t, U s ω ∉ Cl) → U t ω ∈ K := by
    intro ω t ht hs
    refine stay (hUc ω) hKc ?_ fun s hst => ?_
    · rw [hU0 ω]; exact ⟨⟨le_rfl, hT0⟩, ⟨hdx.le, hxd.le⟩⟩
    · have h := hs s hst
      simp only [hCl, mem_union, mem_setOf_eq, not_or, not_le] at h
      exact ⟨⟨s.coe_nonneg, by exact_mod_cast hst.le.trans ht⟩, ⟨h.1.le, h.2.le⟩⟩
  obtain ⟨h1, h2, h3⟩ := stopped_const hB hBc hBm hB0 hcL hcM hU isOpen_univ hClc hKc (subset_univ _)
    (contDiff_tF l p 3).contDiffOn (fun y hy _ => by
      obtain ⟨y1, y2⟩ := y
      have hy2 : y2 ∈ Icc d (π - d) := hy.2
      exact dynkinGen_tF hp (Real.sin_pos_of_pos_of_lt_pi (hd.trans_le hy2.1) (by linarith [hy2.2])).ne' (hbe y2 hy2))
    T hUK (fun y hy => hM y (hKs hy))
  refine ⟨fun ω => tF l p (U (hittingBtwn U Cl 0 T ω) ω), (contDiff_tF l p 0).continuous.measurable.comp h1,
    fun ω => hM _ (hKs (h2 ω)), ?_, fun ω f hf hfm hfe => ?_⟩
  · rw [h3]; simp [tF]
  · have hfU : ∀ t ∈ Icc (0 : ℝ) T, f t = IGBlueprint.Lib.GapPath.pathSol b x (w ω) t := by
      refine IGBlueprint.Lib.GapPath.eq_pathSol hbA (hwc ω) hT0 hf.continuousOn fun t ht => ?_
      rw [hfe t ht, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht.1] at hr
      have := hfm r ⟨hr.1, hr.2.trans ht.2⟩
      exact (hbe (f r) ⟨this.1.le, this.2.le⟩).symm
    have hno : ¬ ∃ j ∈ Icc 0 T, U j ω ∈ Cl := by
      rintro ⟨j, hj, hjC⟩
      have hj' : (j : ℝ) ∈ Icc (0 : ℝ) T := ⟨j.coe_nonneg, by exact_mod_cast hj.2⟩
      have h := hfm j hj'
      rw [hfU j hj'] at h
      rcases hjC with h' | h'
      · exact absurd h.1 (not_lt.2 h')
      · exact absurd h.2 (not_lt.2 h')
    have hT : hittingBtwn U Cl 0 T ω = T := by simp only [hittingBtwn, if_neg hno]
    show tF l p (U (hittingBtwn U Cl 0 T ω) ω) = _
    rw [hT, hfU T ⟨hT0, le_rfl⟩]
    simp [tF, hUdef]

/-- The integral of an eigenpolynomial along the tilted angle. -/
theorem tilt_moment (hB : IsBrownianReal B P) {θ : ℝ≥0 → Ω → ℝ} (hθm : ∀ s, Measurable (θ s)) {a l x : ℝ} (ha : 0 < a)
    (hx : x ∈ Ioo 0 π) (h0 : ∀ᵐ ω ∂P, θ 0 ω = x)
    (hθ : ∀ᵐ ω ∂P, Continuous (fun s => θ s ω) ∧ (∀ s, θ s ω ∈ Ioo 0 π) ∧
      ∀ s : ℝ≥0, θ s ω = θ 0 ω + B s ω + a * ∫ u in (0 : ℝ)..s, Real.cot (θ u.toNNReal ω))
    {p : ℝ[X]} (hp : gop a p = -C l * p) (T : ℝ≥0) :
    Real.exp (l * T) * ∫ ω, p.eval (Real.cos (θ T ω)) ∂P = p.eval (Real.cos x) := by
  obtain ⟨B', hm, hc, hz, hB', hae⟩ := RS.exists_good_version0 hB
  have hPm : IsProbabilityMeasure P := hB'.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) π)).exists_bound_of_continuousOn
    (contDiff_tF l p 0).continuous.continuousOn
  set d0 : ℝ := min x (π - x) / 2 with hd0
  have hmin : 0 < min x (π - x) := lt_min hx.1 (by linarith [hx.2])
  have hd0p : 0 < d0 := by positivity
  have hd1 : d0 < x := by linarith [min_le_left x (π - x)]
  have hd2 : x < π - d0 := by linarith [min_le_right x (π - x)]
  set d : ℕ → ℝ := fun n => d0 * (1 / ((n : ℝ) + 1)) with hd
  have hdp : ∀ n, 0 < d n := fun n => by positivity
  have hdle : ∀ n, d n ≤ d0 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h := mul_le_mul_of_nonneg_left this hd0p.le
    rw [mul_one] at h
    exact h
  have hdlim : Tendsto d atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul d0
    rw [mul_zero] at h
    exact h
  have hG := fun n => tilt_tamed hB'.toIsPreBrownianReal hc hm hz ha hp (hdp n) ((hdle n).trans_lt hd1)
    (hd2.trans_le (by linarith [hdle n])) T hM
  choose G hG1 hG2 hG3 hG4 using hG
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (Real.exp (l * T) * p.eval (Real.cos (θ T ω)))) := by
    filter_upwards [h0, hθ, hae] with ω h0 hθ hae
    obtain ⟨hθc, hθm, hθe⟩ := hθ
    set f : ℝ → ℝ := fun t => θ t.toNNReal ω with hf
    have hfc : Continuous f := hθc.comp continuous_real_toNNReal
    obtain ⟨t0, _, ht0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 T.coe_nonneg)
      (f := fun t => min (f t) (π - f t)) (hfc.min (continuous_const.sub hfc)).continuousOn
    have hpos : 0 < min (f t0) (π - f t0) := lt_min (hθm _).1 (by linarith [(hθm t0.toNNReal).2])
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdlim.eventually (gt_mem_nhds hpos)] with n hn
    have := hG4 n ω f hfc (fun t ht => by
        have h := hn.trans_le (ht0 ht)
        exact ⟨h.trans_le (min_le_left _ _), by linarith [h.trans_le (min_le_right (f t) (π - f t))]⟩)
      (fun t ht => by
        have h := hθe t.toNNReal
        rw [Real.coe_toNNReal t ht.1, h0, ← hae] at h
        exact h)
    rw [this]
    simp [hf]
  have hint := tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => (hG1 n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hG2 n ω) hlim
  simp only [hG3] at hint
  rw [← integral_const_mul]
  exact (tendsto_nhds_unique hint tendsto_const_nhds)

end Tilt

end MoT.N23.TiltId

end

/-! ## The polynomial moments of the angle of the flow at a level of the conformal radius

The one-point state is stopped when the sine of the angle is at most `d` or the logarithm of the conformal radius has
reached the level `ℓ`. Both the height `c` of the taming and the time horizon `T` are explicit in `d`, `ℓ` and `z`. -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Polynomial QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo
  QuantumZipper.FwdClock
open scoped NNReal ENNReal Real

namespace MoT.N23.TiltId

/-! ### The deterministic bounds -/

/-- Along the flow, `log y - L / (2 d²)` increases and `L` decreases at a definite rate while `y² ≥ d² q`. -/
theorem det_bound {y L q : ℝ → ℝ} {τ d : ℝ} (hτ : 0 ≤ τ) (hd : 0 < d) (hyc : ContinuousOn y (Icc 0 τ))
    (hLc : ContinuousOn L (Icc 0 τ)) (hy : ∀ t ∈ Icc 0 τ, 0 < y t) (hq : ∀ t ∈ Ioo 0 τ, 0 < q t ∧ d ^ 2 * q t ≤ y t ^ 2)
    (hy' : ∀ t ∈ Ioo 0 τ, HasDerivAt y (-2 * y t / q t) t)
    (hL' : ∀ t ∈ Ioo 0 τ, HasDerivAt L (-4 * y t ^ 2 / q t ^ 2) t) :
    Real.log (y 0) + (L τ - L 0) / (2 * d ^ 2) ≤ Real.log (y τ) ∧ L τ ≤ L 0 - 4 * d ^ 4 / y 0 ^ 2 * τ := by
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
  have h1 : τ ∈ Icc 0 τ := ⟨hτ, le_rfl⟩
  have hoo : ∀ t ∈ Ioo 0 τ, t ∈ Icc 0 τ := fun t ht => Ioo_subset_Icc_self ht
  have hyanti : AntitoneOn y (Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) hyc ?_ ?_
    · rw [interior_Icc]; exact fun t ht => (hy' t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hy' t ht).deriv]
      have := hy t (hoo t ht)
      have := (hq t ht).1
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) this.le
  constructor
  · have hm : MonotoneOn (fun t => Real.log (y t) - L t / (2 * d ^ 2)) (Icc 0 τ) := by
      have hder : ∀ t ∈ Ioo 0 τ, HasDerivAt (fun t => Real.log (y t) - L t / (2 * d ^ 2))
          (-2 * y t / q t / y t - -4 * y t ^ 2 / q t ^ 2 / (2 * d ^ 2)) t := fun t ht =>
        ((hy' t ht).log (hy t (hoo t ht)).ne').sub ((hL' t ht).div_const _)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
        ((hyc.log fun t ht => (hy t ht).ne').sub (hLc.div_const _)) ?_ ?_
      · rw [interior_Icc]; exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hder t ht).deriv]
        have hy0 := hy t (hoo t ht)
        obtain ⟨hq0, hq1⟩ := hq t ht
        have e : -2 * y t / q t / y t - -4 * y t ^ 2 / q t ^ 2 / (2 * d ^ 2)
            = 2 * (y t ^ 2 - d ^ 2 * q t) / (q t ^ 2 * d ^ 2) := by
          field_simp
          ring
        rw [e]
        exact div_nonneg (by linarith) (by positivity)
    have := hm h0 h1 hτ
    simp only at this
    rw [sub_div]
    linarith
  · set k : ℝ := 4 * d ^ 4 / y 0 ^ 2 with hk
    have hm : AntitoneOn (fun t => L t + k * t) (Icc 0 τ) := by
      have hder : ∀ t ∈ Ioo 0 τ, HasDerivAt (fun t => L t + k * t) (-4 * y t ^ 2 / q t ^ 2 + k) t := fun t ht => by
        have h := (hL' t ht).add ((hasDerivAt_id t).const_mul k)
        rw [mul_one] at h
        exact h
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) (hLc.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
      · rw [interior_Icc]; exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hder t ht).deriv]
        have hy0 := hy t (hoo t ht)
        have hy00 := hy 0 h0
        have hle : y t ≤ y 0 := hyanti h0 (hoo t ht) ht.1.le
        obtain ⟨hq0, hq1⟩ := hq t ht
        have a1 : k ≤ 4 * d ^ 4 / y t ^ 2 := by
          rw [hk]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        have a2 : 4 * d ^ 4 / y t ^ 2 ≤ 4 * y t ^ 2 / q t ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (d ^ 2 * q t) ^ 2 ≤ (y t ^ 2) ^ 2 := by gcongr
          nlinarith
        have a3 : -4 * y t ^ 2 / q t ^ 2 = -(4 * y t ^ 2 / q t ^ 2) := by ring
        rw [a3]
        linarith
    have := hm h0 h1 hτ
    simp only [mul_zero, add_zero] at this
    linarith

section Tamed

variable {W : ℝ → ℝ} {c : ℝ} {z : ℂ}

theorem tamedZ_im (W : ℝ → ℝ) (c : ℝ) (z : ℂ) (t : ℝ) : (tamedZ W c z t).im = (tamedUnc W c z t).im := by
  simp [tamedZ]

theorem tamed_im_zero (hW : Continuous W) (hc : 0 < c) : (tamedZ W c z 0).im = z.im := by
  rw [tamedZ_im, tamedUnc_zero hW hc]

theorem tamedLogCR_zero (W : ℝ → ℝ) (c : ℝ) (z : ℂ) : tamedLogCR W c z 0 = Real.log z.im := by simp [tamedLogCR]

theorem hasDerivAt_tamed_im (hW : Continuous W) (hc : 0 < c) {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => (tamedZ W c z t).im) (2 / proj c (tamedZ W c z t)).im t := by
  have h := (tamedUnc_hasDerivWithinAt hW hc (ht.1.trans ht.2).le z t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  rw [tf_tamedUnc] at h
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have e : (fun t => (tamedZ W c z t).im) = fun t => Complex.imCLM (tamedUnc W c z t) :=
    funext fun t => tamedZ_im W c z t
  rw [e]
  exact h2

theorem hasDerivWithinAt_tamedLogCR (hW : Continuous W) (hc : 0 < c) {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (tamedLogCR W c z) (tamedLField c (tamedZ W c z t)) (Icc 0 T) t :=
  (IGBlueprint.Lib.GapPath.hasDerivWithinAt_integral_Icc
    ((continuous_tamedLField hc).comp_continuousOn (continuousOn_tamedZ hW hc hT z)) ht).const_add _

theorem hasDerivAt_tamedLogCR (hW : Continuous W) (hc : 0 < c) {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (tamedLogCR W c z) (tamedLField c (tamedZ W c z t)) t :=
  (hasDerivWithinAt_tamedLogCR hW hc (ht.1.trans ht.2).le (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

theorem tamedLogCR_lt (hW : Continuous W) (hc : 0 < c) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    tamedLogCR W c z b < tamedLogCR W c z a := by
  have hb : 0 ≤ b := ha.trans hab.le
  have h : StrictAntiOn (tamedLogCR W c z) (Icc 0 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 b)
      (fun t ht => (hasDerivWithinAt_tamedLogCR hW hc hb ht).continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    rw [(hasDerivAt_tamedLogCR hW hc ht).deriv, tamedLField]
    have h1 : 0 < (proj c (tamedZ W c z t)).im := hc.trans_le (proj_im_ge_tamed c _)
    have h2 : 0 < ‖proj c (tamedZ W c z t)‖ := hc.trans_le (norm_proj_ge_tamed c _)
    exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos h1]) (by positivity)
  exact h ⟨ha, hab.le⟩ ⟨hb, le_rfl⟩ hab

theorem tame_bound (hW : Continuous W) (hc : 0 < c) {d τ : ℝ} (hτ : 0 ≤ τ) (hd : 0 < d)
    (hy : ∀ t ∈ Icc 0 τ, 0 < (tamedZ W c z t).im)
    (hin : ∀ t ∈ Ioo 0 τ, c ≤ (tamedZ W c z t).im ∧ d * ‖tamedZ W c z t‖ ≤ (tamedZ W c z t).im) :
    Real.log z.im + (tamedLogCR W c z τ - Real.log z.im) / (2 * d ^ 2) ≤ Real.log (tamedZ W c z τ).im ∧
      tamedLogCR W c z τ ≤ Real.log z.im - 4 * d ^ 4 / z.im ^ 2 * τ := by
  have hn : ∀ t ∈ Ioo 0 τ, 0 < ‖tamedZ W c z t‖ := fun t ht =>
    (hy t (Ioo_subset_Icc_self ht)).trans_le (Complex.im_le_norm _)
  have h := det_bound (y := fun t => (tamedZ W c z t).im) (L := tamedLogCR W c z) (q := fun t => ‖tamedZ W c z t‖ ^ 2)
    hτ hd (Complex.continuous_im.comp_continuousOn (continuousOn_tamedZ hW hc hτ z))
    (fun t ht => (hasDerivWithinAt_tamedLogCR hW hc hτ ht).continuousWithinAt) hy
    (fun t ht => ⟨by have := hn t ht; positivity, by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hd.le (norm_nonneg _)) (hin t ht).2 2⟩)
    (fun t ht => by
      refine (hasDerivAt_tamed_im hW hc ht).congr_deriv ?_
      rw [proj_of_le (hin t ht).1, Complex.div_im, Complex.normSq_eq_norm_sq]
      norm_num
      ring)
    (fun t ht => by
      refine (hasDerivAt_tamedLogCR hW hc ht).congr_deriv ?_
      rw [tamedLField, proj_of_le (hin t ht).1]
      ring)
  simp only [tamed_im_zero hW hc, tamedLogCR_zero] at h
  exact h

end Tamed

/-! ### The stopped state -/

/-- The height of the taming. -/
def cc (z : ℂ) (ℓ d : ℝ) : ℝ := min (Real.exp (Real.log z.im - (Real.log z.im - ℓ) / (2 * d ^ 2)) / 2) d

/-- The time horizon. -/
def TT (z : ℂ) (ℓ d : ℝ) : ℝ≥0 := (max ((Real.log z.im - ℓ) * z.im ^ 2 / (4 * d ^ 4)) (1 / d)).toNNReal

/-- The stopping region. -/
def Clo (c ℓ d : ℝ) : Set (ℂ × ℝ) := opCl c ℓ ∪ {x | x.1.im ≤ d * ‖x.1‖}

theorem isClosed_Clo (c ℓ d : ℝ) : IsClosed (Clo c ℓ d) :=
  (isClosed_opCl c ℓ).union (isClosed_le (Complex.continuous_im.comp continuous_fst)
    (continuous_const.mul continuous_fst.norm))

theorem cc_pos {z : ℂ} {ℓ d : ℝ} (hd : 0 < d) : 0 < cc z ℓ d := lt_min (by positivity) hd

theorem cc_le {z : ℂ} (hz : 0 < z.im) {ℓ d : ℝ} (hℓ : ℓ ≤ Real.log z.im) : cc z ℓ d ≤ z.im := by
  have h1 : Real.exp (Real.log z.im - (Real.log z.im - ℓ) / (2 * d ^ 2)) ≤ Real.exp (Real.log z.im) :=
    Real.exp_le_exp.2 (sub_le_self _ (div_nonneg (by linarith) (by positivity)))
  rw [Real.exp_log hz] at h1
  exact (min_le_left _ _).trans (by linarith)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The stopping time. -/
def stp (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (ℓ d : ℝ) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (opProc κ B (cc z ℓ d) z) (Clo (cc z ℓ d) ℓ d) 0 (TT z ℓ d) ω

/-- The stopped state. -/
def stV (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (ℓ d : ℝ) (ω : Ω) : ℂ × ℝ :=
  opProc κ B (cc z ℓ d) z (stp κ B z ℓ d ω) ω

theorem mem_opK_of_before (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {κ : ℝ} {z : ℂ} (hz : 0 < z.im)
    {ℓ d : ℝ} (hℓ : ℓ ≤ Real.log z.im) (hd : 0 < d) (ω : Ω) (t : ℝ≥0)
    (hs : ∀ s < t, opProc κ B (cc z ℓ d) z s ω ∉ Clo (cc z ℓ d) ℓ d) :
    opProc κ B (cc z ℓ d) z t ω ∈ opK (cc z ℓ d) ℓ (Real.log z.im) :=
  opProc_mem_opK hBc hB0 (cc_pos hd) κ (cc_le hz hℓ) hℓ ω t fun s hst h => hs s hst (Or.inl h)

/-- Where the stopped state lies: the level is reached by the true flow, or the angle is small. -/
theorem stV_cases (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {κ : ℝ} {z : ℂ} (hz : 0 < z.im)
    {ℓ d : ℝ} (hℓ : ℓ ≤ Real.log z.im) (hd : 0 < d) (ω : Ω) :
    (0 < (stV κ B z ℓ d ω).1.im ∧ ℓ ≤ (stV κ B z ℓ d ω).2 ∧ (stV κ B z ℓ d ω).2 ≤ Real.log z.im) ∧
      (((stV κ B z ℓ d ω).2 = ℓ ∧ ∃ t : ℝ, 0 ≤ t ∧ z ∉ fwdHull (drive κ B ω) t ∧ fwdLogCR (drive κ B ω) t z = ℓ) ∨
        (stV κ B z ℓ d ω).1.im ≤ d * ‖(stV κ B z ℓ d ω).1‖) := by
  set c := cc z ℓ d with hc
  have hc0 : 0 < c := cc_pos hd
  set W := drive κ B ω with hWd
  have hW : Continuous W := NonSwallow.continuous_drive_ns hBc κ ω
  set U := opProc κ B c z with hU
  set σ := stp κ B z ℓ d ω with hσ
  have hσT : σ ≤ TT z ℓ d := hittingBtwn_le ω
  have hbef : ∀ s < σ, U s ω ∉ Clo c ℓ d := fun s hs => notMem_of_lt_hittingBtwn hs zero_le
  have hK : ∀ s ≤ σ, U s ω ∈ opK c ℓ (Real.log z.im) := fun s hs =>
    mem_opK_of_before hBc hB0 hz hℓ hd ω s fun r hr => hbef r (hr.trans_le hs)
  have hKσ := hK σ le_rfl
  have hre : ∀ t ∈ Icc (0 : ℝ) σ, c ≤ (tamedZ W c z t).im := fun t ht =>
    (hK ⟨t, ht.1⟩ (by exact_mod_cast ht.2)).1
  have hin : ∀ t ∈ Ioo (0 : ℝ) σ, c ≤ (tamedZ W c z t).im ∧ d * ‖tamedZ W c z t‖ ≤ (tamedZ W c z t).im := by
    intro t ht
    refine ⟨hre t (Ioo_subset_Icc_self ht), ?_⟩
    have h := hbef ⟨t, ht.1.le⟩ (by exact_mod_cast ht.2)
    exact (not_le.1 fun h' => h (Or.inr h')).le
  obtain ⟨hb1, hb2⟩ := tame_bound (z := z) hW hc0 σ.coe_nonneg hd (fun t ht => hc0.trans_le (hre t ht)) hin
  have hLσ : ℓ ≤ tamedLogCR W c z σ := hKσ.2.1
  have hZσ : 0 < (tamedZ W c z σ).im := hc0.trans_le hKσ.1
  have h2c : c < (tamedZ W c z σ).im := by
    have h1 : Real.log z.im - (Real.log z.im - ℓ) / (2 * d ^ 2) ≤ Real.log (tamedZ W c z σ).im := by
      refine le_trans ?_ hb1
      have : -(Real.log z.im - ℓ) / (2 * d ^ 2) ≤ (tamedLogCR W c z σ - Real.log z.im) / (2 * d ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [neg_div] at this
      linarith
    have h2 := (Real.le_log_iff_exp_le hZσ).1 h1
    have h3 : c ≤ Real.exp (Real.log z.im - (Real.log z.im - ℓ) / (2 * d ^ 2)) / 2 := min_le_left _ _
    have h4 := Real.exp_pos (Real.log z.im - (Real.log z.im - ℓ) / (2 * d ^ 2))
    linarith
  have hUc : ∀ ω, Continuous (U · ω) := continuous_opProc hBc hc0 κ z
  have hhit : U σ ω ∈ Clo c ℓ d := by
    by_cases hex : ∃ j ∈ Icc 0 (TT z ℓ d), U j ω ∈ Clo c ℓ d
    · exact opw_mem_hit hUc (isClosed_Clo c ℓ d) hex
    · have hT : σ = TT z ℓ d := by
        show hittingBtwn U (Clo c ℓ d) 0 (TT z ℓ d) ω = _
        simp only [hittingBtwn, if_neg hex]
      refine Or.inl (Or.inr ?_)
      show tamedLogCR W c z σ ≤ ℓ
      refine hb2.trans ?_
      have h1 : (Real.log z.im - ℓ) * z.im ^ 2 / (4 * d ^ 4) ≤ σ := by
        rw [hT]; exact (le_max_left _ _).trans (Real.le_coe_toNNReal _)
      have h2 : 4 * d ^ 4 / z.im ^ 2 * ((Real.log z.im - ℓ) * z.im ^ 2 / (4 * d ^ 4)) = Real.log z.im - ℓ := by
        field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * d ^ 4 / z.im ^ 2 by positivity)
      rw [h2] at h3
      linarith
  refine ⟨⟨hZσ, hLσ, hKσ.2.2⟩, ?_⟩
  rcases hhit with (h | h) | h
  · exact absurd h (not_le.2 h2c)
  · left
    have hLe : tamedLogCR W c z σ = ℓ := le_antisymm h hLσ
    refine ⟨hLe, σ, σ.coe_nonneg, ?_, ?_⟩
    · -- the flow lives a little longer
      have hcont : ContinuousOn (fun t => (tamedZ W c z t).im) (Icc 0 ((σ : ℝ) + 1)) :=
        Complex.continuous_im.comp_continuousOn (continuousOn_tamedZ hW hc0 (by positivity) z)
      have hmem : (σ : ℝ) ∈ Icc (0 : ℝ) (σ + 1) := ⟨σ.coe_nonneg, by linarith⟩
      have hev := (hcont σ hmem).eventually (lt_mem_nhds h2c)
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
      set T' : ℝ := σ + min (ε / 2) 1 with hT'
      have hmin : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
      have hσ0 := σ.coe_nonneg
      have him : ∀ t ∈ Icc (0 : ℝ) T', c ≤ (tamedZ W c z t).im := by
        intro t ht
        rcases le_total t σ with h' | h'
        · exact hre t ⟨ht.1, h'⟩
        · have h3 : t ∈ Metric.ball (σ : ℝ) ε ∩ Icc (0 : ℝ) (σ + 1) := by
            refine ⟨?_, ht.1, ht.2.trans (by rw [hT']; linarith [min_le_right (ε / 2) 1])⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
            have := ht.2
            rw [hT'] at this
            linarith [min_le_left (ε / 2) 1]
          exact (hεs h3).le
      exact LoewnerAlgebra.not_mem_fwdHull_of_sol hσ0 (by rw [hT']; linarith)
        (fwdMap_eq_tamedZ hW hc0 (by rw [hT']; linarith) hz him).1
    · have hmap := (fwdMap_eq_tamedZ hW hc0 σ.coe_nonneg hz hre).2
      rw [← (opState_eq_tamed hW hc0 hz σ.coe_nonneg fun s hs => by rw [hmap s hs]; exact hre s hs).2]
      exact hLe
  · exact Or.inr h

/-- If the flow reaches the level at time `t` before `z` is swallowed, the stopped state is the state at time `t`
for all small `d`. -/
theorem stV_eventually (hBc : ∀ ω, Continuous (B · ω)) {κ : ℝ} {z : ℂ} (hz : 0 < z.im) {ℓ : ℝ} {ω : Ω} {t : ℝ}
    (ht : 0 ≤ t) (hnot : z ∉ fwdHull (drive κ B ω) t) (hlog : fwdLogCR (drive κ B ω) t z = ℓ) :
    ∃ d0 > 0, ∀ d, 0 < d → d < d0 → stV κ B z ℓ d ω = (fwdMap (drive κ B ω) t z, ℓ) := by
  set W := drive κ B ω with hWd
  have hW : Continuous W := NonSwallow.continuous_drive_ns hBc κ ω
  have hcont := continuousOn_fwdMap_time hW ht (show z ∈ H \ fwdHull W t from ⟨hz, hnot⟩)
  have hpos : ∀ s ∈ Icc (0 : ℝ) t, 0 < (fwdMap W s z).im := fun s hs =>
    (MainMart.im_fwdMap_pos_and_clock hW hs.1 ⟨hz, fun h =>
      hnot ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hs.2)⟩⟩).1
  have hnpos : ∀ s ∈ Icc (0 : ℝ) t, 0 < ‖fwdMap W s z‖ := fun s hs => (hpos s hs).trans_le (Complex.im_le_norm _)
  have himc : ContinuousOn (fun s => (fwdMap W s z).im) (Icc 0 t) := Complex.continuous_im.comp_continuousOn hcont
  obtain ⟨s1, hs1, hm1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht) himc
  obtain ⟨s2, hs2, hm2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht)
    (himc.div hcont.norm fun s hs => (hnpos s hs).ne')
  refine ⟨min (min (fwdMap W s1 z).im ((fwdMap W s2 z).im / ‖fwdMap W s2 z‖)) (1 / (t + 1)),
    lt_min (lt_min (hpos s1 hs1) (div_pos (hpos s2 hs2) (hnpos s2 hs2))) (by positivity), fun d hd hd0 => ?_⟩
  have hd1 : d < (fwdMap W s1 z).im := hd0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hd2 : d < (fwdMap W s2 z).im / ‖fwdMap W s2 z‖ := hd0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hd3 : d < 1 / (t + 1) := hd0.trans_le (min_le_right _ _)
  set c := cc z ℓ d with hc
  have hc0 : 0 < c := cc_pos hd
  have hcd : c ≤ d := min_le_right _ _
  have him : ∀ s ∈ Icc (0 : ℝ) t, d < (fwdMap W s z).im := fun s hs => hd1.trans_le (hm1 hs)
  have hrat : ∀ s ∈ Icc (0 : ℝ) t, d * ‖fwdMap W s z‖ < (fwdMap W s z).im := fun s hs =>
    (lt_div_iff₀ (hnpos s hs)).1 (hd2.trans_le (hm2 hs))
  have hst : ∀ s ∈ Icc (0 : ℝ) t, tamedZ W c z s = fwdMap W s z ∧ tamedLogCR W c z s = fwdLogCR W s z :=
    fun s hs => opState_eq_tamed hW hc0 hz hs.1 fun s' hs' => hcd.trans (him s' ⟨hs'.1, hs'.2.trans hs.2⟩).le
  set U := opProc κ B c z with hU
  have hUc : ∀ ω, Continuous (U · ω) := continuous_opProc hBc hc0 κ z
  set t' : ℝ≥0 := ⟨t, ht⟩ with ht'
  have htT : t' ≤ TT z ℓ d := by
    rw [← NNReal.coe_le_coe]
    have h1 : t + 1 < 1 / d := by
      rw [lt_div_iff₀ hd]
      rw [lt_div_iff₀ (by linarith)] at hd3
      linarith
    exact ((show t ≤ 1 / d by linarith).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _)
  have hLt : tamedLogCR W c z t = ℓ := by rw [(hst t ⟨ht, le_rfl⟩).2, hlog]
  have hmem : U t' ω ∈ Clo c ℓ d := Or.inl (Or.inr (show tamedLogCR W c z t ≤ ℓ from hLt.le))
  set σ := stp κ B z ℓ d ω with hσ
  have hσt : σ ≤ t' := hittingBtwn_le_of_mem zero_le htT hmem
  have hσm : U σ ω ∈ Clo c ℓ d := opw_mem_hit hUc (isClosed_Clo c ℓ d) ⟨t', ⟨zero_le, htT⟩, hmem⟩
  have hσI : (σ : ℝ) ∈ Icc (0 : ℝ) t := ⟨σ.coe_nonneg, by exact_mod_cast hσt⟩
  have hσL : tamedLogCR W c z σ ≤ ℓ := by
    rcases hσm with (h | h) | h
    · have h' : (tamedZ W c z σ).im ≤ c := h
      rw [(hst σ hσI).1] at h'
      exact absurd (h'.trans hcd) (not_le.2 (him σ hσI))
    · exact h
    · have h' : (tamedZ W c z σ).im ≤ d * ‖tamedZ W c z σ‖ := h
      rw [(hst σ hσI).1] at h'
      exact absurd h' (not_le.2 (hrat σ hσI))
  have hσe : (σ : ℝ) = t := by
    by_contra hne
    have := tamedLogCR_lt (z := z) hW hc0 σ.coe_nonneg (lt_of_le_of_ne hσI.2 hne)
    linarith
  show (tamedZ W c z σ, tamedLogCR W c z σ) = _
  rw [hσe, hLt, (hst t ⟨ht, le_rfl⟩).1]

/-! ### The test function on the state space -/

/-- The test function in the logarithm of the conformal radius and the angle. -/
def fF (κ g L0 : ℝ) (p : ℝ[X]) (L θ : ℝ) : ℝ := phiM κ L θ * (Real.exp (g * (L0 - L)) * p.eval (Real.cos θ))

theorem radGen_fF {κ g l L0 : ℝ} (hκ : 0 < κ) (hg : 4 / κ * g = l) {p : ℝ[X]} (hp : gop (4 / κ) p = -C l * p)
    {L θ : ℝ} (hθ : θ ∈ Ioo 0 π) : radGen κ (fF κ g L0 p) L θ = 0 := by
  have hs : ∀ y ∈ Ioo 0 π, Real.sin y ≠ 0 := fun y hy => (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  set m : ℝ := 8 / κ - 1 with hm
  have hS : ∀ y ∈ Ioo 0 π, HasDerivAt (phiM κ L) (m * (Real.cos y / Real.sin y) * phiM κ L y) y := by
    intro y hy
    have : DifferentiableAt ℝ (phiM κ L) y :=
      ((Real.hasDerivAt_sin y).rpow_const (p := 8 / κ - 1) (Or.inl (hs y hy))).differentiableAt.const_mul
        (Real.exp ((κ / 8 - 1) * L))
    rw [← deriv_phiM_theta hy]
    exact this.hasDerivAt
  set e : ℝ := Real.exp (g * (L0 - L)) with he
  set v : ℝ → ℝ := fun y => p.eval (Real.cos y) with hv
  set v1 : ℝ → ℝ := fun y => -(Real.sin y) * (derivative p).eval (Real.cos y) with hv1
  set v2 : ℝ := Real.sin θ ^ 2 * (derivative (derivative p)).eval (Real.cos θ)
    - Real.cos θ * (derivative p).eval (Real.cos θ) with hv2
  have d1 : ∀ y ∈ Ioo 0 π, HasDerivAt (fF κ g L0 p L)
      (phiM κ L y * (e * (m * (Real.cos y / Real.sin y) * v y + v1 y))) y := by
    intro y hy
    refine ((hS y hy).mul ((hasDerivAt_poly_cos p y).const_mul e)).congr_deriv ?_
    simp only [hv, hv1]
    ring
  have hev : deriv (fF κ g L0 p L) =ᶠ[𝓝 θ]
      fun y => phiM κ L y * (e * (m * (Real.cos y / Real.sin y) * v y + v1 y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with y hy
    exact (d1 y hy).deriv
  have hct : HasDerivAt (fun y => Real.cos y / Real.sin y) (-1 - (Real.cos θ / Real.sin θ) ^ 2) θ := by
    refine ((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) (hs θ hθ)).congr_deriv ?_
    have := hs θ hθ
    field_simp
  have d2 : deriv (deriv (fF κ g L0 p L)) θ =
      phiM κ L θ * e * (m * (Real.cos θ / Real.sin θ) * (m * (Real.cos θ / Real.sin θ) * v θ + v1 θ)
        + (m * (-1 - (Real.cos θ / Real.sin θ) ^ 2) * v θ + m * (Real.cos θ / Real.sin θ) * v1 θ + v2)) := by
    rw [hev.deriv_eq]
    refine (((hS θ hθ).mul ((((hct.const_mul m).mul (hasDerivAt_poly_cos p θ)).add
      (hasDerivAt_poly_cos' p θ)).const_mul e)).congr_deriv ?_).deriv
    simp only [hv, hv1, hv2, Pi.add_apply, Pi.mul_apply]
    ring
  have d3 : deriv (fun L' => fF κ g L0 p L' θ) L = phiM κ L θ * e * v θ * (κ / 8 - 1 - g) := by
    have h1 : HasDerivAt (fun L' => phiM κ L' θ) ((κ / 8 - 1) * phiM κ L θ) L := by
      rw [← deriv_phiM_L]
      have : DifferentiableAt ℝ (fun L' : ℝ => phiM κ L' θ) L := by unfold phiM; fun_prop
      exact this.hasDerivAt
    have h2 : HasDerivAt (fun L' : ℝ => Real.exp (g * (L0 - L'))) (e * -g) L := by
      refine (((hasDerivAt_id L).const_sub L0).const_mul g).exp.congr_deriv ?_
      simp [he]
    refine ((h1.mul (h2.mul_const (v θ))).congr_deriv ?_).deriv
    ring
  have hgop := gop_angle hp (hs θ hθ)
  rw [Real.cot_eq_cos_div_sin] at hgop
  rw [radGen, d3, d2, (d1 θ hθ).deriv]
  have ha : -(4 / κ) * (κ / 8 - 1) - m / 2 = 0 := by rw [hm]; field_simp; ring
  have hb : m * (m - 1) / 2 + (1 - 4 / κ) * m = 0 := by rw [hm]; field_simp; ring
  have hc : m + 1 - 4 / κ = 4 / κ := by rw [hm]; ring
  simp only [hv, hv1, hv2] at *
  linear_combination (phiM κ L θ * e * p.eval (Real.cos θ)) * ha
    + (phiM κ L θ * e * p.eval (Real.cos θ) * (Real.cos θ / Real.sin θ) ^ 2) * hb
    + (phiM κ L θ * e * p.eval (Real.cos θ)) * hg + (phiM κ L θ * e) * hgop
    + (phiM κ L θ * e * (Real.cos θ / Real.sin θ) * (-(Real.sin θ) * (derivative p).eval (Real.cos θ))) * hc

theorem contDiffOn_fF (κ g L0 : ℝ) (p : ℝ[X]) :
    ContDiffOn ℝ 3 (Function.uncurry (fF κ g L0 p)) (univ ×ˢ Ioo 0 π) := by
  have h : ContDiff ℝ 3 (fun x : ℝ × ℝ => Real.exp (g * (L0 - x.1)) * p.eval (Real.cos x.2)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst))).mul
      ((contDiff_poly p 3).comp (Real.contDiff_cos.comp contDiff_snd))
  exact (contDiffOn_uncurry_phiM κ).mul h.contDiffOn

theorem contDiffOn_fF_state (κ g L0 : ℝ) (p : ℝ[X]) :
    ContDiffOn ℝ 3 (fun x : ℂ × ℝ => fF κ g L0 p x.2 (Complex.arg x.1)) {x | 0 < x.1.im} := by
  intro x hx
  have hmem : (x.2, Complex.arg x.1) ∈ univ ×ˢ Ioo 0 π := ⟨trivial, arg_mem_Ioo_of_im_pos hx⟩
  have hΦ : ContDiffAt ℝ 3 (Function.uncurry (fF κ g L0 p)) (x.2, Complex.arg x.1) :=
    (contDiffOn_fF κ g L0 p).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)
  have hΨ : ContDiffAt ℝ 3 (fun y : ℂ × ℝ => (y.2, Complex.arg y.1)) x :=
    contDiffAt_snd.prodMk ((contDiffAt_arg (show 0 < x.1.im from hx)).comp x contDiffAt_fst)
  exact (hΦ.comp x hΨ).contDiffWithinAt

/-- The test function is bounded by a constant times a power of the sine. -/
theorem exists_fF_bound {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (g L0 ℓ : ℝ) (p : ℝ[X]) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℂ × ℝ, 0 < x.1.im → ℓ ≤ x.2 → x.2 ≤ L0 →
      |fF κ g L0 p x.2 (Complex.arg x.1)| ≤ A * (x.1.im / ‖x.1‖) ^ (8 / κ - 1) := by
  have hcont : Continuous fun y : ℝ × ℝ =>
      Real.exp ((κ / 8 - 1) * y.1) * (Real.exp (g * (L0 - y.1)) * p.eval y.2) := by
    have := p.continuous
    fun_prop
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc ℓ L0 ×ˢ Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨|A|, abs_nonneg A, fun x hx h1 h2 => ?_⟩
  have h := hA (x.2, Real.cos (Complex.arg x.1)) ⟨⟨h1, h2⟩, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩⟩
  have hs : 0 ≤ (x.1.im / ‖x.1‖) ^ (8 / κ - 1) := Real.rpow_nonneg (div_nonneg hx.le (norm_nonneg _)) _
  have e : fF κ g L0 p x.2 (Complex.arg x.1) = Real.exp ((κ / 8 - 1) * x.2)
      * (Real.exp (g * (L0 - x.2)) * p.eval (Real.cos (Complex.arg x.1))) * (x.1.im / ‖x.1‖) ^ (8 / κ - 1) := by
    rw [fF, phiM, Complex.sin_arg]; ring
  rw [e, abs_mul, abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_right ?_ hs
  rw [← Real.norm_eq_abs]
  exact h.trans (le_abs_self A)

/-- The stopped identity on the flow side. -/
theorem stV_integral (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    (hB0 : ∀ ω, B 0 ω = 0) {κ g l : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hg : 4 / κ * g = l) {p : ℝ[X]}
    (hp : gop (4 / κ) p = -C l * p) {z : ℂ} (hz : 0 < z.im) {ℓ d : ℝ} (hℓ : ℓ ≤ Real.log z.im) (hd : 0 < d) :
    Measurable (stV κ B z ℓ d) ∧ ∫ ω, fF κ g (Real.log z.im) p (stV κ B z ℓ d ω).2 (Complex.arg (stV κ B z ℓ d ω).1) ∂P
      = fF κ g (Real.log z.im) p (Real.log z.im) (Complex.arg z) := by
  have hc := cc_pos (z := z) (ℓ := ℓ) hd
  have hp0 : 0 ≤ 8 / κ - 1 := by rw [sub_nonneg, le_div_iff₀ hκ]; linarith
  obtain ⟨A, hA0, hA⟩ := exists_fF_bound hκ hκ8 g (Real.log z.im) ℓ p
  obtain ⟨h1, -, h3⟩ := stopped_const hB hBc hBm hB0 (lipschitzWith_opDrift hc) (norm_opDrift_le hc)
    (opProc_integralEq hBc hc κ z) (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst))
    (isClosed_Clo (cc z ℓ d) ℓ d) (isClosed_opK (cc z ℓ d) ℓ (Real.log z.im)) (fun x hx => hc.trans_le hx.1)
    (contDiffOn_fF_state κ g (Real.log z.im) p) (fun x hx _ => by
      obtain ⟨Z, L⟩ := x
      rw [dynkinGen_opDrift_angle hκ hc (φ := fF κ g (Real.log z.im) p) (contDiffOn_fF κ g (Real.log z.im) p) hx.1,
        radGen_fF hκ hg hp (arg_mem_Ioo_of_im_pos (hc.trans_le hx.1)), mul_zero])
    (TT z ℓ d) (fun ω t _ hs => mem_opK_of_before hBc hB0 hz hℓ hd ω t hs) (M := A) (fun x hx => by
      have hx0 : 0 < x.1.im := hc.trans_le hx.1
      refine (hA x hx0 hx.2.1 hx.2.2).trans (mul_le_of_le_one_right hA0 ?_)
      exact Real.rpow_le_one (div_nonneg hx0.le (norm_nonneg _))
        (div_le_one_of_le₀ (Complex.im_le_norm _) (norm_nonneg _)) hp0)
  exact ⟨h1, h3⟩

/-- **The flow side.** The event that the level `ℓ` is reached, the angle at that time, and its polynomial moments. -/
theorem flow_side {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    (hB0 : ∀ ω, B 0 ω = 0) {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) {z : ℂ} (hz : 0 < z.im) (s : ℝ≥0) :
    ∃ (E : Set Ω) (Θ : Ω → ℝ), MeasurableSet E ∧ Measurable Θ ∧ (∀ ω ∈ E, Θ ω ∈ Ioo 0 π) ∧
      (∀ A : Set ℝ, angleEvent κ B z s A = E ∩ Θ ⁻¹' A) ∧
      ∀ (p : ℝ[X]) (l : ℝ), gop (4 / κ) p = -C l * p →
        Real.exp (l * s) * ∫ ω in E, phiM κ (Real.log z.im - 4 / κ * s) (Θ ω) * p.eval (Real.cos (Θ ω)) ∂P
          = phiM κ (Real.log z.im) (Complex.arg z) * p.eval (Real.cos (Complex.arg z)) := by
  have hPm : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set ℓ : ℝ := Real.log z.im - 4 / κ * s with hℓd
  have hℓ : ℓ ≤ Real.log z.im := by
    have : 0 ≤ 4 / κ * (s : ℝ) := mul_nonneg (by positivity) s.coe_nonneg
    linarith
  set wit : Ω → ℝ → Prop := fun ω t =>
    0 ≤ t ∧ z ∉ fwdHull (drive κ B ω) t ∧ fwdLogCR (drive κ B ω) t z = ℓ with hwit
  set E : Set Ω := {ω | ∃ t, wit ω t} with hE
  classical
  set Z : Ω → ℂ := fun ω => if h : ∃ t, wit ω t then fwdMap (drive κ B ω) h.choose z else 0 with hZ
  set d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hd
  have hdp : ∀ n, 0 < d n := fun n => by positivity
  have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set V : ℕ → Ω → ℂ × ℝ := fun n => stV κ B z ℓ (d n) with hV
  have hVe : ∀ ω t, wit ω t → ∀ᶠ n in atTop, V n ω = (fwdMap (drive κ B ω) t z, ℓ) := by
    intro ω t ht
    obtain ⟨d0, hd0, h⟩ := stV_eventually hBc hz ht.1 ht.2.1 ht.2.2
    filter_upwards [hdlim.eventually (gt_mem_nhds hd0)] with n hn
    exact h (d n) (hdp n) hn
  have hZw : ∀ ω t, wit ω t → Z ω = fwdMap (drive κ B ω) t z := by
    intro ω t ht
    have hex : ∃ t, wit ω t := ⟨t, ht⟩
    obtain ⟨n, h1, h2⟩ := ((hVe ω t ht).and (hVe ω _ hex.choose_spec)).exists
    have : Z ω = fwdMap (drive κ B ω) hex.choose z := dif_pos hex
    rw [this]
    exact congrArg Prod.fst (h2.symm.trans h1)
  have hVE : ∀ ω ∈ E, ∀ᶠ n in atTop, V n ω = (Z ω, ℓ) := by
    rintro ω ⟨t, ht⟩
    rw [hZw ω t ht]
    exact hVe ω t ht
  have hVc := fun n ω => stV_cases (κ := κ) hBc hB0 hz hℓ (hdp n) ω
  have hVn : ∀ ω, ω ∉ E → ∀ n, (V n ω).1.im ≤ d n * ‖(V n ω).1‖ := by
    intro ω hω n
    rcases (hVc n ω).2 with h | h
    · exact absurd h.2 hω
    · exact h
  have hZpos : ∀ ω ∈ E, 0 < (Z ω).im := by
    rintro ω ⟨t, ht⟩
    rw [hZw ω t ht]
    exact (MainMart.im_fwdMap_pos_and_clock (NonSwallow.continuous_drive_ns hBc κ ω) ht.1 ⟨hz, ht.2.1⟩).1
  have hVm : ∀ n, Measurable (V n) := fun n =>
    (stV_integral hB hBc hBm hB0 hκ hκ8 (g := 0) (l := 0) (p := 0) (by simp) (by simp [gop]) hz hℓ (hdp n)).1
  set Good : ℕ → Set Ω := fun n => {ω | (V n ω).2 = ℓ ∧ d n * ‖(V n ω).1‖ < (V n ω).1.im} with hGood
  have hGm : ∀ n, MeasurableSet (Good n) := fun n =>
    (measurableSet_eq_fun (measurable_snd.comp (hVm n)) measurable_const).inter
      (measurableSet_lt ((measurable_fst.comp (hVm n)).norm.const_mul _)
        (Complex.measurable_im.comp (measurable_fst.comp (hVm n))))
  have hGE : ∀ ω ∈ E, ∀ᶠ n in atTop, ω ∈ Good n := by
    intro ω hω
    have h1 : Tendsto (fun n => d n * ‖Z ω‖) atTop (𝓝 0) := by simpa using hdlim.mul_const ‖Z ω‖
    filter_upwards [hVE ω hω, h1.eventually (gt_mem_nhds (hZpos ω hω))] with n h2 h3
    show (V n ω).2 = ℓ ∧ d n * ‖(V n ω).1‖ < (V n ω).1.im
    rw [h2]
    exact ⟨rfl, h3⟩
  have hGn : ∀ ω, ω ∉ E → ∀ n, ω ∉ Good n := fun ω hω n h => absurd (hVn ω hω n) (not_le.2 h.2)
  have hEm : MeasurableSet E := by
    refine measurableSet_of_tendsto_indicator atTop hGm fun ω => ?_
    by_cases hω : ω ∈ E
    · filter_upwards [hGE ω hω] with n hn
      exact ⟨fun _ => hω, fun _ => hn⟩
    · exact Eventually.of_forall fun n => ⟨fun h => absurd h (hGn ω hω n), fun h => absurd h hω⟩
  have hΘm : Measurable fun ω => Complex.arg (Z ω) := by
    refine measurable_of_tendsto_metrizable
      (f := fun n => (Good n).indicator fun ω => Complex.arg (V n ω).1)
      (fun n => (Complex.measurable_arg.comp (measurable_fst.comp (hVm n))).indicator (hGm n))
      (tendsto_pi_nhds.2 fun ω => ?_)
    refine tendsto_const_nhds.congr' ?_
    by_cases hω : ω ∈ E
    · filter_upwards [hGE ω hω, hVE ω hω] with n h1 h2
      rw [indicator_of_mem h1, h2]
    · refine Eventually.of_forall fun n => ?_
      show Complex.arg (Z ω) = (Good n).indicator (fun ω => Complex.arg (V n ω).1) ω
      rw [indicator_of_notMem (hGn ω hω n)]
      have : Z ω = 0 := dif_neg hω
      rw [this, Complex.arg_zero]
  refine ⟨E, fun ω => Complex.arg (Z ω), hEm, hΘm, fun ω hω => arg_mem_Ioo_of_im_pos (hZpos ω hω), ?_, ?_⟩
  · intro A
    ext ω
    constructor
    · rintro ⟨t, h0, h1, h2, h3⟩
      refine ⟨⟨t, h0, h1, h2⟩, ?_⟩
      show Complex.arg (Z ω) ∈ A
      rw [hZw ω t ⟨h0, h1, h2⟩]
      exact h3
    · rintro ⟨⟨t, ht⟩, h3⟩
      have h3' : Complex.arg (Z ω) ∈ A := h3
      rw [hZw ω t ht] at h3'
      exact ⟨t, ht.1, ht.2.1, ht.2.2, h3'⟩
  · intro p l hp
    set g : ℝ := κ / 4 * l with hgd
    have hg : 4 / κ * g = l := by rw [hgd]; field_simp
    set L0 := Real.log z.im with hL0
    have hm0 : 0 < 8 / κ - 1 := by rw [sub_pos, lt_div_iff₀ hκ]; linarith
    obtain ⟨A, hA0, hA⟩ := exists_fF_bound hκ hκ8 g L0 ℓ p
    set F : ℕ → Ω → ℝ := fun n ω => fF κ g L0 p (V n ω).2 (Complex.arg (V n ω).1) with hF
    have hFm : ∀ n, Measurable (F n) := by
      intro n
      have h : Measurable fun x : ℂ × ℝ => fF κ g L0 p x.2 (Complex.arg x.1) := by
        have ha : Measurable fun x : ℂ × ℝ => Complex.arg x.1 := Complex.measurable_arg.comp measurable_fst
        exact ((Real.measurable_exp.comp (measurable_snd.const_mul _)).mul
          ((Real.measurable_sin.comp ha).pow_const _)).mul
          ((Real.measurable_exp.comp ((measurable_const.sub measurable_snd).const_mul g)).mul
            (p.continuous.measurable.comp (Real.measurable_cos.comp ha)))
      exact h.comp (hVm n)
    have hq : ∀ n ω, 0 ≤ (V n ω).1.im / ‖(V n ω).1‖ := fun n ω =>
      div_nonneg (hVc n ω).1.1.le (norm_nonneg _)
    have hFb : ∀ n ω, |F n ω| ≤ A * ((V n ω).1.im / ‖(V n ω).1‖) ^ (8 / κ - 1) := fun n ω =>
      hA _ (hVc n ω).1.1 (hVc n ω).1.2.1 (hVc n ω).1.2.2
    have hFA : ∀ n ω, ‖F n ω‖ ≤ A := fun n ω => by
      rw [Real.norm_eq_abs]
      exact (hFb n ω).trans (mul_le_of_le_one_right hA0 (Real.rpow_le_one (hq n ω)
        (div_le_one_of_le₀ (Complex.im_le_norm _) (norm_nonneg _)) hm0.le))
    have hlim : ∀ ω, Tendsto (fun n => F n ω) atTop
        (𝓝 (E.indicator (fun ω => fF κ g L0 p ℓ (Complex.arg (Z ω))) ω)) := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hVE ω hω] with n hn
        simp only [hF, hn]
      · rw [indicator_of_notMem hω]
        have h1 : Tendsto (fun n => A * d n ^ (8 / κ - 1)) atTop (𝓝 0) := by
          have h2 := ((Real.continuousAt_rpow_const 0 (8 / κ - 1) (Or.inr hm0.le)).tendsto.comp hdlim).const_mul A
          rw [Real.zero_rpow hm0.ne', mul_zero] at h2
          exact h2
        refine squeeze_zero_norm (fun n => ?_) h1
        rw [Real.norm_eq_abs]
        refine (hFb n ω).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hq n ω) ?_ hm0.le) hA0)
        exact div_le_of_le_mul₀ (norm_nonneg _) (hdp n).le (hVn ω hω n)
    have hint := tendsto_integral_of_dominated_convergence (fun _ => A) (fun n => (hFm n).aestronglyMeasurable)
      (integrable_const A) (fun n => ae_of_all P (hFA n)) (ae_of_all P hlim)
    have hval : ∀ n, ∫ ω, F n ω ∂P = fF κ g L0 p L0 (Complex.arg z) := fun n =>
      (stV_integral hB hBc hBm hB0 hκ hκ8 hg hp hz hℓ (hdp n)).2
    simp only [hval] at hint
    have hres := tendsto_nhds_unique hint tendsto_const_nhds
    rw [integral_indicator hEm] at hres
    have e1 : fF κ g L0 p L0 (Complex.arg z) = phiM κ L0 (Complex.arg z) * p.eval (Real.cos (Complex.arg z)) := by
      simp [fF]
    have e2 : g * (L0 - ℓ) = l * s := by
      rw [hgd, hℓd]; field_simp; ring
    rw [← e1, ← hres, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [fF, e2]
    ring

end MoT.N23.TiltId

end

/-! ## The identity -/

open MeasureTheory ProbabilityTheory Set Polynomial QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal Real

namespace MoT.N23

/-- **Tilt identity** (Lawler and Rezaei, arXiv 1211.4146v2, (aug84), at one fixed clock time and for the angle at that time):
`P{T > s, θ_s ∈ A} = e^{-(4/κ - 1/2)s} (sin θ_0)^{8/κ-1} E*[(sin θ_s)^{1-8/κ}; θ_s ∈ A]`, `θ_0 = arg z`, where `E*` is the
expectation for any tilted angle started from `θ_0`. Such angles exist: `exists_isTiltedAngle`. -/
theorem tilt_identity {κ : ℝ} (hκ : κ ∈ Ioo 0 4) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (z : ℂ) (hz : 0 < z.im)
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q] (W θ : ℝ≥0 → Ω' → ℝ)
    (hθ : IsTiltedAngle κ (Complex.arg z) Q W θ) (s : ℝ≥0) (A : Set ℝ) (hA : MeasurableSet A) :
    P (angleEvent κ B z s A) =
      ENNReal.ofReal (Real.exp (-(4 / κ - 1 / 2) * s) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) *
        ∫⁻ ω in {ω | θ s ω ∈ A}, ENNReal.ofReal (Real.sin (θ s ω) ^ (1 - 8 / κ)) ∂Q := by
  have hκ0 : 0 < κ := hκ.1
  have hκ8 : κ < 8 := by linarith [hκ.2]
  have hx : Complex.arg z ∈ Ioo 0 π := arg_mem_Ioo_of_im_pos hz
  obtain ⟨G, hGm, hGc, hG0, hG, hGe⟩ := exists_good_version0 hB
  have hev : P (angleEvent κ B z s A) = P (angleEvent κ G z s A) := by
    refine measure_congr ?_
    filter_upwards [hGe] with ω hω
    have hd : drive κ B ω = drive κ G ω := by
      funext t
      simp only [drive, hω]
    refine propext ?_
    show ω ∈ angleEvent κ B z s A ↔ ω ∈ angleEvent κ G z s A
    simp only [angleEvent, mem_setOf_eq, hd]
  obtain ⟨E, Θ, hE, hΘ, hΘI, hang, hmom⟩ := TiltId.flow_side hG.toIsPreBrownianReal hGc hGm hG0 hκ0 hκ8 hz s
  set L0 : ℝ := Real.log z.im with hL0
  set ℓ : ℝ := L0 - 4 / κ * s with hℓ
  set c0 : ℝ := phiM κ L0 (Complex.arg z) with hc0
  have hc0p : 0 < c0 := phiM_pos hx
  have hθm : Measurable (θ s) := hθ.measurable s
  have hθI : ∀ᵐ ω ∂Q, θ s ω ∈ Ioo 0 π := hθ.equation.mono fun ω h => h.2.1 s
  set f1 : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (phiM κ ℓ y) with hf1
  have hphm : Measurable (phiM κ ℓ) := (Real.measurable_sin.pow_const _).const_mul _
  have hf1m : Measurable f1 := hphm.ennreal_ofReal
  set m : Measure ℝ := (P.restrict E).map Θ with hm
  set ν : Measure ℝ := Q.map (θ s) with hν
  have hmI : ∀ᵐ y ∂m, y ∈ Ioo 0 π :=
    (ae_map_iff hΘ.aemeasurable measurableSet_Ioo).2 ((ae_restrict_iff' hE).2 (ae_of_all _ hΘI))
  have hνI : ∀ᵐ y ∂ν, y ∈ Ioo 0 π := (ae_map_iff hθm.aemeasurable measurableSet_Ioo).2 hθI
  have : IsFiniteMeasure m := by rw [hm]; infer_instance
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hp0 : 0 ≤ 8 / κ - 1 := by rw [sub_nonneg, le_div_iff₀ hκ0]; linarith
  have hfin : ∫⁻ y, f1 y ∂m ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (Real.exp ((κ / 8 - 1) * ℓ)) ∂m) ?_ ?_
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · refine lintegral_mono_ae (hmI.mono fun y hy => ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.rpow_le_one (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).le (Real.sin_le_one _) hp0)
  have : IsFiniteMeasure (m.withDensity f1) := isFiniteMeasure_withDensity hfin
  have : IsFiniteMeasure (ENNReal.ofReal c0 • ν) := Measure.smul_finite ν ENNReal.ofReal_ne_top
  have hμ : m.withDensity f1 = ENNReal.ofReal c0 • ν := by
    refine TiltId.angle_ext (a := 4 / κ) (by positivity) ((withDensity_absolutelyContinuous m f1).ae_le hmI)
      (Measure.ae_smul_measure hνI _) fun p l hp => ?_
    have hcm : Measurable fun y : ℝ => p.eval (Real.cos y) := p.continuous.measurable.comp Real.measurable_cos
    have hfm : Measurable fun y : ℝ => (f1 y).toReal • p.eval (Real.cos y) := hf1m.ennreal_toReal.smul hcm
    have h1 := hmom p l hp
    have h2 := TiltId.tilt_moment hθ.brownian hθ.measurable (show 0 < 4 / κ by positivity) hx hθ.start hθ.equation hp s
    rw [integral_withDensity_eq_integral_toReal_smul hf1m (ae_of_all _ fun y => ENNReal.ofReal_lt_top),
      integral_smul_measure, ENNReal.toReal_ofReal hc0p.le, hm,
      integral_map hΘ.aemeasurable hfm.aestronglyMeasurable, hν,
      integral_map hθm.aemeasurable hcm.aestronglyMeasurable]
    have h3 : ∫ ω in E, (f1 (Θ ω)).toReal • p.eval (Real.cos (Θ ω)) ∂P
        = ∫ ω in E, phiM κ ℓ (Θ ω) * p.eval (Real.cos (Θ ω)) ∂P :=
      setIntegral_congr_fun hE fun ω hω => by
        simp only [hf1, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (phiM_nonneg (hΘI ω hω))]
    refine mul_left_cancel₀ (Real.exp_pos (l * s)).ne' ?_
    rw [h3, h1, ← h2, smul_eq_mul]
    ring
  have hback : m = ENNReal.ofReal c0 • ν.withDensity fun y => (f1 y)⁻¹ := by
    rw [← withDensity_smul_measure, ← hμ]
    exact (withDensity_inv_same hf1m
      (hmI.mono fun y hy => (ENNReal.ofReal_pos.2 (phiM_pos hy)).ne') (ae_of_all _ fun y => ENNReal.ofReal_ne_top)).symm
  have hinv : ∀ y ∈ Ioo 0 π, (f1 y)⁻¹
      = ENNReal.ofReal (Real.exp ((κ / 8 - 1) * ℓ))⁻¹ * ENNReal.ofReal (Real.sin y ^ (1 - 8 / κ)) := by
    intro y hy
    have hs := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    simp only [hf1]
    rw [← ENNReal.ofReal_inv_of_pos (phiM_pos hy), ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.exp_pos _).le), phiM,
      mul_inv, ← Real.rpow_neg hs.le, neg_sub]
  have hf1i : Measurable fun y => (f1 y)⁻¹ := hf1m.inv
  have hsm : Measurable fun ω => ENNReal.ofReal (Real.sin (θ s ω) ^ (1 - 8 / κ)) :=
    ((Real.measurable_sin.comp hθm).pow_const _).ennreal_ofReal
  have hconst : c0 * (Real.exp ((κ / 8 - 1) * ℓ))⁻¹
      = Real.exp (-(4 / κ - 1 / 2) * s) * Real.sin (Complex.arg z) ^ (8 / κ - 1) := by
    rw [hc0, phiM, ← Real.exp_neg, mul_right_comm, ← Real.exp_add]
    congr 2
    rw [hℓ]
    field_simp
    ring
  calc P (angleEvent κ B z s A) = m A := by
        rw [hev, hang A, hm, Measure.map_apply hΘ hA, Measure.restrict_apply (hΘ hA), inter_comm]
    _ = ENNReal.ofReal c0 * ∫⁻ y in A, (f1 y)⁻¹ ∂ν := by
        rw [hback, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul]
    _ = ENNReal.ofReal c0 * ∫⁻ ω in {ω | θ s ω ∈ A}, (f1 (θ s ω))⁻¹ ∂Q := by
        rw [hν, setLIntegral_map hA hf1i hθm]
        rfl
    _ = ENNReal.ofReal c0 * ∫⁻ ω in {ω | θ s ω ∈ A}, ENNReal.ofReal (Real.exp ((κ / 8 - 1) * ℓ))⁻¹ *
          ENNReal.ofReal (Real.sin (θ s ω) ^ (1 - 8 / κ)) ∂Q := by
        congr 1
        exact lintegral_congr_ae (ae_restrict_of_ae (hθI.mono fun ω hω => hinv _ hω))
    _ = _ := by
        rw [lintegral_const_mul _ hsm, ← mul_assoc, ← ENNReal.ofReal_mul hc0p.le, hconst]

end MoT.N23
