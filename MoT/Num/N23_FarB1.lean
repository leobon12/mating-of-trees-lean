import MoT.Num.N23_FarBDef
import QuantumZipper.Proofs.Probability.Girsanov.Generator
import QuantumZipper.Proofs.Thm11.AddendumLeftLimit2Dynkin

/-! # The drift identities

Nothing random. The library has: `dynkinGen` (`Proofs/ItoLite/Dynkin.lean`), the generator `DF·b + ½ D²F[e,e]`; its computation
along lines for another function of the same two-point state, `FrozenMart.dynkinGen_fzF2` (`Proofs/Thm11/FrozenMartingales.lean`),
and the openness of `FrozenMart.fzO2`. -/

set_option autoImplicit false
noncomputable section

open scoped ComplexConjugate

namespace MoT.N23

open Filter Topology QuantumZipper QuantumZipper.FrozenMart

namespace FarGen

/-! ### Smoothness, generator and derivative along the noise, together

The functions below are exponentials of sums of logarithms of real-linear maps. `GenAt` carries the three facts through sums,
products, exponentials and linear changes of the variable. -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E} {e x : E}

/-- `F` is twice differentiable at `x`, the generator of `F` is `g` there and the derivative along the noise is `n`. -/
structure GenAt (b : E → E) (e : E) (F : E → ℝ) (x : E) (g n : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 F x
  gen_eq : dynkinGen b e F x = g
  noise_eq : fderiv ℝ F x e = n

theorem GenAt.of_line {F : E → ℝ} (hF : ContDiffAt ℝ 2 F x) {D1 D2 : ℝ} {f' : ℝ → ℝ}
    (h1 : HasDerivAt (fun s : ℝ => F (x + s • b x)) D1 0)
    (h2 : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => F (x + s • e)) (f' r) r)
    (h3 : HasDerivAt f' D2 0) : GenAt b e F x (D1 + 1 / 2 * D2) (f' 0) := by
  have hd : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  have h4 : deriv (fun s : ℝ => F (x + s • e)) =ᶠ[𝓝 0] f' := h2.mono fun r hr => hr.deriv
  refine ⟨hF, ?_, ?_⟩
  · unfold dynkinGen
    rw [fderiv_apply_eq_deriv_line hd, h1.deriv, iteratedFDeriv_two_eq_deriv_deriv_line hF, h4.deriv_eq, h3.deriv]
  · rw [fderiv_apply_eq_deriv_line hd]
    exact h4.self_of_nhds

theorem GenAt.congr {F G : E → ℝ} {g n g' n' : ℝ} (h : GenAt b e F x g n) (hFG : G =ᶠ[𝓝 x] F) (hg : g = g') (hn : n = n') :
    GenAt b e G x g' n' := by
  subst hg hn
  refine ⟨h.smooth.congr_of_eventuallyEq hFG, ?_, ?_⟩
  · rw [← h.gen_eq]
    unfold dynkinGen
    rw [Dynkin.iteratedFDeriv_two_vec, Dynkin.iteratedFDeriv_two_vec, hFG.fderiv.fderiv_eq, hFG.fderiv_eq]
  · rw [hFG.fderiv_eq, h.noise_eq]

theorem GenAt.add {F G : E → ℝ} {g n g' n' : ℝ} (hF : GenAt b e F x g n) (hG : GenAt b e G x g' n') :
    GenAt b e (fun y => F y + G y) x (g + g') (n + n') := by
  refine ⟨hF.smooth.add hG.smooth, ?_, ?_⟩
  · rw [← hF.gen_eq, ← hG.gen_eq]
    exact Thm11Add.dynkinGen_add_ad hF.smooth hG.smooth
  · have h := (hF.smooth.differentiableAt (by norm_num)).hasFDerivAt.add
      (hG.smooth.differentiableAt (by norm_num)).hasFDerivAt
    have h' : fderiv ℝ (fun y => F y + G y) x = fderiv ℝ F x + fderiv ℝ G x := h.fderiv
    rw [h', ← hF.noise_eq, ← hG.noise_eq]
    rfl

theorem GenAt.mul {F G : E → ℝ} {g n g' n' : ℝ} (hF : GenAt b e F x g n) (hG : GenAt b e G x g' n') :
    GenAt b e (fun y => F y * G y) x (F x * g' + G x * g + n * n') (F x * n' + G x * n) := by
  refine ⟨hF.smooth.mul hG.smooth, ?_, ?_⟩
  · rw [← hF.gen_eq, ← hG.gen_eq, ← hF.noise_eq, ← hG.noise_eq]
    exact Girsanov.dynkinGen_mul hF.smooth hG.smooth
  · have h := (hF.smooth.differentiableAt (by norm_num)).hasFDerivAt.mul
      (hG.smooth.differentiableAt (by norm_num)).hasFDerivAt
    have h' : fderiv ℝ (fun y => F y * G y) x = F x • fderiv ℝ G x + G x • fderiv ℝ F x := h.fderiv
    rw [h', ← hF.noise_eq, ← hG.noise_eq]
    rfl

theorem genAt_const (c : ℝ) : GenAt b e (fun _ => c) x 0 0 := by
  have h0 : fderiv ℝ (fun _ : E => c) = fun _ => 0 := by
    funext y; exact (hasFDerivAt_const c y).fderiv
  refine ⟨contDiffAt_const, ?_, ?_⟩
  · unfold dynkinGen
    rw [Dynkin.iteratedFDeriv_two_vec, h0, (hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).fderiv]
    simp
  · rw [h0]; rfl

theorem GenAt.const_mul {F : E → ℝ} {g n : ℝ} (c : ℝ) (hF : GenAt b e F x g n) :
    GenAt b e (fun y => c * F y) x (c * g) (c * n) :=
  ((genAt_const c).mul hF).congr EventuallyEq.rfl (by ring) (by ring)

theorem genAt_linear (L : E →L[ℝ] ℝ) : GenAt b e (fun y => L y) x (L (b x)) (L e) := by
  have h0 : fderiv ℝ (fun y : E => L y) = fun _ => L := by
    funext y; exact L.hasFDerivAt.fderiv
  refine ⟨L.contDiff.contDiffAt, ?_, ?_⟩
  · unfold dynkinGen
    rw [Dynkin.iteratedFDeriv_two_vec, h0, (hasFDerivAt_const L x).fderiv]
    simp
  · rw [h0]

theorem GenAt.exp {F : E → ℝ} {g n : ℝ} (hF : GenAt b e F x g n) :
    GenAt b e (fun y => Real.exp (F y)) x (Real.exp (F x) * (g + n ^ 2 / 2)) (Real.exp (F x) * n) := by
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hF.smooth.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hx : ∀ v : E, x + (0 : ℝ) • v = x := fun v => by simp
  have hline : Tendsto (fun r : ℝ => x + r • e) (𝓝 0) (𝓝 x) := by
    have := (hasDerivAt_line x e 0).continuousAt.tendsto
    simpa using this
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (F (x + s • b x))) (Real.exp (F x) * fderiv ℝ F x (b x)) 0 := by
    have := (hd.self_of_nhds.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line x (b x) 0) (hx _).symm).exp
    simpa using this
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => Real.exp (F (x + s • e)))
      (Real.exp (F (x + r • e)) * fderiv ℝ F (x + r • e) e) r := by
    filter_upwards [hline.eventually hd] with r hr
    exact (hr.hasFDerivAt.comp_hasDerivAt_of_eq r (hasDerivAt_line x e r) rfl).exp
  have hDF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    ((hF.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 : HasDerivAt (fun r : ℝ => fderiv ℝ F (x + r • e) e) (fderiv ℝ (fderiv ℝ F) x e e) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hDF.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line x e 0) (hx _).symm)
  have h4 := h2.self_of_nhds.mul h3
  have h5 := GenAt.of_line (b := b) hF.smooth.exp h1 h2 h4
  refine h5.congr EventuallyEq.rfl ?_ ?_
  · have hg := hF.gen_eq
    unfold dynkinGen at hg
    rw [Dynkin.iteratedFDeriv_two_vec] at hg
    simp only [hx]
    rw [← hg, ← hF.noise_eq]
    ring
  · simp only [hx]
    rw [hF.noise_eq]

theorem GenAt.comp_linear {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {b' : E' → E'} {e' x' : E'}
    (L : E' →L[ℝ] E) {G : E → ℝ} {g n : ℝ} (hG : GenAt b e G (L x') g n) (hb : L (b' x') = b (L x')) (he : L e' = e) :
    GenAt b' e' (fun y => G (L y)) x' g n := by
  have hs : ContDiffAt ℝ 2 (fun y => G (L y)) x' := hG.smooth.comp x' L.contDiff.contDiffAt
  have hd := hs.differentiableAt (by norm_num)
  have hdG := hG.smooth.differentiableAt (by norm_num)
  have h1 : ∀ v : E', (fun s : ℝ => G (L (x' + s • v))) = fun s : ℝ => G (L x' + s • L v) := fun v => by
    funext s; rw [map_add, map_smul]
  refine ⟨hs, ?_, ?_⟩
  · rw [← hG.gen_eq]
    unfold dynkinGen
    rw [fderiv_apply_eq_deriv_line hd, iteratedFDeriv_two_eq_deriv_deriv_line hs, fderiv_apply_eq_deriv_line hdG,
      iteratedFDeriv_two_eq_deriv_deriv_line hG.smooth, h1, h1, hb, he]
  · rw [← hG.noise_eq, fderiv_apply_eq_deriv_line hd, fderiv_apply_eq_deriv_line hdG, h1, he]

theorem genAt_log_norm (L : E →L[ℝ] ℂ) (hx : L x ≠ 0) :
    GenAt b e (fun y => Real.log ‖L y‖) x ((L (b x) / L x).re - 1 / 2 * ((L e) ^ 2 / (L x) ^ 2).re) (L e / L x).re := by
  have hs : ContDiffAt ℝ 2 (fun y => Real.log ‖L y‖) x :=
    (L.contDiff.contDiffAt.norm ℝ hx).log (norm_ne_zero_iff.2 hx)
  have hl : ∀ (v : ℂ) (r : ℝ), HasDerivAt (fun s : ℝ => L x + (s : ℂ) * v) v r := fun v r => by
    simpa using (((hasDerivAt_id r).ofReal_comp).mul_const v).const_add (L x)
  have key : ∀ (v : E) (r : ℝ), L x + (r : ℂ) * L v ≠ 0 →
      HasDerivAt (fun s : ℝ => Real.log ‖L (x + s • v)‖) (L v / (L x + (r : ℂ) * L v)).re r := fun v r hr => by
    have h := FwdClock.hasDerivWithinAt_log_norm ((hl (L v) r).hasDerivWithinAt (s := Set.univ)) hr
    rw [hasDerivWithinAt_univ] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [map_add, map_smul, Complex.real_smul]
  have h1 : HasDerivAt (fun s : ℝ => Real.log ‖L (x + s • b x)‖) (L (b x) / L x).re 0 := by
    simpa using key (b x) 0 (by simpa using hx)
  have hne : ∀ᶠ r : ℝ in 𝓝 0, L x + (r : ℂ) * L e ≠ 0 :=
    (hl (L e) 0).continuousAt.eventually_ne (by simpa using hx)
  have h2 := hne.mono fun r hr => key e r hr
  have h3 : HasDerivAt (fun r : ℝ => (L e / (L x + (r : ℂ) * L e)).re) (-((L e) ^ 2 / (L x) ^ 2)).re 0 := by
    have hq := (hasDerivAt_const (0 : ℝ) (L e)).div (hl (L e) 0) (by simpa using hx)
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
    refine h.congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.ofReal_zero, zero_mul, add_zero, zero_sub]
    congr 1
    ring
  refine (GenAt.of_line hs h1 h2 h3).congr EventuallyEq.rfl ?_ ?_
  · rw [Complex.neg_re]; ring
  · simp

end Calculus

/-! ### One point -/

/-- `1/z = c - i s`: the real part `c`. -/
def invC (z : ℂ) : ℝ := z.re / ‖z‖ ^ 2

/-- `1/z = c - i s`: the number `s`. -/
def invS (z : ℂ) : ℝ := z.im / ‖z‖ ^ 2

theorem inv_eq_invC_invS (z : ℂ) : z⁻¹ = ⟨invC z, -invS z⟩ := by
  apply Complex.ext
  · simp [invC, Complex.inv_re, Complex.sq_norm]
  · simp [invS, Complex.inv_im, Complex.sq_norm, neg_div]

theorem ne_zero_of_im {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := fun h => by simp [h] at hz

theorem invC_sq_add {z : ℂ} (hz : z ≠ 0) : invC z ^ 2 + invS z ^ 2 = 1 / ‖z‖ ^ 2 := by
  have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  unfold invC invS
  field_simp
  exact h.symm

theorem sine_pos {z : ℂ} (hz : 0 < z.im) : 0 < sine z := div_pos hz (norm_pos_iff.2 (ne_zero_of_im hz))

variable {κ : ℝ}

theorem genAt_ell (x : ℂ × ℝ) : GenAt farDrift1 (fzNoise κ) (fun y => y.2) x (-4 * invS x.1 ^ 2) 0 := by
  refine (genAt_linear (ContinuousLinearMap.snd ℝ ℂ ℝ)).congr EventuallyEq.rfl ?_ ?_
  · simp only [ContinuousLinearMap.coe_snd', farDrift1, invS]
    ring
  · simp [fzNoise]

theorem genAt_log_im {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    GenAt farDrift1 (fzNoise κ) (fun y => Real.log y.1.im) x (-2 * (invC x.1 ^ 2 + invS x.1 ^ 2)) 0 := by
  set L : ℂ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) with hL
  have hLa : ∀ y, L y = (y.1.im : ℂ) := fun y => rfl
  have h0 : L x ≠ 0 := by rw [hLa]; exact Complex.ofReal_ne_zero.2 hx.ne'
  refine (genAt_log_norm (b := farDrift1) (e := fzNoise κ) L h0).congr ?_ ?_ ?_
  · refine Eventually.of_forall fun y => ?_
    simp only [hLa, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  · have h1 : (2 / x.1).im = -2 * invS x.1 := by
      rw [div_eq_mul_inv, inv_eq_invC_invS]; simp
    have h2 : (fzNoise κ).1.im = 0 := by simp [fzNoise]
    have h3 : (farDrift1 x).1 = 2 / x.1 := rfl
    rw [hLa, hLa, hLa, h2, h3, h1, invC_sq_add (ne_zero_of_im hx), ← Complex.ofReal_div, Complex.ofReal_re]
    have hn : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_im hx)
    have hi := hx.ne'
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Complex.zero_re, invS]
    field_simp
    ring
  · rw [hLa]; simp [fzNoise]

theorem genAt_log_norm1 (hκ : 0 < κ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    GenAt farDrift1 (fzNoise κ) (fun y => Real.log ‖y.1‖) x ((2 - κ / 2) * (invC x.1 ^ 2 - invS x.1 ^ 2))
      (-(Real.sqrt κ * invC x.1)) := by
  have hk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  refine (genAt_log_norm (b := farDrift1) (e := fzNoise κ) (ContinuousLinearMap.fst ℝ ℂ ℝ) (ne_zero_of_im hx)).congr
    EventuallyEq.rfl ?_ ?_
  · have h1 : 2 / x.1 / x.1 = 2 * (x.1⁻¹ * x.1⁻¹) := by ring
    have h2 : (-(Real.sqrt κ : ℂ)) ^ 2 / x.1 ^ 2 = ((Real.sqrt κ ^ 2 : ℝ) : ℂ) * (x.1⁻¹ * x.1⁻¹) := by push_cast; ring
    simp only [ContinuousLinearMap.coe_fst', farDrift1, fzNoise]
    rw [h1, h2, hk, inv_eq_invC_invS, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  · have h1 : -(Real.sqrt κ : ℂ) / x.1 = ((-Real.sqrt κ : ℝ) : ℂ) * x.1⁻¹ := by push_cast; ring
    simp only [ContinuousLinearMap.coe_fst', fzNoise]
    rw [h1, inv_eq_invC_invS, Complex.re_ofReal_mul]
    ring

/-- `log S` of one point. -/
theorem genAt_log_sine (hκ : 0 < κ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    GenAt farDrift1 (fzNoise κ) (fun y => Real.log (sine y.1)) x
      (-2 * (invC x.1 ^ 2 + invS x.1 ^ 2) - (2 - κ / 2) * (invC x.1 ^ 2 - invS x.1 ^ 2)) (Real.sqrt κ * invC x.1) := by
  refine ((genAt_log_im hx).add ((genAt_log_norm1 hκ hx).const_mul (-1))).congr ?_ (by ring) (by ring)
  filter_upwards [isOpen_fzO.mem_nhds hx] with y hy
  have hy' : 0 < y.1.im := hy
  rw [sine, Real.log_div hy'.ne' (norm_ne_zero_iff.2 (ne_zero_of_im hy'))]
  ring

/-- `exp(m ℓ) S^r` of one point. -/
theorem genAt_exp_sine (hκ : 0 < κ) (m r : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    GenAt farDrift1 (fzNoise κ) (fun y => Real.exp (m * y.2) * sine y.1 ^ r) x
      (Real.exp (m * x.2) * sine x.1 ^ r * (m * (-4 * invS x.1 ^ 2) +
        r * (-2 * (invC x.1 ^ 2 + invS x.1 ^ 2) - (2 - κ / 2) * (invC x.1 ^ 2 - invS x.1 ^ 2)) + r ^ 2 * κ * invC x.1 ^ 2 / 2))
      (Real.exp (m * x.2) * sine x.1 ^ r * (r * (Real.sqrt κ * invC x.1))) := by
  have hk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hE : ∀ y : ℂ × ℝ, 0 < y.1.im →
      Real.exp (m * y.2) * sine y.1 ^ r = Real.exp (m * y.2 + r * Real.log (sine y.1)) := fun y hy => by
    rw [Real.rpow_def_of_pos (sine_pos hy), Real.exp_add, mul_comm r]
  refine (((genAt_ell x).const_mul m).add ((genAt_log_sine hκ hx).const_mul r)).exp.congr ?_ ?_ ?_
  · filter_upwards [isOpen_fzO.mem_nhds hx] with y hy
    exact hE y hy
  · rw [← hE x hx, mul_zero, zero_add, mul_pow, mul_pow, hk]
    ring
  · rw [← hE x hx, mul_zero, zero_add]

/-! ### Two points -/

theorem genAt_fst {G : ℂ × ℝ → ℝ} {x : E2} {g n : ℝ} (h : GenAt farDrift1 (fzNoise κ) G x.1 g n) :
    GenAt farDrift (fzNoise2 κ) (fun y : E2 => G y.1) x g n :=
  h.comp_linear (ContinuousLinearMap.fst ℝ (ℂ × ℝ) (ℂ × ℝ)) rfl rfl

theorem genAt_snd {G : ℂ × ℝ → ℝ} {x : E2} {g n : ℝ} (h : GenAt farDrift1 (fzNoise κ) G x.2 g n) :
    GenAt farDrift (fzNoise2 κ) (fun y : E2 => G y.2) x g n :=
  h.comp_linear (ContinuousLinearMap.snd ℝ (ℂ × ℝ) (ℂ × ℝ)) rfl rfl

/-- The linear map `(Z, W) ↦ Z - W`. -/
def subL : E2 →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℝ) (ℂ × ℝ)) -
    (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ (ℂ × ℝ) (ℂ × ℝ))

/-- The linear map `(Z, W) ↦ Z - W̄`. -/
def subConjL : E2 →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℝ) (ℂ × ℝ)) -
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ (ℂ × ℝ) (ℂ × ℝ)))

theorem subL_apply (y : E2) : subL y = y.1.1 - y.2.1 := rfl

theorem subConjL_apply (y : E2) : subConjL y = y.1.1 - conj y.2.1 := rfl

theorem genAt_log_sub {x : E2} (hx : x ∈ fzO2) :
    GenAt farDrift (fzNoise2 κ) (fun y : E2 => Real.log ‖y.1.1 - y.2.1‖) x
      (-2 * (invC x.1.1 * invC x.2.1 - invS x.1.1 * invS x.2.1)) 0 := by
  have hz := ne_zero_of_im hx.1
  have hw := ne_zero_of_im hx.2.1
  have hs : x.1.1 - x.2.1 ≠ 0 := sub_ne_zero.2 hx.2.2
  have hn : subL (fzNoise2 κ) = 0 := by rw [subL_apply]; simp [fzNoise2]
  refine (genAt_log_norm (b := farDrift) (e := fzNoise2 κ) subL (by rwa [subL_apply])).congr EventuallyEq.rfl ?_ ?_
  · have h1 : subL (farDrift x) / subL x = ((-2 : ℝ) : ℂ) * (x.1.1⁻¹ * x.2.1⁻¹) := by
      rw [subL_apply, subL_apply]
      simp only [farDrift, farDrift1]
      push_cast
      field_simp
      ring
    rw [h1, hn, inv_eq_invC_invS, inv_eq_invC_invS, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Complex.zero_re]
    ring
  · rw [hn]; simp

theorem genAt_log_sub_conj {x : E2} (hx : x ∈ fzO2) :
    GenAt farDrift (fzNoise2 κ) (fun y : E2 => Real.log ‖y.1.1 - conj y.2.1‖) x
      (-2 * (invC x.1.1 * invC x.2.1 + invS x.1.1 * invS x.2.1)) 0 := by
  have hz := ne_zero_of_im hx.1
  have hw := ne_zero_of_im hx.2.1
  have hw' : conj x.2.1 ≠ 0 := (map_ne_zero _).2 hw
  have hs : x.1.1 - conj x.2.1 ≠ 0 := ne_zero_sub_conj hx.1 hx.2.1
  have hn : subConjL (fzNoise2 κ) = 0 := by rw [subConjL_apply]; simp [fzNoise2, fzNoise]
  refine (genAt_log_norm (b := farDrift) (e := fzNoise2 κ) subConjL (by rwa [subConjL_apply])).congr EventuallyEq.rfl ?_ ?_
  · have h1 : subConjL (farDrift x) / subConjL x = ((-2 : ℝ) : ℂ) * (x.1.1⁻¹ * conj (x.2.1⁻¹)) := by
      rw [subConjL_apply, subConjL_apply]
      simp only [farDrift, farDrift1, map_div₀, map_inv₀, map_ofNat]
      push_cast
      field_simp
      ring
    rw [h1, hn, inv_eq_invC_invS, inv_eq_invC_invS, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, Complex.zero_re]
    ring
  · rw [hn]; simp

theorem pairR_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hzw : z ≠ w) : 0 < pairR z w :=
  div_pos (mul_pos hz hw) (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hzw)) (norm_pos_iff.2 (ne_zero_sub_conj hz hw)))

theorem genAt_log_pairR {x : E2} (hx : x ∈ fzO2) :
    GenAt farDrift (fzNoise2 κ) (fun y : E2 => Real.log (pairR y.1.1 y.2.1)) x
      (-2 * (invC x.1.1 ^ 2 + invS x.1.1 ^ 2) - 2 * (invC x.2.1 ^ 2 + invS x.2.1 ^ 2) + 4 * (invC x.1.1 * invC x.2.1)) 0 := by
  refine ((((genAt_fst (genAt_log_im hx.1)).add (genAt_snd (genAt_log_im hx.2.1))).add
    ((genAt_log_sub hx).const_mul (-1))).add ((genAt_log_sub_conj hx).const_mul (-1))).congr ?_ (by ring) (by ring)
  filter_upwards [isOpen_fzO2.mem_nhds hx] with y hy
  have h1 := hy.1.ne'
  have h2 := hy.2.1.ne'
  have h3 : ‖y.1.1 - y.2.1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy.2.2)
  have h4 : ‖y.1.1 - conj y.2.1‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_sub_conj hy.1 hy.2.1)
  rw [pairR, Real.log_div (mul_ne_zero h1 h2) (mul_ne_zero h3 h4), Real.log_mul h1 h2, Real.log_mul h3 h4]
  ring

theorem exp_farPair_eq (η : ℝ) {y : E2} (hy : y ∈ fzO2) :
    Real.exp (-(1 - κ / 8 - η) * (y.1.2 + y.2.2)) * farPair κ y.1.1 y.2.1 =
      Real.exp (((-(1 - κ / 8 - η) * y.1.2 + (8 / κ - 1) / 2 * Real.log (sine y.1.1)) +
        (-(1 - κ / 8 - η) * y.2.2 + (8 / κ - 1) / 2 * Real.log (sine y.2.1))) +
          (1 - κ / 8) * Real.log (pairR y.1.1 y.2.1)) := by
  have h1 := sine_pos hy.1
  have h2 := sine_pos hy.2.1
  rw [farPair, Real.rpow_def_of_pos (mul_pos h1 h2), Real.rpow_def_of_pos (pairR_pos hy.1 hy.2.1 hy.2.2),
    Real.log_mul h1.ne' h2.ne', ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem genAt_farPair (hκ : 0 < κ) (η : ℝ) {x : E2} (hx : x ∈ fzO2) :
    GenAt farDrift (fzNoise2 κ)
      (fun y : E2 => Real.exp (-(1 - κ / 8 - η) * (y.1.2 + y.2.2)) * farPair κ y.1.1 y.2.1) x
      ((-4 * η * (invS x.1.1 ^ 2 + invS x.2.1 ^ 2) -
          (κ * (8 / κ - 1) ^ 2 / 8 + 2 * (1 - κ / 8)) * (invC x.1.1 - invC x.2.1) ^ 2) *
        (Real.exp (-(1 - κ / 8 - η) * (x.1.2 + x.2.2)) * farPair κ x.1.1 x.2.1))
      (Real.exp (-(1 - κ / 8 - η) * (x.1.2 + x.2.2)) * farPair κ x.1.1 x.2.1 *
        ((8 / κ - 1) / 2 * (Real.sqrt κ * (invC x.1.1 + invC x.2.1)))) := by
  have hk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have h1 := genAt_fst (((genAt_ell (κ := κ) x.1).const_mul (-(1 - κ / 8 - η))).add
    ((genAt_log_sine hκ hx.1).const_mul ((8 / κ - 1) / 2)))
  have h2 := genAt_snd (((genAt_ell (κ := κ) x.2).const_mul (-(1 - κ / 8 - η))).add
    ((genAt_log_sine hκ hx.2.1).const_mul ((8 / κ - 1) / 2)))
  refine ((h1.add h2).add ((genAt_log_pairR hx).const_mul (1 - κ / 8))).exp.congr ?_ ?_ ?_
  · filter_upwards [isOpen_fzO2.mem_nhds hx] with y hy
    exact exp_farPair_eq η hy
  · rw [← exp_farPair_eq η hx]
    have h3 : (-(1 - κ / 8 - η) * 0 + (8 / κ - 1) / 2 * (Real.sqrt κ * invC x.1.1) +
        (-(1 - κ / 8 - η) * 0 + (8 / κ - 1) / 2 * (Real.sqrt κ * invC x.2.1)) + (1 - κ / 8) * 0) ^ 2 =
        κ * ((8 / κ - 1) / 2 * (invC x.1.1 + invC x.2.1)) ^ 2 := by
      calc _ = Real.sqrt κ ^ 2 * ((8 / κ - 1) / 2 * (invC x.1.1 + invC x.2.1)) ^ 2 := by ring
        _ = _ := by rw [hk]
    rw [h3, mul_comm]
    congr 1
    field_simp
    ring
  · rw [← exp_farPair_eq η hx]
    ring

end FarGen

open FarGen

/-! ### The four statements -/

/-- **One point.** For every real `r`, the generator on `exp(-(λ-η)ℓ) S^r`. For `r = 0` it is `4(λ-η) S²/|z|²` times the function. -/
theorem gen_sine_rpow {κ : ℝ} (hκ : 0 < κ) (η r : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    dynkinGen farDrift1 (fzNoise κ) (fun y => Real.exp (-(1 - κ / 8 - η) * y.2) * sine y.1 ^ r) x =
      Real.exp (-(1 - κ / 8 - η) * x.2) * (sine x.1 ^ 2 / ‖x.1‖ ^ 2) *
        (κ / 2 * (8 / κ - 1 - r) * (-r * sine x.1 ^ (r - 2) + (r + 1) * sine x.1 ^ r) - 4 * η * sine x.1 ^ r) := by
  have hS := sine_pos hx
  have hn : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_im hx)
  have hs : sine x.1 ^ 2 / ‖x.1‖ ^ 2 = invS x.1 ^ 2 := by unfold sine invS; field_simp
  have hc : invS x.1 ^ 2 / sine x.1 ^ 2 = invC x.1 ^ 2 + invS x.1 ^ 2 := by
    rw [invC_sq_add (ne_zero_of_im hx), ← hs]; field_simp
  have hp : sine x.1 ^ (r - 2) = sine x.1 ^ r / sine x.1 ^ 2 := by
    rw [Real.rpow_sub hS, Real.rpow_two]
  rw [(genAt_exp_sine hκ (-(1 - κ / 8 - η)) r hx).gen_eq, hs, hp]
  have h1 : invS x.1 ^ 2 * (κ / 2 * (8 / κ - 1 - r) * (-r * (sine x.1 ^ r / sine x.1 ^ 2) + (r + 1) * sine x.1 ^ r) -
      4 * η * sine x.1 ^ r) = sine x.1 ^ r * (κ / 2 * (8 / κ - 1 - r) * (-r * (invS x.1 ^ 2 / sine x.1 ^ 2) +
        (r + 1) * invS x.1 ^ 2) - 4 * η * invS x.1 ^ 2) := by ring
  rw [mul_assoc, mul_assoc (Real.exp _) (invS x.1 ^ 2), h1, hc]
  congr 2
  field_simp
  ring

/-- The derivative of `S` in the direction of the noise. -/
theorem noise_sine (κ : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    fderiv ℝ (fun y : ℂ × ℝ => sine y.1) x (fzNoise κ) = Real.sqrt κ * (x.1.re * x.1.im / ‖x.1‖ ^ 3) := by
  rcases le_or_gt κ 0 with hk | hk
  · have h0 : Real.sqrt κ = 0 := Real.sqrt_eq_zero_of_nonpos hk
    have h1 : fzNoise κ = 0 := by simp [fzNoise, h0]
    rw [h1, map_zero, h0, zero_mul]
  · have h := (genAt_exp_sine hk 0 1 hx).congr (G := fun y : ℂ × ℝ => sine y.1)
      (Eventually.of_forall fun y => by simp) rfl rfl
    rw [h.noise_eq]
    simp only [zero_mul, Real.exp_zero, Real.rpow_one, one_mul, invC, sine]
    ring

/-- **The product rule** for a function of the first point times a function of the second: both points have the same noise. -/
theorem gen_mul (κ : ℝ) {G K : ℂ × ℝ → ℝ} {x : E2} (hG : ContDiffAt ℝ 2 G x.1) (hK : ContDiffAt ℝ 2 K x.2) :
    dynkinGen farDrift (fzNoise2 κ) (fun y : E2 => G y.1 * K y.2) x =
      dynkinGen farDrift1 (fzNoise κ) G x.1 * K x.2 + G x.1 * dynkinGen farDrift1 (fzNoise κ) K x.2 +
        fderiv ℝ G x.1 (fzNoise κ) * fderiv ℝ K x.2 (fzNoise κ) := by
  have h1 : GenAt farDrift1 (fzNoise κ) G x.1 _ _ := ⟨hG, rfl, rfl⟩
  have h2 : GenAt farDrift1 (fzNoise κ) K x.2 _ _ := ⟨hK, rfl, rfl⟩
  rw [((genAt_fst h1).mul (genAt_snd h2)).gen_eq]
  ring

/-- **Two points.** The generator on `exp(-(λ-η)(ℓ_z+ℓ_w)) (S_z S_w)^{a/2} R^λ` is this function times
`-4η (s_z² + s_w²) - (κa²/8 + 2λ) (c_z - c_w)²`, where `1/Z = c_z - i s_z` and `1/W = c_w - i s_w`. -/
theorem gen_farPair {κ : ℝ} (hκ : 0 < κ) (η : ℝ) {x : E2} (hx : x ∈ fzO2) :
    dynkinGen farDrift (fzNoise2 κ)
        (fun y : E2 => Real.exp (-(1 - κ / 8 - η) * (y.1.2 + y.2.2)) * farPair κ y.1.1 y.2.1) x =
      (-4 * η * ((x.1.1.im / ‖x.1.1‖ ^ 2) ^ 2 + (x.2.1.im / ‖x.2.1‖ ^ 2) ^ 2) -
          (κ * (8 / κ - 1) ^ 2 / 8 + 2 * (1 - κ / 8)) * (x.1.1.re / ‖x.1.1‖ ^ 2 - x.2.1.re / ‖x.2.1‖ ^ 2) ^ 2) *
        (Real.exp (-(1 - κ / 8 - η) * (x.1.2 + x.2.2)) * farPair κ x.1.1 x.2.1) := by
  exact (genAt_farPair hκ η hx).gen_eq

end MoT.N23
