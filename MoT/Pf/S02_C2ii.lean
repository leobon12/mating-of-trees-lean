import MoT.LevConeDef
import MoT.Pf.S02_Dynkin

/-!
# Section 2, C2 (ii): the killed motion on the test functions

`u_{ν,d}(t,x) = (1+dt)^{-1-ν} r^ν sin νφ e^{-d r²/(2(1+dt))}` solves `∂_t u = ½Δu` in the sector, vanishes on its sides when
`ν = jπ/θ`, and `E_x[u(0,B_t); t < τ] = u(t,x)` by Dynkin's formula with time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace InteractingSLE
open scoped NNReal ENNReal Real Laplacian Manifold

namespace MoT.Pf.S02_C2ii

open MoT.Lev MoT.Pf.S02_Dynkin

/-- `u_{ν,d}(t,x) = (1+dt)^{-1-ν} r^ν sin νφ e^{-d r²/(2(1+dt))}`; at `t = 0` it is the test function `g`. -/
def testFn (ν d t : ℝ) (x : ℂ) : ℝ :=
  (1 + d * t) ^ (-1 - ν) * ‖x‖ ^ ν * Real.sin (ν * x.arg) * Real.exp (-d * ‖x‖ ^ 2 / (2 * (1 + d * t)))

theorem testFn_eq (ν d t : ℝ) (x : ℂ) : testFn ν d t x =
    (1 + d * t) ^ (-1 - ν) * ((x ^ (ν : ℂ)).im * Real.exp (-(d / (2 * (1 + d * t))) * ‖x‖ ^ 2)) := by
  have e : -d * ‖x‖ ^ 2 / (2 * (1 + d * t)) = -(d / (2 * (1 + d * t))) * ‖x‖ ^ 2 := by ring
  rw [testFn, Complex.cpow_ofReal_im, mul_comm x.arg, e]
  ring

/-! ### The sector -/

theorem arg_mem_of_sector {θ : ℝ} {z : ℂ} (hz : z ∈ sector θ) : 0 < z.arg ∧ z.arg < θ := hz

theorem im_pos_of_sector {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {z : ℂ} (hz : z ∈ sector θ) : 0 < z.im := by
  obtain ⟨h1, h2⟩ := arg_mem_of_sector hz
  have h0 : z ≠ 0 := fun h => by simp [h] at h1
  have hs : 0 < Real.sin z.arg := Real.sin_pos_of_pos_of_lt_pi h1 (h2.trans hθ.2)
  rw [Complex.sin_arg] at hs
  exact (div_pos_iff_of_pos_right (norm_pos_iff.2 h0)).1 hs

theorem isOpen_sector {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : IsOpen (sector θ) := by
  have e : sector θ = {z : ℂ | 0 < z.im} ∩ Complex.arg ⁻¹' Ioo 0 θ := by
    ext z
    exact ⟨fun hz => ⟨im_pos_of_sector hθ hz, hz⟩, fun hz => hz.2⟩
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) (isOpen_lt continuous_const Complex.continuous_im) isOpen_Ioo
  exact (Complex.continuousAt_arg (Or.inr (ne_of_gt hz))).continuousWithinAt

theorem closure_sector {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {z : ℂ} (hz : z ∈ closure (sector θ)) :
    0 ≤ z.im ∧ ‖z‖ * Real.cos θ ≤ z.re := by
  have hsub : sector θ ⊆ {w : ℂ | 0 ≤ w.im} ∩ {w : ℂ | ‖w‖ * Real.cos θ ≤ w.re} := by
    intro w hw
    obtain ⟨h1, h2⟩ := arg_mem_of_sector hw
    refine ⟨(im_pos_of_sector hθ hw).le, ?_⟩
    have hc : Real.cos θ ≤ Real.cos w.arg :=
      Real.cos_le_cos_of_nonneg_of_le_pi h1.le hθ.2.le h2.le
    calc ‖w‖ * Real.cos θ ≤ ‖w‖ * Real.cos w.arg := mul_le_mul_of_nonneg_left hc (norm_nonneg w)
      _ = w.re := Complex.norm_mul_cos_arg w
  exact closure_minimal hsub ((isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le (continuous_norm.mul continuous_const) Complex.continuous_re)) hz

/-- The closed sector misses the negative axis. -/
theorem re_nonneg_or_im_ne {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {z : ℂ} (hz : z ∈ closure (sector θ)) : 0 ≤ z.re ∨ z.im ≠ 0 := by
  by_contra h
  rw [not_or, not_le, not_not] at h
  obtain ⟨hre, him⟩ := h
  have h2 := (closure_sector hθ hz).2
  have hn : ‖z‖ = -z.re := by
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    conv_lhs => rw [e]
    rw [Complex.norm_real, Real.norm_of_nonpos hre.le]
  have hc : -1 < Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
    rwa [Real.cos_pi] at this
  rw [hn] at h2
  nlinarith [mul_pos (neg_pos.2 hre) (show 0 < Real.cos θ + 1 by linarith)]

/-- A boundary point is the vertex or has argument `0` or `θ`. -/
theorem of_frontier_sector {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {z : ℂ} (hz : z ∈ frontier (sector θ)) :
    z = 0 ∨ z.arg = 0 ∨ z.arg = θ := by
  rw [(isOpen_sector hθ).frontier_eq] at hz
  obtain ⟨hcl, hn⟩ := hz
  rcases eq_or_ne z 0 with h0 | h0
  · exact Or.inl h0
  obtain ⟨him, hre⟩ := closure_sector hθ hcl
  have ha : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 him
  rcases ha.eq_or_lt with ha0 | ha0
  · exact Or.inr (Or.inl ha0.symm)
  refine Or.inr (Or.inr (le_antisymm ?_ (not_lt.1 fun h => hn ⟨ha0, h⟩)))
  have hc : Real.cos θ ≤ Real.cos z.arg := by
    rw [← Complex.norm_mul_cos_arg z] at hre
    exact le_of_mul_le_mul_left hre (norm_pos_iff.2 h0)
  by_contra h
  exact absurd hc (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (Complex.arg_le_pi z) (not_le.1 h)))

/-! ### The heat equation -/

theorem nu_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {j : ℕ} (hj : 1 ≤ j) : 0 < (j : ℝ) * (π / θ) :=
  mul_pos (by exact_mod_cast hj) (div_pos Real.pi_pos hθ.1)

theorem testFn_frontier {θ d : ℝ} (hθ : θ ∈ Ioo 0 π) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) {x : ℂ} (hx : x ∈ frontier (sector θ)) :
    testFn (j * (π / θ)) d t x = 0 := by
  unfold testFn
  rcases of_frontier_sector hθ hx with h | h | h
  · rw [h, norm_zero, Real.zero_rpow (nu_pos hθ hj).ne']
    ring
  · rw [h, mul_zero, Real.sin_zero]
    ring
  · have e : (j : ℝ) * (π / θ) * θ = j * π := by
      have := hθ.1.ne'
      field_simp
    rw [h, e, Real.sin_nat_mul_pi]
    ring

theorem iteratedFDeriv_two_line {u : ℂ → ℝ} {x e : ℂ} (hu : ContDiffAt ℝ 2 u x) {g1 : ℝ → ℝ} {g2 : ℝ}
    (h1 : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun r : ℝ => u (x + r • e)) (g1 s) s) (h2 : HasDerivAt g1 g2 0) :
    iteratedFDeriv ℝ 2 u x ![e, e] = g2 := by
  have hl : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  have hc : Tendsto (fun r : ℝ => x + r • e) (𝓝 0) (𝓝 x) := by
    simpa using (hl 0).continuousAt.tendsto
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have e1 : g1 =ᶠ[𝓝 0] fun s => fderiv ℝ u (x + s • e) e := by
    filter_upwards [h1, hc.eventually hd] with s hs hs'
    exact hs.unique (hs'.hasFDerivAt.comp_hasDerivAt s (hl s))
  have hf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • e) e) (fderiv ℝ (fderiv ℝ u) x e e) 0 := by
    have hf' : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) (x + (0 : ℝ) • e) := by
      simpa using hf.hasFDerivAt
    have hc1 : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • e)) (fderiv ℝ (fderiv ℝ u) x e) 0 :=
      hf'.comp_hasDerivAt (0 : ℝ) (hl 0)
    refine (hc1.clm_apply (hasDerivAt_const (0 : ℝ) e)).congr_deriv ?_
    rw [map_zero, add_zero]
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (h3.congr_of_eventuallyEq e1).unique h2

theorem contDiffAt_cpow_im (c : ℂ) {x : ℂ} (hx : x ∈ Complex.slitPlane) {n : ℕ} :
    ContDiffAt ℝ n (fun z : ℂ => (z ^ c).im) x := by
  have h : AnalyticAt ℂ (fun z : ℂ => z ^ c) x := analyticAt_id.cpow analyticAt_const hx
  exact Complex.imCLM.contDiff.contDiffAt.comp x (h.restrictScalars (𝕜 := ℝ)).contDiffAt

/-- The second derivative of `A · Im z^ν · e^{-c|z|²}` in the direction `e`. -/
theorem second_line (A c ν : ℝ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (e : ℂ) :
    iteratedFDeriv ℝ 2 (fun z : ℂ => A * ((z ^ (ν : ℂ)).im * Real.exp (-c * ‖z‖ ^ 2))) x ![e, e] =
      A * ((ν * ((ν - 1) * x ^ ((ν : ℂ) - 1 - 1) * e) * e).im * Real.exp (-c * ‖x‖ ^ 2) +
        2 * ((ν * x ^ ((ν : ℂ) - 1) * e).im * (Real.exp (-c * ‖x‖ ^ 2) * (-c * (2 * inner ℝ x e)))) +
        (x ^ (ν : ℂ)).im * (Real.exp (-c * ‖x‖ ^ 2) * ((c * (2 * inner ℝ x e)) ^ 2 - c * (2 * ‖e‖ ^ 2)))) := by
  have hl : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  have hc : Tendsto (fun r : ℝ => x + r • e) (𝓝 0) (𝓝 x) := by
    simpa using (hl 0).continuousAt.tendsto
  have hslit : ∀ᶠ s : ℝ in 𝓝 0, x + s • e ∈ Complex.slitPlane :=
    hc.eventually (Complex.isOpen_slitPlane.mem_nhds hx)
  have hpow : ∀ (a : ℂ) (s : ℝ), x + s • e ∈ Complex.slitPlane →
      HasDerivAt (fun r : ℝ => (x + r • e) ^ a) (e * (a * (x + s • e) ^ (a - 1))) s := fun a s hs => by
    have h := (Complex.hasStrictDerivAt_cpow_const (c := a) hs).hasDerivAt
    exact h.scomp s (hl s)
  have him : ∀ {f : ℝ → ℂ} {f' : ℂ} {s : ℝ}, HasDerivAt f f' s → HasDerivAt (fun r => (f r).im) f'.im s :=
    fun h => Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h
  have hN : ∀ s : ℝ, ‖x + s • e‖ ^ 2 = ‖x‖ ^ 2 + 2 * (s * inner ℝ x e) + s ^ 2 * ‖e‖ ^ 2 := fun s => by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hNd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => ‖x + r • e‖ ^ 2) (2 * inner ℝ x e + 2 * s * ‖e‖ ^ 2) s := fun s => by
    have h := ((((hasDerivAt_id s).mul_const (inner ℝ x e)).const_mul 2).const_add (‖x‖ ^ 2)).add
      (((hasDerivAt_id s).pow 2).mul_const (‖e‖ ^ 2))
    rw [show (fun r : ℝ => ‖x + r • e‖ ^ 2) = fun r : ℝ => ‖x‖ ^ 2 + 2 * (r * inner ℝ x e) + r ^ 2 * ‖e‖ ^ 2 from funext hN]
    refine h.congr_deriv ?_
    simp
  have hQ : ∀ s : ℝ, HasDerivAt (fun r : ℝ => Real.exp (-c * ‖x + r • e‖ ^ 2))
      (Real.exp (-c * ‖x + s • e‖ ^ 2) * (-c * (2 * inner ℝ x e + 2 * s * ‖e‖ ^ 2))) s := fun s =>
    ((hNd s).const_mul (-c)).exp
  have hu : ContDiffAt ℝ 2 (fun z : ℂ => A * ((z ^ (ν : ℂ)).im * Real.exp (-c * ‖z‖ ^ 2))) x := by
    refine contDiffAt_const.mul ((contDiffAt_cpow_im _ hx).mul ?_)
    exact (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt).exp
  refine iteratedFDeriv_two_line hu
    (g1 := fun s => A * ((e * ((ν : ℂ) * (x + s • e) ^ ((ν : ℂ) - 1))).im * Real.exp (-c * ‖x + s • e‖ ^ 2) +
      ((x + s • e) ^ (ν : ℂ)).im *
        (Real.exp (-c * ‖x + s • e‖ ^ 2) * (-c * (2 * inner ℝ x e + 2 * s * ‖e‖ ^ 2))))) ?_ ?_
  · filter_upwards [hslit] with s hs
    exact ((him (hpow _ s hs)).mul (hQ s)).const_mul A
  · have h0 : x + (0 : ℝ) • e ∈ Complex.slitPlane := by simpa using hx
    have hH1 := him (((hpow ((ν : ℂ) - 1) 0 h0).const_mul (ν : ℂ)).const_mul e)
    have hH0 := him (hpow (ν : ℂ) 0 h0)
    have hlin : HasDerivAt (fun s : ℝ => -c * (2 * inner ℝ x e + 2 * s * ‖e‖ ^ 2)) (-c * (2 * ‖e‖ ^ 2)) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (‖e‖ ^ 2)).const_add (2 * inner ℝ x e)).const_mul (-c)
      refine this.congr_deriv ?_
      ring
    refine (((hH1.mul (hQ 0)).add (hH0.mul ((hQ 0).mul hlin))).const_mul A).congr_deriv ?_
    simp only [Pi.mul_apply, zero_smul, add_zero, mul_zero, zero_mul]
    have e1 : e * ((ν : ℂ) * (e * (((ν : ℂ) - 1) * x ^ ((ν : ℂ) - 1 - 1)))) =
        ν * ((ν - 1) * x ^ ((ν : ℂ) - 1 - 1) * e) * e := by ring
    have e2 : e * ((ν : ℂ) * x ^ ((ν : ℂ) - 1)) = ν * x ^ ((ν : ℂ) - 1) * e := by ring
    rw [e1, e2]
    ring

theorem laplacian_gauss (A c ν : ℝ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    Δ (fun z : ℂ => A * ((z ^ (ν : ℂ)).im * Real.exp (-c * ‖z‖ ^ 2))) x =
      A * ((x ^ (ν : ℂ)).im * Real.exp (-c * ‖x‖ ^ 2)) * (-4 * c * (ν + 1) + 4 * c ^ 2 * ‖x‖ ^ 2) := by
  have h0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have hw : x ^ (ν : ℂ) = x ^ ((ν : ℂ) - 1) * x := by
    conv_rhs => arg 2; rw [← Complex.cpow_one x]
    rw [← Complex.cpow_add _ _ h0, sub_add_cancel]
  have hi1 : inner ℝ x (1 : ℂ) = x.re := by simp [Complex.inner]
  have hi2 : inner ℝ x Complex.I = x.im := by simp [Complex.inner]
  have hn : ‖x‖ ^ 2 = x.re * x.re + x.im * x.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [second_line A c ν hx 1, second_line A c ν hx Complex.I, hi1, hi2, norm_one, Complex.norm_I]
  have e1 : ((ν : ℂ) * (((ν : ℂ) - 1) * x ^ ((ν : ℂ) - 1 - 1) * Complex.I) * Complex.I) =
      -((ν : ℂ) * (((ν : ℂ) - 1) * x ^ ((ν : ℂ) - 1 - 1) * 1) * 1) := by
    linear_combination ((ν : ℂ) * ((ν : ℂ) - 1) * x ^ ((ν : ℂ) - 1 - 1)) * Complex.I_mul_I
  rw [e1, Complex.neg_im, hw, hn]
  simp only [mul_one, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero]
  ring

theorem hasDerivAt_testFn (ν d : ℝ) (x : ℂ) {t : ℝ} (ht : 0 < 1 + d * t) :
    HasDerivAt (fun s => testFn ν d s x)
      (testFn ν d t x * (d * (-1 - ν) / (1 + d * t) + d ^ 2 * ‖x‖ ^ 2 / (2 * (1 + d * t) ^ 2))) t := by
  have ha : HasDerivAt (fun s : ℝ => 1 + d * s) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add 1
  have hA := ha.rpow_const (p := -1 - ν) (Or.inl ht.ne')
  have h2 : 2 * (1 + d * t) ≠ 0 := by positivity
  have hE := ((hasDerivAt_const t (-d * ‖x‖ ^ 2)).div (ha.const_mul 2) h2).exp
  have h := ((hA.mul_const (‖x‖ ^ ν)).mul_const (Real.sin (ν * x.arg))).mul hE
  refine h.congr_deriv ?_
  have := ht.ne'
  simp only [testFn, Pi.div_apply]
  rw [Real.rpow_sub_one ht.ne']
  field_simp
  ring

/-- `∂_t u = ½Δu` in `G` and `u = 0` on `∂G` when `ν = jp`. -/
theorem testFn_heat {θ d : ℝ} (hθ : θ ∈ Ioo 0 π) (hd : 0 ≤ d) (j : ℕ) (hj : 1 ≤ j) :
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ sector θ, deriv (fun s => testFn (j * (π / θ)) d s x) t =
        (1 / 2) * Δ (testFn (j * (π / θ)) d t) x) ∧
      ∀ t : ℝ, ∀ x ∈ frontier (sector θ), testFn (j * (π / θ)) d t x = 0 := by
  refine ⟨fun t ht x hx => ?_, fun t x hx => testFn_frontier hθ hj t hx⟩
  have ha : 0 < 1 + d * t := by positivity
  have hs : x ∈ Complex.slitPlane := Or.inr (im_pos_of_sector hθ hx).ne'
  have e : testFn (j * (π / θ)) d t = fun z : ℂ => (1 + d * t) ^ (-1 - (j : ℝ) * (π / θ)) *
      ((z ^ (((j : ℝ) * (π / θ) : ℝ) : ℂ)).im * Real.exp (-(d / (2 * (1 + d * t))) * ‖z‖ ^ 2)) :=
    funext fun z => testFn_eq _ _ _ _
  rw [(hasDerivAt_testFn _ d x ha).deriv, e, laplacian_gauss _ _ _ hs]
  dsimp only
  have := ha.ne'
  field_simp
  ring

/-! ### The killed motion -/

theorem abs_testFn_le {ν d t : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (ht : 0 ≤ t) (x : ℂ) :
    |testFn ν d t x| ≤ 1 * (1 + ‖x‖) ^ ⌈ν⌉₊ := by
  have ha : 1 ≤ 1 + d * t := le_add_of_nonneg_right (mul_nonneg hd ht)
  have hA : (1 + d * t) ^ (-1 - ν) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)
  have hA0 : 0 ≤ (1 + d * t) ^ (-1 - ν) := Real.rpow_nonneg (by linarith) _
  have hH : |(x ^ (ν : ℂ)).im| ≤ (1 + ‖x‖) ^ ⌈ν⌉₊ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [Complex.norm_cpow_real]
    refine (Real.rpow_le_rpow (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) hν.le).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg x)) (Nat.le_ceil ν)
  have hE : Real.exp (-(d / (2 * (1 + d * t))) * ‖x‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg (div_nonneg hd (by linarith)) (sq_nonneg _)
  rw [testFn_eq, abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg (Real.exp_pos _).le, one_mul]
  calc (1 + d * t) ^ (-1 - ν) * (|(x ^ (ν : ℂ)).im| * Real.exp (-(d / (2 * (1 + d * t))) * ‖x‖ ^ 2))
      ≤ 1 * ((1 + ‖x‖) ^ ⌈ν⌉₊ * 1) := by
        refine mul_le_mul hA (mul_le_mul hH hE (Real.exp_pos _).le (by positivity)) ?_ zero_le_one
        exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    _ = (1 + ‖x‖) ^ ⌈ν⌉₊ := by ring

/-- C2(ii): `E_x[g(B_t); t < τ] = u(t,x)`. -/
theorem integral_testFn_killed {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {θ d : ℝ} (hθ : θ ∈ Ioo 0 π) (hd : 0 ≤ d) (j : ℕ) (hj : 1 ≤ j)
    {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ} (hx : ∀ ω, B 0 ω = x) (hxG : x ∈ sector θ) (t : ℝ≥0) :
    ∫ ω in {ω | (t : ℝ≥0∞) < exitTime (sector θ) (B · ω)}, testFn (j * (π / θ)) d 0 (B t ω) ∂P =
      testFn (j * (π / θ)) d t x := by
  set ν : ℝ := j * (π / θ) with hνdef
  have hν : 0 < ν := nu_pos hθ hj
  set v : ℝ × ℂ → ℝ := fun p => testFn ν d ((t : ℝ) - p.1) p.2 with hvdef
  have hform : v = fun p : ℝ × ℂ => (1 + d * ((t : ℝ) - p.1)) ^ (-1 - ν) *
      ((p.2 ^ (ν : ℂ)).im * Real.exp (-(d / (2 * (1 + d * ((t : ℝ) - p.1)))) * ‖p.2‖ ^ 2)) :=
    funext fun p => testFn_eq _ _ _ _
  have ha : ∀ s ≤ (t : ℝ), 1 ≤ 1 + d * ((t : ℝ) - s) := fun s hs =>
    le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.2 hs))
  have hbase : Continuous fun p : ℝ × ℂ => 1 + d * ((t : ℝ) - p.1) := by fun_prop
  have hcont : ContinuousOn v (Icc 0 (t : ℝ) ×ˢ closure (sector θ)) := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : (1 + d * ((t : ℝ) - p.1)) ≠ 0 := (zero_lt_one.trans_le (ha _ hp.1.2)).ne'
    have h2 : 2 * (1 + d * ((t : ℝ) - p.1)) ≠ 0 := mul_ne_zero two_ne_zero h1
    have hc : ContinuousAt (fun p : ℝ × ℂ => p.2 ^ (ν : ℂ)) p :=
      (Complex.continuousAt_cpow_const_of_re_pos (re_nonneg_or_im_ne hθ hp.2) (by simpa using hν)).comp continuousAt_snd
    rw [hform]
    refine (hbase.continuousAt.rpow_const (Or.inl h1)).mul
      ((Complex.continuous_im.continuousAt.comp hc).mul (Real.continuous_exp.continuousAt.comp ?_))
    exact ((continuousAt_const.div (continuousAt_const.mul hbase.continuousAt) h2).neg).mul (by fun_prop)
  have hgrow : ∀ s ∈ Icc 0 (t : ℝ), ∀ z ∈ closure (sector θ), |v (s, z)| ≤ 1 * (1 + ‖z‖) ^ ⌈ν⌉₊ := fun s hs z _ =>
    abs_testFn_le hν hd (sub_nonneg.2 hs.2) z
  have hsmooth : ContDiffOn ℝ 3 v (Ioo 0 (t : ℝ) ×ˢ sector θ) := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : (1 + d * ((t : ℝ) - p.1)) ≠ 0 := (zero_lt_one.trans_le (ha _ hp.1.2.le)).ne'
    have h2 : 2 * (1 + d * ((t : ℝ) - p.1)) ≠ 0 := mul_ne_zero two_ne_zero h1
    have hb : ContDiffAt ℝ 3 (fun p : ℝ × ℂ => 1 + d * ((t : ℝ) - p.1)) p :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst))
    have hc : ContDiffAt ℝ 3 (fun p : ℝ × ℂ => (p.2 ^ (ν : ℂ)).im) p :=
      (contDiffAt_cpow_im (ν : ℂ) (Or.inr (im_pos_of_sector hθ hp.2).ne') (n := 3)).comp p contDiffAt_snd
    rw [hform]
    refine (hb.rpow_const_of_ne h1).mul (hc.mul (ContDiffAt.exp ?_))
    exact ((contDiffAt_const.div (contDiffAt_const.mul hb) h2).neg).mul (contDiffAt_snd.norm_sq ℝ)
  have hheat : ∀ s ∈ Ioo 0 (t : ℝ), ∀ z ∈ sector θ, MoT.Pf.S02_Dynkin.heatOp v (s, z) = 0 := by
    intro s hs z hz
    have h := (testFn_heat hθ hd j hj).1 ((t : ℝ) - s) (sub_nonneg.2 hs.2.le) z hz
    rw [← hνdef] at h
    change deriv (fun r => testFn ν d ((t : ℝ) - r) z) s + (1 / 2) * Δ (testFn ν d ((t : ℝ) - s)) z = 0
    rw [deriv_comp_const_sub (fun r => testFn ν d r z), h]
    ring
  have hzero : ∀ s ∈ Icc 0 (t : ℝ), ∀ z ∈ frontier (sector θ), v (s, z) = 0 := fun s _ z hz =>
    testFn_frontier hθ hj _ hz
  have key := dynkin_time_killed hB hx (isOpen_sector hθ) hxG t hcont hgrow hsmooth hheat hzero
  simpa only [hvdef, sub_self, sub_zero] using key

end MoT.Pf.S02_C2ii
