import MoT.S24N17A

/-!
# 24.N17, terminal control, part B: the exit from the box is late

`wave θ l c (r,y) = e^{-l²r} sinh(l side y) cosh(l (along y - c))` solves the backward heat equation, vanishes on the side of the sector and is
large on the other three sides of the box. `exit_box`: the mean of `side` at an exit before time `t` is at most
`e^{l²t} (a / sinh(la)) sinh(l side z)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace InteractingSLE
open scoped NNReal ENNReal Real Laplacian Manifold

namespace MoT.S24N17

open MoT.Lev MoT.Pf.S02_Dynkin MoT.Pf.S02_C2ii MoT.Pf.S02_C1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- `e^{-l²r} sinh(l side y) cosh(l (along y - c))`. -/
def wave (θ l c : ℝ) (q : ℝ × ℂ) : ℝ := Real.exp (-l ^ 2 * q.1) * (Real.sinh (l * side θ q.2) * Real.cosh (l * (along θ q.2 - c)))

lemma contDiff_wave (θ l c : ℝ) : ContDiff ℝ 3 (wave θ l c) := by
  have h1 : ContDiff ℝ 3 fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ 3 fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  unfold wave side along
  fun_prop

lemma line_wave (θ l c A : ℝ) (x e : ℂ) :
    iteratedFDeriv ℝ 2 (fun y : ℂ => A * (Real.sinh (l * side θ y) * Real.cosh (l * (along θ y - c)))) x ![e, e] =
      A * (l ^ 2 * ((side θ e ^ 2 + along θ e ^ 2) * (Real.sinh (l * side θ x) * Real.cosh (l * (along θ x - c))) +
        2 * (side θ e * along θ e) * (Real.cosh (l * side θ x) * Real.sinh (l * (along θ x - c))))) := by
  have hu : ContDiff ℝ 2 (fun y : ℂ => A * (Real.sinh (l * side θ y) * Real.cosh (l * (along θ y - c)))) := by
    have h1 : ContDiff ℝ 2 fun y : ℂ => y.re := Complex.reCLM.contDiff
    have h2 : ContDiff ℝ 2 fun y : ℂ => y.im := Complex.imCLM.contDiff
    unfold side along
    fun_prop
  have hD : ∀ s : ℝ, HasDerivAt (fun r : ℝ => l * side θ (x + r • e)) (l * side θ e) s := fun s => by
    have h : ∀ r : ℝ, l * side θ (x + r • e) = l * side θ x + r * (l * side θ e) := fun r => by rw [side_add_smul]; ring
    simp only [h]
    simpa using ((hasDerivAt_id s).mul_const (l * side θ e)).const_add (l * side θ x)
  have hS : ∀ s : ℝ, HasDerivAt (fun r : ℝ => l * (along θ (x + r • e) - c)) (l * along θ e) s := fun s => by
    have h : ∀ r : ℝ, l * (along θ (x + r • e) - c) = l * (along θ x - c) + r * (l * along θ e) := fun r => by
      simp only [along, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    simp only [h]
    simpa using ((hasDerivAt_id s).mul_const (l * along θ e)).const_add (l * (along θ x - c))
  have h1 : ∀ s : ℝ, HasDerivAt (fun r : ℝ => A * (Real.sinh (l * side θ (x + r • e)) * Real.cosh (l * (along θ (x + r • e) - c))))
      (A * (Real.cosh (l * side θ (x + s • e)) * (l * side θ e) * Real.cosh (l * (along θ (x + s • e) - c)) +
        Real.sinh (l * side θ (x + s • e)) * (Real.sinh (l * (along θ (x + s • e) - c)) * (l * along θ e)))) s := fun s =>
    ((hD s).sinh.mul (hS s).cosh).const_mul A
  refine (iteratedFDeriv_two_line hu.contDiffAt (Eventually.of_forall h1) ?_).trans rfl
  have h2 := ((((hD 0).cosh.mul_const (l * side θ e)).mul (hS 0).cosh).add
    ((hD 0).sinh.mul ((hS 0).sinh.mul_const (l * along θ e)))).const_mul A
  refine h2.congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

lemma heat_wave (θ l c s : ℝ) (y : ℂ) : heatOp (wave θ l c) (s, y) = 0 := by
  unfold heatOp
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  have h1 : HasDerivAt (fun r => wave θ l c (r, y))
      (Real.exp (-l ^ 2 * s) * (-l ^ 2) * (Real.sinh (l * side θ y) * Real.cosh (l * (along θ y - c)))) s := by
    have h : HasDerivAt (fun r : ℝ => -l ^ 2 * r) (-l ^ 2) s := by simpa using (hasDerivAt_id s).const_mul (-l ^ 2)
    exact h.exp.mul_const (Real.sinh (l * side θ y) * Real.cosh (l * (along θ y - c)))
  rw [h1.deriv, show (fun w => wave θ l c (s, w)) = fun w : ℂ => Real.exp (-l ^ 2 * s) *
    (Real.sinh (l * side θ w) * Real.cosh (l * (along θ w - c))) from rfl, line_wave, line_wave]
  have e1 : side θ 1 = Real.sin θ := by simp [side]
  have e2 : along θ 1 = Real.cos θ := by simp [along]
  have e3 : side θ Complex.I = -Real.cos θ := by simp [side]
  have e4 : along θ Complex.I = Real.sin θ := by simp [along]
  rw [e1, e2, e3, e4]
  linear_combination (Real.exp (-l ^ 2 * s) * l ^ 2 * (Real.sinh (l * side θ y) * Real.cosh (l * (along θ y - c)))) *
    Real.sin_sq_add_cos_sq θ

/-- On the three sides of the box where `side > 0`, `side` is at most a multiple of `wave`. -/
lemma side_le_wave {θ l a r : ℝ} (hl : 0 < l) (ha : 0 < a) {z y : ℂ} (hy : y ∈ closure (box θ z a)) (hn : y ∉ box θ z a) :
    side θ y ≤ Real.exp (l ^ 2 * r) * (a / Real.sinh (l * a)) * wave θ l (along θ z) (r, y) := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := closure_box hy
  have hs : 0 < Real.sinh (l * a) := Real.sinh_pos_iff.2 (mul_pos hl ha)
  have e : Real.exp (l ^ 2 * r) * (a / Real.sinh (l * a)) * wave θ l (along θ z) (r, y) =
      a / Real.sinh (l * a) * (Real.sinh (l * side θ y) * Real.cosh (l * (along θ y - along θ z))) := by
    have : Real.exp (l ^ 2 * r) * Real.exp (-l ^ 2 * r) = 1 := by rw [← Real.exp_add]; simp
    unfold wave
    linear_combination (a / Real.sinh (l * a) * (Real.sinh (l * side θ y) * Real.cosh (l * (along θ y - along θ z)))) * this
  rw [e]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp
  have hc := Real.one_le_cosh (l * (along θ y - along θ z))
  have hsy : 0 ≤ Real.sinh (l * side θ y) := Real.sinh_nonneg_iff.2 (mul_nonneg hl.le h0)
  rcases h1.eq_or_lt with h3 | h3
  · rw [h3, div_mul_eq_mul_div, le_div_iff₀ hs]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hs.le hc) ha.le
  · have h4 : |along θ y - along θ z| = a := le_antisymm h2 (not_lt.1 fun h5 => hn ⟨⟨h, h3⟩, h5⟩)
    have h5 : Real.cosh (l * (along θ y - along θ z)) = Real.cosh (l * a) := by
      rw [← Real.cosh_abs, abs_mul, h4, abs_of_pos hl]
    have h6 : l * side θ y ≤ Real.sinh (l * side θ y) := Real.self_le_sinh_iff.2 (mul_nonneg hl.le h0)
    have h7 : Real.sinh (l * a) ≤ l * a * Real.cosh (l * a) := by
      have hla : 0 < l * a := mul_pos hl ha
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sinh) (f' := Real.cosh) (s := Icc 0 (l * a)) (x := 0) (y := l * a)
        (C := Real.cosh (l * a)) (fun x _ => (Real.hasDerivAt_sinh x).hasDerivWithinAt)
        (fun x hx => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos x), Real.cosh_le_cosh, abs_of_nonneg hx.1, abs_of_pos hla]; exact hx.2)
        (convex_Icc _ _) ⟨le_rfl, hla.le⟩ ⟨hla.le, le_rfl⟩
      rw [Real.sinh_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hla] at this
      linarith
    rw [h5, div_mul_eq_mul_div, le_div_iff₀ hs]
    calc side θ y * Real.sinh (l * a) ≤ side θ y * (l * a * Real.cosh (l * a)) := mul_le_mul_of_nonneg_left h7 h0
      _ = a * (l * side θ y * Real.cosh (l * a)) := by ring
      _ ≤ a * (Real.sinh (l * side θ y) * Real.cosh (l * a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (Real.cosh_pos _).le) ha.le

lemma wave_nonneg {θ l c : ℝ} (hl : 0 < l) {r : ℝ} {y : ℂ} (h : 0 ≤ side θ y) : 0 ≤ wave θ l c (r, y) :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg hl.le h)) (Real.cosh_pos _).le)

/-- **The mean of `side` at an exit from the box before time `t`.** -/
theorem exit_box {θ l a : ℝ} (hl : 0 < l) (ha : 0 < a) {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {z : ℂ}
    (hz : ∀ ω, B 0 ω = z) (h0 : 0 < side θ z) (h1 : side θ z < a) (t : ℝ≥0) :
    ∫⁻ ω in {ω | exitTime (box θ z a) (B · ω) ≤ t}, ENNReal.ofReal (side θ (exitPoint (box θ z a) (B · ω))) ∂P ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * t) * (a / Real.sinh (l * a)) * Real.sinh (l * side θ z)) := by
  have hprob := hB.isProbabilityMeasure
  have hV := isOpen_box θ z a
  have hzV : z ∈ box θ z a := ⟨⟨h0, h1⟩, by simpa using ha⟩
  have hs : 0 < Real.sinh (l * a) := Real.sinh_pos_iff.2 (mul_pos hl ha)
  set S : Ω → ℝ≥0 := fun ω => (min (exitTime (box θ z a) (B · ω)) (t : ℝ≥0∞)).toNNReal with hS
  set v := wave θ l (along θ z) with hv
  have key := dynkin_time_exit hB hz hV hzV t (v := v) (M := Real.sinh (l * a) * Real.cosh (l * a)) (n := 0)
    (contDiff_wave θ l _).continuous.continuousOn (fun s hs' y hy => ?_) (contDiff_wave θ l _).contDiffOn (fun s _ y _ => heat_wave θ l _ s y)
  swap
  · obtain ⟨⟨h2, h3⟩, h4⟩ := closure_box hy
    rw [pow_zero, mul_one, abs_of_nonneg (wave_nonneg hl h2)]
    have e1 : Real.exp (-l ^ 2 * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg l, hs'.1])
    have e2 : Real.sinh (l * side θ y) ≤ Real.sinh (l * a) := Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left h3 hl.le)
    have e3 : Real.cosh (l * (along θ y - along θ z)) ≤ Real.cosh (l * a) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    have e4 : 0 ≤ Real.sinh (l * side θ y) := Real.sinh_nonneg_iff.2 (mul_nonneg hl.le h2)
    refine (mul_le_of_le_one_left (mul_nonneg e4 (Real.cosh_pos _).le) e1).trans ?_
    exact mul_le_mul e2 e3 (Real.cosh_pos _).le hs.le
  obtain ⟨iX, eX⟩ := key
  have hcl : ∀ ω, B (S ω) ω ∈ closure (box θ z a) := fun ω => by
    rcases le_or_gt (exitTime (box θ z a) (B · ω)) t with h | h
    · have : S ω = (exitTime (box θ z a) (B · ω)).toNNReal := by simp only [hS]; rw [min_eq_left h]
      rw [this]
      exact exitPoint_mem_closure hV (hB.continuous ω) (by simpa only [hz ω] using hzV) (ne_top_of_le_ne_top ENNReal.coe_ne_top h)
    · have : S ω = t := by simp only [hS]; rw [min_eq_right h.le, ENNReal.toNNReal_coe]
      rw [this]
      exact subset_closure (mem_of_lt_exitTime h)
  set c : ℝ := Real.exp (l ^ 2 * t) * (a / Real.sinh (l * a)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ ω ∈ {ω | exitTime (box θ z a) (B · ω) ≤ t}, ENNReal.ofReal (side θ (exitPoint (box θ z a) (B · ω))) ≤
      ENNReal.ofReal (c * v (S ω, B (S ω) ω)) := fun ω hω => by
    have hω' : exitTime (box θ z a) (B · ω) ≤ t := hω
    have e : S ω = (exitTime (box θ z a) (B · ω)).toNNReal := by simp only [hS]; rw [min_eq_left hω']
    have hne := ne_top_of_le_ne_top ENNReal.coe_ne_top hω'
    have e' : exitPoint (box θ z a) (B · ω) = B (S ω) ω := by rw [e]; rfl
    have hSt : S ω ≤ t := (ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans_eq (ENNReal.toNNReal_coe _)
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := side_le_wave (r := (S ω : ℝ)) hl ha (hcl ω) (by rw [← e']; exact exitPoint_not_mem hV (hB.continuous ω) hne)
    rw [e']
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (wave_nonneg hl (closure_box (hcl ω)).1.1))
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hSt) (sq_nonneg l)
  have mE : MeasurableSet {ω | exitTime (box θ z a) (B · ω) ≤ t} :=
    measurableSet_le (measurable_exitTime (fun t => hB.measurable' t) hB.continuous hV) measurable_const
  refine (setLIntegral_mono' mE hpt).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (iX.const_mul c)
    (Eventually.of_forall fun ω => mul_nonneg hc0 (wave_nonneg hl (closure_box (hcl ω)).1.1)), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  refine congrArg (c * ·) (eX.trans ?_)
  simp [hv, wave]

end MoT.S24N17
