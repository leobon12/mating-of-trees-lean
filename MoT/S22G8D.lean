import MoT.S22G8A
import MoT.S22G8B

/-!
# 22.G8, part D: exterior charts with scale in `[a₀, a₁]` can be read backwards with uniform constants
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint Complex
open scoped Real

namespace MoT.S22G8
open Sec22

/-- `F` with `e^F = j`, near `ω - log a`. -/
def lift (a : ℝ) (j : ℂ → ℂ) (ω : ℂ) : ℂ := ω - Real.log a + Complex.log (a * j ω / Complex.exp ω)

theorem quot_near {a : ℝ} (ha : 0 < a) {j e : ℂ} (he : 40 * a < ‖e‖) (hj : ‖j - e / a‖ ≤ 10) : ‖a * j / e - 1‖ ≤ 1 / 4 := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have h0 : 0 < ‖e‖ := by nlinarith
  have he0 : e ≠ 0 := norm_pos_iff.1 h0
  have e1 : a * j / e - 1 = a * (j - e / a) / e := by field_simp
  rw [e1, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_le_iff₀ h0]
  nlinarith

theorem quot_re {q : ℂ} (h : ‖q - 1‖ ≤ 1 / 4) : 3 / 4 ≤ q.re ∧ q ≠ 0 ∧ |Real.log ‖q‖| ≤ 1 := by
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
  rw [sub_re, one_re] at h1
  have h2 : 3 / 4 ≤ q.re := by linarith
  have h3 : 3 / 4 ≤ ‖q‖ := h2.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have h4 : ‖q‖ ≤ 5 / 4 := by
    have := norm_le_norm_add_norm_sub' q 1
    rw [norm_one] at this; linarith
  refine ⟨h2, norm_pos_iff.1 (by linarith), abs_le.2 ⟨?_, ?_⟩⟩
  · have := Real.one_sub_inv_le_log_of_pos (show 0 < ‖q‖ by linarith)
    have h5 : ‖q‖⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    norm_num at h5; linarith
  · have := Real.log_le_sub_one_of_pos (show 0 < ‖q‖ by linarith)
    linarith

theorem exp_lift {a : ℝ} (ha : 0 < a) {j : ℂ → ℂ} {ω : ℂ} (h : a * j ω / Complex.exp ω ≠ 0) : Complex.exp (lift a j ω) = j ω := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  unfold lift
  rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log h, ← Complex.ofReal_exp, Real.exp_log ha]
  field_simp [Complex.exp_ne_zero ω]

theorem deriv_near {p j d D : ℂ} (hp : 40 < ‖p‖) (hj : ‖j - p‖ ≤ 10) (hd : ‖d - 1‖ ≤ 1 / 9) (h : D * j = d * p) : ‖D - 1‖ ≤ 1 / 2 := by
  have h1 : ‖p‖ - 10 ≤ ‖j‖ := by
    have := norm_sub_norm_le p j
    rw [norm_sub_rev] at this; linarith
  have e : (D - 1) * j = (d - 1) * p - (j - p) := by linear_combination h
  have h2 : ‖D - 1‖ * ‖j‖ ≤ ‖p‖ / 9 + 10 := by
    rw [← norm_mul, e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hj)
    rw [norm_mul]
    calc _ ≤ 1 / 9 * ‖p‖ := by gcongr
      _ = _ := by ring
  by_contra hc
  rw [not_le] at hc
  nlinarith

theorem sin_mem {y : ℝ} (h1 : -(π / 2) < y) (h2 : y < 3 * π / 2) (h : 0 < Real.sin y) : y ∈ Ioo 0 π := by
  have hπ := Real.pi_pos
  constructor
  · by_contra hc
    exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) (by linarith)) (not_le.2 h)
  · by_contra hc
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := y - π) (by linarith [not_lt.1 hc]) (by linarith)
    rw [Real.sin_sub_pi] at this; linarith

theorem ext_back {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (h01 : a₀ ≤ a₁) : ∃ ρ t₀ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ g, ExtChart a g →
    ∃ F, Back (fun z => g (Complex.exp z)) F ρ t₀ C := by
  have ha₁ : 0 < a₁ := ha₀.trans_le h01
  set r₀ := Real.log (40 * a₁) with hr₀
  set t₀ := max 1 (Real.log (10 + Real.exp (r₀ + 1) / a₀)) with ht₀
  refine ⟨r₀ + 1, t₀, max |Real.log a₀| |Real.log a₁| + 1, by positivity, ?_⟩
  rintro a ⟨ha0, ha1⟩ g ⟨A, φ, U, hA, hcon, h0, hd, hφ, hU, hg⟩
  have ha : 0 < a := ha₀.trans_le ha0
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  obtain ⟨hφ1, J, hJd, hJ1, hJ2, hJ3⟩ := exists_inverse hA hcon h0 hd hφ
  have hUn : ‖(U : ℂ)‖ ≤ 8 := by rw [Complex.norm_real]; exact hU
  set ζ : ℂ → ℂ := fun ω => Complex.exp ω / a + U with hζ
  set j : ℂ → ℂ := fun ω => J (ζ ω) with hj
  set F := lift a j with hF
  -- facts at one point
  have big : ∀ ω : ℂ, r₀ < ω.re → 40 * a < ‖Complex.exp ω‖ ∧ 40 < ‖Complex.exp ω / a‖ ∧ 10 < ‖ζ ω‖ ∧ ‖j ω - Complex.exp ω / a‖ ≤ 10 := by
    intro ω hω
    have h1 : 40 * a < ‖Complex.exp ω‖ := by
      rw [Complex.norm_exp]
      have := (Real.log_lt_iff_lt_exp (by positivity)).1 hω
      nlinarith
    have h2 : 40 < ‖Complex.exp ω / a‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, lt_div_iff₀ ha]; exact h1
    have h3 : 10 < ‖ζ ω‖ := by
      have := norm_sub_norm_le (Complex.exp ω / a) (-(U : ℂ))
      rw [norm_neg, sub_neg_eq_add] at this
      show 10 < ‖Complex.exp ω / a + U‖; linarith
    refine ⟨h1, h2, h3, ?_⟩
    have h4 := (hJ1 _ h3).1
    calc ‖j ω - Complex.exp ω / a‖ = ‖(J (ζ ω) - ζ ω) + U‖ := by congr 1; simp only [hj, hζ]; ring
      _ ≤ 2 + 8 := (norm_add_le _ _).trans (add_le_add h4 hUn)
      _ = 10 := by norm_num
  have near : ∀ ω : ℂ, r₀ < ω.re → ‖a * j ω / Complex.exp ω - 1‖ ≤ 1 / 4 := fun ω hω => quot_near ha (big ω hω).1 (big ω hω).2.2.2
  have eF : ∀ ω : ℂ, r₀ < ω.re → Complex.exp (F ω) = j ω := fun ω hω => exp_lift ha (quot_re (near ω hω)).2.1
  have dζ : ∀ ω, HasDerivAt ζ (Complex.exp ω / a) ω := fun ω => ((Complex.hasDerivAt_exp ω).div_const _).add_const _
  have dj : ∀ ω : ℂ, r₀ < ω.re → HasDerivAt j (deriv J (ζ ω) * (Complex.exp ω / a)) ω := fun ω hω =>
    ((hJd.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (big ω hω).2.2.1)).hasDerivAt).comp ω (dζ ω)
  have dF : ∀ ω : ℂ, r₀ < ω.re → DifferentiableAt ℂ F ω := fun ω hω => by
    have h1 : DifferentiableAt ℂ (fun ω => a * j ω / Complex.exp ω) ω :=
      ((dj ω hω).differentiableAt.const_mul _).div Complex.differentiableAt_exp (Complex.exp_ne_zero _)
    exact (differentiableAt_id.sub_const _).add (h1.clog (Or.inl (by linarith [(quot_re (near ω hω)).1])))
  have hO : IsOpen {ω : ℂ | r₀ < ω.re} := isOpen_lt continuous_const Complex.continuous_re
  have nearF : ∀ ω : ℂ, r₀ < ω.re → ‖deriv F ω - 1‖ ≤ 1 / 2 := fun ω hω => by
    obtain ⟨-, h2, h3, h4⟩ := big ω hω
    refine deriv_near h2 h4 (hJ1 _ h3).2.1 ?_
    have e1 : HasDerivAt (fun ω => Complex.exp (F ω)) (Complex.exp (F ω) * deriv F ω) ω := (dF ω hω).hasDerivAt.cexp
    have e2 := e1.congr_of_eventuallyEq (f₁ := j) (by filter_upwards [hO.mem_nhds hω] with x hx using (eF x hx).symm)
    rw [eF ω hω] at e2
    rw [mul_comm]; exact e2.unique (dj ω hω)
  have reF : ∀ ω : ℂ, r₀ < ω.re → |(F ω).re - ω.re| ≤ max |Real.log a₀| |Real.log a₁| + 1 := fun ω hω => by
    have h1 := (quot_re (near ω hω)).2.2
    have h2 : (F ω).re - ω.re = -Real.log a + Real.log ‖a * j ω / Complex.exp ω‖ := by
      simp only [hF, lift, add_re, sub_re, ofReal_re, Complex.log_re]; ring
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rw [abs_neg]
    exact abs_le_max_abs_abs (Real.log_le_log ha₀ ha0) (Real.log_le_log ha ha1)
  have imF : ∀ ω : ℂ, r₀ < ω.re → (F ω).im = ω.im + (a * j ω / Complex.exp ω).arg := fun ω hω => by
    simp only [hF, lift, add_im, sub_im, ofReal_im, Complex.log_im, sub_zero]
  have edge : ∀ ω : ℂ, r₀ < ω.re → (Complex.exp ω).im = 0 → (F ω).im = ω.im := fun ω hω him => by
    rw [imF ω hω, Complex.arg_eq_zero_iff.2, add_zero]
    refine ⟨by linarith [(quot_re (near ω hω)).1], ?_⟩
    have e1 : (Complex.exp ω) = ((Complex.exp ω).re : ℂ) := Complex.ext rfl (by simpa using him)
    have e2 : (ζ ω).im = 0 := by
      simp only [hζ, add_im, ofReal_im, add_zero, div_ofReal_im, him, zero_div]
    have e3 : (j ω).im = 0 := (hJ1 _ (big ω hω).2.2.1).2.2 e2
    have e4 : j ω = ((j ω).re : ℂ) := Complex.ext rfl (by simpa using e3)
    rw [e1, e4, ← ofReal_mul, ← ofReal_div, ofReal_im]
  have hH : ∀ ω : ℂ, ω.im ∈ Ioo 0 π → 0 < (Complex.exp ω).im := fun ω h => by
    rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)
  have hζH : ∀ ω : ℂ, ω.im ∈ Ioo 0 π → ζ ω ∈ QuantumZipper.H := fun ω h => by
    show 0 < (Complex.exp ω / a + U).im
    rw [add_im, ofReal_im, add_zero, div_ofReal_im]; exact div_pos (hH ω h) ha
  have mapF : ∀ ω : ℂ, r₀ < ω.re → ω.im ∈ Ioo 0 π → (F ω).im ∈ Ioo 0 π := fun ω hω h => by
    have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (a * j ω / Complex.exp ω).re by linarith [(quot_re (near ω hω)).1]))
    rw [abs_lt] at h1
    refine sin_mem (by rw [imF ω hω]; linarith [h.1]) (by rw [imF ω hω]; linarith [h.2]) ?_
    have h2 : 0 < (j ω).im := (hJ2 _ (hζH ω h) (big ω hω).2.2.1).1.1
    rw [← eF ω hω, Complex.exp_im] at h2
    exact pos_of_mul_pos_right h2 (Real.exp_pos _).le
  have he2 : ∀ z : ℂ, z ∈ points farStrip → 2 ≤ ‖Complex.exp z‖ := fun z hz => by
    rw [Complex.norm_exp]
    have h1 : Real.exp 1 ≤ Real.exp z.re := Real.exp_le_exp.2 (le_of_lt hz.1)
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmemA : ∀ z : ℂ, z ∈ points farStrip → Complex.exp z ∈ QuantumZipper.H \ A := fun z hz =>
    ⟨hH z hz.2, (hφ1 _ (hH z hz.2) (he2 z hz)).1⟩
  have hgd : DifferentiableOn ℂ g (QuantumZipper.H \ A) :=
    ((hφ.1.1.sub_const (U : ℂ)).const_mul (a : ℂ)).congr hg
  refine ⟨F, ?_, le_max_left _ _, fun ω hω => (dF ω (by have : r₀ + 1 < ω.re := hω; linarith)).differentiableWithinAt,
    fun ω hω => nearF ω (by linarith), fun ω hω => ?_, fun ω hω => reF ω (by linarith),
    fun ω hω h => ?_, fun ω hω h => ?_, fun ω hω h => mapF ω (by linarith) h, fun ω hω h => ?_, fun z hz hz' => ?_⟩
  · refine ⟨hgd.comp Complex.differentiable_exp.differentiableOn hmemA, fun z hz w hw h => ?_, fun z hz => ?_⟩
    · have h1 : g (Complex.exp z) = g (Complex.exp w) := h
      rw [hg (hmemA z hz), hg (hmemA w hw)] at h1
      have h2 := hφ.1.2.injOn (hmemA z hz) (hmemA w hw) (sub_left_injective (mul_left_cancel₀ ha' h1))
      exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hz.2.1, Real.pi_pos]) hz.2.2.le (by linarith [hw.2.1, Real.pi_pos]) hw.2.2.le h2
    · show 0 < (g (Complex.exp z)).im
      rw [hg (hmemA z hz)]
      have h1 : 0 < (φ (Complex.exp z)).im := hφ.1.2.mapsTo (hmemA z hz)
      show 0 < ((a : ℂ) * (φ (Complex.exp z) - U)).im
      rw [im_ofReal_mul, sub_im, ofReal_im, sub_zero]; exact mul_pos ha h1
  · have hsub : ∀ w ∈ Metric.closedBall ω 1, r₀ < w.re := fun w hw => by
      have h2 : ‖w - ω‖ ≤ 1 := mem_closedBall_iff_norm.1 hw
      have h1 := (abs_le.1 ((Complex.abs_re_le_norm (w - ω)).trans h2)).1
      rw [sub_re] at h1; linarith
    have hdc : DiffContOnCl ℂ (deriv F) (Metric.ball ω 1) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ one_ne_zero]
      exact (DifferentiableOn.deriv (fun w hw => (dF w hw).differentiableWithinAt) hO).mono hsub
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := 3 / 2) one_pos hdc fun w hw => by
      have h1 := nearF w (hsub w (Metric.sphere_subset_closedBall hw))
      have h2 := norm_le_norm_add_norm_sub' (deriv F w) 1
      rw [norm_one] at h2; linarith
    linarith
  · rw [edge ω (by linarith) (by rw [Complex.exp_im, h, Real.sin_zero, mul_zero]), h]
  · rw [edge ω (by linarith) (by rw [Complex.exp_im, h, Real.sin_pi, mul_zero]), h]
  · have hω' : r₀ < ω.re := by linarith
    obtain ⟨h1, h2⟩ := hJ2 _ (hζH ω h) (big ω hω').2.2.1
    show g (Complex.exp (F ω)) = _
    rw [eF ω hω', hg h1]
    show (a : ℂ) * (φ (J (ζ ω)) - U) = _
    rw [h2]; simp only [hζ]; field_simp; ring
  · have hzs : z ∈ points farStrip := ⟨lt_of_le_of_lt (le_max_left _ _) hz, hz'⟩
    have hm := hmemA z hzs
    have h1 := (hφ1 _ hm.1 (he2 z hzs)).2
    have h2 : 10 + Real.exp (r₀ + 1) / a₀ < ‖Complex.exp z‖ := by
      rw [Complex.norm_exp]
      exact (Real.log_lt_iff_lt_exp (by positivity)).1 (lt_of_le_of_lt (le_max_right _ _) hz)
    set w := (a : ℂ) * (φ (Complex.exp z) - U) with hw
    have h3 : Real.exp (r₀ + 1) / a₀ < ‖φ (Complex.exp z) - U‖ := by
      have := norm_sub_norm_le (Complex.exp z) (φ (Complex.exp z) - U)
      have h4 : ‖Complex.exp z - (φ (Complex.exp z) - U)‖ ≤ 2 + 8 := by
        rw [show Complex.exp z - (φ (Complex.exp z) - U) = -(φ (Complex.exp z) - Complex.exp z) + U by ring]
        exact (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg]) hUn)
      linarith
    have h5 : Real.exp (r₀ + 1) < ‖w‖ := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      rw [div_lt_iff₀ ha₀] at h3
      nlinarith [norm_nonneg (φ (Complex.exp z) - U)]
    have hwim : 0 < w.im := by
      have h6 : 0 < (φ (Complex.exp z)).im := hφ.1.2.mapsTo hm
      rw [hw, im_ofReal_mul, sub_im, ofReal_im, sub_zero]; exact mul_pos ha h6
    have hw0 : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans h5)
    have hre : r₀ + 1 < (Complex.log w).re := by
      rw [Complex.log_re]; exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hw0)).2 h5
    have him : (Complex.log w).im ∈ Ioo 0 π := by
      rw [Complex.log_im]
      refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hwim.le) fun h => ?_, Complex.arg_lt_pi_iff.2 (Or.inr hwim.ne')⟩
      exact hwim.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    refine ⟨Complex.log w, hre, him, ?_⟩
    have hr : r₀ < (Complex.log w).re := by linarith
    have e1 : ζ (Complex.log w) = φ (Complex.exp z) := by
      show Complex.exp (Complex.log w) / a + U = _
      rw [Complex.exp_log hw0, hw, mul_div_cancel_left₀ _ ha', sub_add_cancel]
    have e2 : Complex.exp (F (Complex.log w)) = Complex.exp z := by
      rw [eF _ hr]
      show J (ζ (Complex.log w)) = _
      rw [e1]; exact hJ3 _ hm.1 (he2 z hzs) (by rw [← e1]; exact (big _ hr).2.2.1)
    have h7 := mapF _ hr him
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [h7.1, Real.pi_pos]) h7.2.le (by linarith [hz'.1, Real.pi_pos]) hz'.2.le e2

end MoT.S22G8
