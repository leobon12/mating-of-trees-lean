import Mathlib

/-!
# Points which a map of the upper half plane sends near the origin

Let `F` be holomorphic on the upper half plane, continuous up to the real line, with values in the closed upper
half plane, and suppose that the real points which `F` sends into the disc of radius `ρ` lie within `a` of `v` or
of `p`. Then the points which `F` sends much closer to the origin than `ρ` lie within `18 a` of `v` or of `p`.
This is used in node 11.7 with `F` the inverse of the centred Loewner map and `v`, `p` the two images of the
origin.
-/

open Complex Metric Set Filter Topology

namespace MoT.Num.N11_7

/-- The angle under which the interval `[c - b, c + b]` is seen from `w`, divided by `π`, is the real part of
`cap c b w`. -/
noncomputable def cap (c b : ℝ) (w : ℂ) : ℂ :=
  -I / Real.pi * (log (w - (c + b : ℝ)) - log (w - (c - b : ℝ)))

theorem cap_re (c b : ℝ) (w : ℂ) :
    (cap c b w).re = (arg (w - (c + b : ℝ)) - arg (w - (c - b : ℝ))) / Real.pi := by
  have e : cap c b w = (log (w - (c + b : ℝ)) - log (w - (c - b : ℝ))) * ((-1 / Real.pi : ℝ) * I) := by
    unfold cap; push_cast; ring
  rw [e]
  simp [mul_re, mul_im, log_im]
  ring

theorem cap_differentiableAt (c b : ℝ) {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ (cap c b) w := by
  have h : ∀ x : ℝ, DifferentiableAt ℂ (fun w => log (w - (x : ℂ))) w := fun x =>
    (differentiableAt_id.sub_const _).clog (Or.inr (by simpa using hw.ne'))
  exact ((h _).sub (h _)).const_mul _

theorem continuousWithinAt_log_sub {x : ℝ} {w : ℂ} (hw : w - x ≠ 0) :
    ContinuousWithinAt (fun w => log (w - (x : ℂ))) {w | 0 ≤ w.im} w := by
  have hg : ContinuousWithinAt (fun w : ℂ => w - (x : ℂ)) {w | 0 ≤ w.im} w :=
    (continuous_id.sub continuous_const).continuousWithinAt
  have hm : MapsTo (fun w : ℂ => w - (x : ℂ)) {w | 0 ≤ w.im} {w | 0 ≤ w.im} := fun z hz => by
    simpa using hz
  by_cases h : w - x ∈ slitPlane
  · exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => w - (x : ℂ)) (continuousAt_clog h) hg
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have hre : (w - x).re < 0 := lt_of_le_of_ne h.1 fun e => hw (Complex.ext e h.2)
    have harg : ContinuousWithinAt arg {w | 0 ≤ w.im} (w - x) :=
      continuousWithinAt_arg_of_re_neg_of_im_zero hre h.2
    have hl : ContinuousWithinAt log {w | 0 ≤ w.im} (w - x) := by
      have e : log = fun z => (Real.log ‖z‖ : ℂ) + arg z * I := rfl
      rw [e]
      refine ContinuousWithinAt.add ?_ ((continuous_ofReal.continuousAt.comp_continuousWithinAt harg).mul
        continuousWithinAt_const)
      exact (continuous_ofReal.continuousAt.comp ((Real.continuousAt_log (norm_ne_zero_iff.2 hw)).comp
        continuous_norm.continuousAt)).continuousWithinAt
    exact ContinuousWithinAt.comp (t := {w | 0 ≤ w.im}) (f := fun w : ℂ => w - (x : ℂ)) hl hg hm

theorem cap_continuousWithinAt {c b : ℝ} {w : ℂ} (h1 : w - (c + b : ℝ) ≠ 0) (h2 : w - (c - b : ℝ) ≠ 0) :
    ContinuousWithinAt (cap c b) {w | 0 ≤ w.im} w :=
  continuousWithinAt_const.mul ((continuousWithinAt_log_sub h1).sub (continuousWithinAt_log_sub h2))

/-- On the real line `cap c b` is one inside the interval and zero outside. -/
theorem cap_re_real {c b x : ℝ} (hb : 0 < b) :
    (|x - c| < b → (cap c b x).re = 1) ∧ (b < |x - c| → (cap c b x).re = 0) := by
  have e : ∀ y : ℝ, (x : ℂ) - y = ((x - y : ℝ) : ℂ) := fun y => by push_cast; ring
  rw [cap_re, e, e]
  constructor
  · intro h
    rw [abs_lt] at h
    rw [arg_ofReal_of_neg (by linarith), arg_ofReal_of_nonneg (by linarith), sub_zero,
      div_self Real.pi_ne_zero]
  · intro h
    rcases lt_abs.1 h with h | h
    · rw [arg_ofReal_of_nonneg (by linarith), arg_ofReal_of_nonneg (by linarith)]; simp
    · rw [arg_ofReal_of_neg (by linarith), arg_ofReal_of_neg (by linarith)]; simp

theorem arg_sub_arg {z₁ z₂ : ℂ} (i1 : 0 < z₁.im) (i2 : 0 < z₂.im) : arg z₁ - arg z₂ = arg (z₁ / z₂) := by
  have n1 : z₁ ≠ 0 := fun e => by simp [e] at i1
  have n2 : z₂ ≠ 0 := fun e => by simp [e] at i2
  have p1 : 0 ≤ arg z₁ := arg_nonneg_iff.2 i1.le
  have p2 : 0 ≤ arg z₂ := arg_nonneg_iff.2 i2.le
  have q1 : arg z₁ < Real.pi := arg_lt_pi_iff.2 (Or.inr i1.ne')
  have q2 : arg z₂ < Real.pi := arg_lt_pi_iff.2 (Or.inr i2.ne')
  have h : ((arg z₁ - arg z₂ : ℝ) : Real.Angle) = (arg (z₁ / z₂) : Real.Angle) := by
    rw [Real.Angle.coe_sub, arg_div_coe_angle n1 n2]
  have := congrArg Real.Angle.toReal h
  rwa [Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, by linarith⟩, arg_coe_angle_toReal_eq_arg] at this

/-- Far from the interval the angle is small. -/
theorem cap_re_le_of_far {c b : ℝ} {w : ℂ} (hb : 0 < b) (hw : 0 < w.im) (h : 9 * b ≤ ‖w - c‖) :
    (cap c b w).re ≤ 3 / 8 / Real.pi := by
  rw [cap_re]
  gcongr
  set z₁ := w - (c + b : ℝ) with hz₁
  set z₂ := w - (c - b : ℝ) with hz₂
  have i1 : 0 < z₁.im := by simpa [hz₁] using hw
  have i2 : 0 < z₂.im := by simpa [hz₂] using hw
  have n1 : z₁ ≠ 0 := fun e => by simp [e] at i1
  have n2 : z₂ ≠ 0 := fun e => by simp [e] at i2
  have h8 : 8 * b ≤ ‖z₂‖ := by
    have e : w - c = z₂ - b := by rw [hz₂]; push_cast; ring
    have := norm_sub_le z₂ (b : ℂ)
    rw [← e, Complex.norm_real, Real.norm_of_nonneg hb.le] at this
    linarith
  set t : ℂ := -(2 * b) / z₂ with ht
  have htn : ‖t‖ ≤ 1 / 4 := by
    rw [ht, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, Complex.norm_two,
      div_le_iff₀ (norm_pos_iff.2 n2)]
    linarith
  have hq : 1 + t = z₁ / z₂ := by
    have e : z₁ = z₂ - 2 * b := by rw [hz₁, hz₂]; push_cast; ring
    rw [ht, e]; field_simp; ring
  have hlog : |arg (1 + t)| ≤ 3 / 8 := by
    have h1 := norm_log_one_add_half_le_self (z := t) (by linarith)
    have h2 := abs_im_le_norm (log (1 + t))
    rw [log_im] at h2
    linarith
  have key : arg z₁ - arg z₂ = arg (1 + t) := by rw [arg_sub_arg i1 i2, hq]
  rw [key]
  exact (le_abs_self _).trans hlog

/-- The points which `F` sends much closer to the origin than `ρ` lie near `v` or near `p`. -/
theorem near_marks {F : ℂ → ℂ} {v p a ρ r : ℝ}
    (hFd : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ F w)
    (hFc : ContinuousOn F {w | 0 ≤ w.im})
    (hFim : ∀ w : ℂ, 0 < w.im → 0 ≤ (F w).im)
    (hbd : Bornology.IsBounded {w : ℂ | 0 ≤ w.im ∧ ‖F w‖ ≤ ρ})
    (ha : 0 < a) (hsep : 4 * a < p - v) (hρ : 0 < ρ) (hr : 12 * r ≤ ρ)
    (hreal : ∀ x : ℝ, ‖F x‖ ≤ ρ → |x - v| ≤ a ∨ |x - p| ≤ a)
    {w : ℂ} (hw : 0 < w.im) (hFw : ‖F w‖ ≤ r) :
    ‖w - v‖ < 18 * a ∨ ‖w - p‖ < 18 * a := by
  set b := 2 * a with hbdef
  have hb : 0 < b := by positivity
  set U : Set ℂ := {w | 0 < w.im ∧ ‖F w‖ < ρ} with hU
  set Φ : ℂ → ℂ := fun w => 1 - cap v b w - cap p b w - ((F w / ρ) ^ 2 - 2 * I * (F w / ρ)) with hΦ
  have hΦre : ∀ z, (Φ z).re = 1 - (cap v b z).re - (cap p b z).re -
      (((F z).re ^ 2 - (F z).im ^ 2) / ρ ^ 2 + 2 * (F z).im / ρ) := by
    intro z
    have e : Φ z = 1 - cap v b z - cap p b z - (F z) ^ 2 * (((ρ ^ 2)⁻¹ : ℝ) : ℂ) +
        I * F z * ((2 / ρ : ℝ) : ℂ) := by
      simp only [hΦ]; push_cast; ring
    rw [e]
    simp only [add_re, sub_re, one_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, sq]
    ring
  have hw' : w ∈ U := ⟨hw, hFw.trans_lt (by linarith [(norm_nonneg (F w)).trans hFw])⟩
  have hUsub : closure U ⊆ {w | 0 ≤ w.im ∧ ‖F w‖ ≤ ρ} := by
    have hcl : IsClosed {w : ℂ | 0 ≤ w.im ∧ ‖F w‖ ≤ ρ} := by
      have h0 : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const continuous_im
      exact hFc.norm.preimage_isClosed_of_isClosed h0 isClosed_Iic
    exact closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) hcl
  have hUop : IsOpen U := by
    have hH : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
    exact (hFc.mono fun z (hz : 0 < z.im) => hz.le).norm.isOpen_inter_preimage hH isOpen_Iio
  have hreal' : ∀ z ∈ closure U, z.im = 0 → |z.re - v| ≤ a ∨ |z.re - p| ≤ a := by
    intro z hz h0
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
    exact hreal z.re (by rw [e]; exact (hUsub hz).2)
  have hne : ∀ z ∈ closure U, ∀ x : ℝ, a < |x - v| → a < |x - p| → z - x ≠ 0 := by
    intro z hz x h1 h2 e
    rw [sub_eq_zero] at e
    rcases hreal' z hz (by simp [e]) with h | h
    · rw [e, ofReal_re] at h; linarith
    · rw [e, ofReal_re] at h; linarith
  have hcont : ContinuousOn Φ (closure U) := by
    intro z hz
    have hsub : closure U ⊆ {w | 0 ≤ w.im} := fun y hy => (hUsub hy).1
    have hcap : ∀ c, (c = v ∨ c = p) → ContinuousWithinAt (cap c b) (closure U) z := by
      intro c hc
      have hfar : ∀ x : ℝ, |x - c| = b → a < |x - v| ∧ a < |x - p| := by
        intro x hx
        rcases hc with rfl | rfl
        · refine ⟨by rw [hx]; linarith, ?_⟩
          have := abs_sub_le p x c
          rw [abs_of_nonneg (by linarith : 0 ≤ p - c), abs_sub_comm p x, hx] at this
          linarith
        · refine ⟨?_, by rw [hx]; linarith⟩
          have := abs_sub_le c x v
          rw [abs_of_nonneg (by linarith : 0 ≤ c - v), abs_sub_comm c x, hx] at this
          linarith
      have h1 := hfar (c + b) (by rw [show c + b - c = b by ring, abs_of_pos hb])
      have h2 := hfar (c - b) (by rw [show c - b - c = -b by ring, abs_neg, abs_of_pos hb])
      exact (cap_continuousWithinAt (hne z hz _ h1.1 h1.2) (hne z hz _ h2.1 h2.2)).mono hsub
    have hF : ContinuousWithinAt F (closure U) z := (hFc z (hsub hz)).mono hsub
    exact ((continuousWithinAt_const.sub (hcap v (Or.inl rfl))).sub (hcap p (Or.inr rfl))).sub
      (((hF.div_const _).pow 2).sub (continuousWithinAt_const.mul (hF.div_const _)))
  have hdiff : DifferentiableOn ℂ Φ U := by
    intro z hz
    have hF := (hFd z hz.1).div_const (ρ : ℂ)
    exact (((differentiableAt_const _ |>.sub (cap_differentiableAt v b hz.1)).sub
      (cap_differentiableAt p b hz.1)).sub ((hF.pow 2).sub (hF.const_mul _))).differentiableWithinAt
  have hcapreal : ∀ x : ℝ, |x - v| ≤ a ∨ |x - p| ≤ a → (cap v b x).re + (cap p b x).re = 1 := by
    intro x hx
    rcases hx with h | h
    · have h' : b < |x - p| := by
        have := abs_sub_le p x v
        rw [abs_of_nonneg (by linarith : 0 ≤ p - v), abs_sub_comm p x] at this
        linarith
      rw [(cap_re_real hb).1 (h.trans_lt (by linarith)), (cap_re_real hb).2 h', add_zero]
    · have h' : b < |x - v| := by
        have := abs_sub_le p x v
        rw [abs_of_nonneg (by linarith : 0 ≤ p - v), abs_sub_comm p x] at this
        linarith
      rw [(cap_re_real hb).1 (h.trans_lt (by linarith)), (cap_re_real hb).2 h', zero_add]
  have hfront : ∀ z ∈ frontier U, ‖exp (Φ z)‖ ≤ 1 := by
    intro z hz
    rw [frontier, hUop.interior_eq] at hz
    obtain ⟨hzc, hzU⟩ := hz
    have h0 := (hUsub hzc).1
    rw [norm_exp, Real.exp_le_one_iff, hΦre]
    rcases h0.eq_or_lt with h0 | h0
    · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [← h0])
      have h1 := hcapreal z.re (hreal' z hzc h0.symm)
      rw [e] at h1
      have hFz : 0 ≤ (F z).im := by
        have : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
        have hsub : U ⊆ {w | 0 ≤ w.im} := fun y hy => hy.1.le
        have ht : Tendsto (fun y => (F y).im) (𝓝[U] z) (𝓝 (F z).im) :=
          continuous_im.continuousAt.comp_continuousWithinAt ((hFc z h0.le).mono hsub)
        exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy => hFim y hy.1)
      have hle : ‖F z‖ ≤ ρ := (hUsub hzc).2
      have him : (F z).im ≤ ρ := (le_abs_self _).trans ((abs_im_le_norm _).trans hle)
      have h2 : 0 ≤ ((F z).re ^ 2 - (F z).im ^ 2) / ρ ^ 2 + 2 * (F z).im / ρ := by
        have e2 : ((F z).re ^ 2 - (F z).im ^ 2) / ρ ^ 2 + 2 * (F z).im / ρ =
            ((F z).re ^ 2 + (F z).im * (2 * ρ - (F z).im)) / ρ ^ 2 := by field_simp; ring
        rw [e2]
        exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hFz (by linarith))) (sq_nonneg _)
      linarith
    · have hFz : ‖F z‖ = ρ := le_antisymm (hUsub hzc).2 (not_lt.1 fun h => hzU ⟨h0, h⟩)
      have hsq : (F z).re ^ 2 + (F z).im ^ 2 = ρ ^ 2 := by
        rw [← hFz, ← normSq_eq_norm_sq, normSq_apply]; ring
      have him : (F z).im ≤ ρ := (le_abs_self _).trans ((abs_im_le_norm _).trans hFz.le)
      have h2 : 1 ≤ ((F z).re ^ 2 - (F z).im ^ 2) / ρ ^ 2 + 2 * (F z).im / ρ := by
        have e2 : ((F z).re ^ 2 - (F z).im ^ 2) / ρ ^ 2 + 2 * (F z).im / ρ =
            1 + 2 * (F z).im * (ρ - (F z).im) / ρ ^ 2 := by
          have e3 : (F z).re ^ 2 = ρ ^ 2 - (F z).im ^ 2 := by linarith
          rw [e3]; field_simp; ring
        rw [e2]
        have : 0 ≤ 2 * (F z).im * (ρ - (F z).im) / ρ ^ 2 :=
          div_nonneg (mul_nonneg (mul_nonneg two_pos.le (hFim z h0)) (by linarith)) (sq_nonneg _)
        linarith
      -- the angles are nonnegative off the real line
      have hpos : ∀ c : ℝ, 0 ≤ (cap c b z).re := by
        intro c
        rw [cap_re]
        refine div_nonneg (sub_nonneg.2 ?_) Real.pi_pos.le
        have i1 : 0 < (z - ((c + b : ℝ) : ℂ)).im := by simpa using h0
        have i2 : 0 < (z - ((c - b : ℝ) : ℂ)).im := by simpa using h0
        rw [← sub_nonneg, arg_sub_arg i1 i2, arg_nonneg_iff, div_im]
        have n : 0 ≤ normSq (z - ((c - b : ℝ) : ℂ)) := normSq_nonneg _
        rw [div_sub_div_same]
        refine div_nonneg ?_ n
        have e : (z - ((c + b : ℝ) : ℂ)).im * (z - ((c - b : ℝ) : ℂ)).re -
            (z - ((c + b : ℝ) : ℂ)).re * (z - ((c - b : ℝ) : ℂ)).im = 2 * b * z.im := by
          simp; ring
        rw [e]; exact mul_nonneg (by positivity) h0.le
      linarith [hpos v, hpos p]
  have hmax : ‖exp (Φ w)‖ ≤ 1 := by
    have hbU : Bornology.IsBounded U := hbd.subset (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    have hd : DiffContOnCl ℂ (fun z => exp (Φ z)) U :=
      ⟨hdiff.cexp, hcont.cexp⟩
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hbU hd hfront (subset_closure hw')
  rw [norm_exp, Real.exp_le_one_iff, hΦre] at hmax
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hFw
  have hu : ((F w).re ^ 2 - (F w).im ^ 2) / ρ ^ 2 + 2 * (F w).im / ρ ≤ 1 / 4 := by
    have h1 : |(F w).re| ≤ r := (abs_re_le_norm _).trans hFw
    have h2 : (F w).im ≤ r := (le_abs_self _).trans ((abs_im_le_norm _).trans hFw)
    have e2 : ((F w).re ^ 2 - (F w).im ^ 2) / ρ ^ 2 + 2 * (F w).im / ρ =
        ((F w).re / ρ) ^ 2 - ((F w).im / ρ) ^ 2 + 2 * ((F w).im / ρ) := by ring
    have h3 : |(F w).re / ρ| ≤ 1 / 12 := by
      rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]; linarith
    have h4 : (F w).im / ρ ≤ 1 / 12 := by rw [div_le_iff₀ hρ]; linarith
    have h5 : ((F w).re / ρ) ^ 2 ≤ (1 / 12) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [e2]; nlinarith [sq_nonneg ((F w).im / ρ)]
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  have h1 := cap_re_le_of_far (c := v) hb hw (by rw [hbdef]; linarith [hc.1])
  have h2 := cap_re_le_of_far (c := p) hb hw (by rw [hbdef]; linarith [hc.2])
  have h3 : 3 / 8 / Real.pi ≤ 1 / 8 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  linarith

end MoT.Num.N11_7
