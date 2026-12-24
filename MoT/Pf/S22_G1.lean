import IGBlueprint.Lib.KoebeAreaBound

/-! 22.G1, exterior maps: capacity and diameter are comparable and the expansion at infinity has uniform constants.
Only the sharp quarter theorem and the second coefficient bound are used, not the whole area theorem. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function

namespace MoT.Pf.S22_G1

variable {F : ℂ → ℂ} {a b : ℂ}

/-- The map in the coordinate `ζ = 1/z`, with the pole removed. -/
lemma exists_fill (hd : DifferentiableOn ℂ F {z | 1 < ‖z‖})
    (hb : Tendsto (fun z => F z - a * z) (Bornology.cobounded ℂ) (𝓝 b)) :
    ∃ m : ℂ → ℂ, DifferentiableOn ℂ m (ball 0 1) ∧ m 0 = b ∧ ∀ ζ : ℂ, ζ ≠ 0 → m ζ = F ζ⁻¹ - a * ζ⁻¹ := by
  refine ⟨update (fun ζ => F ζ⁻¹ - a * ζ⁻¹) 0 b, ?_, update_self .., fun ζ hζ => update_of_ne hζ ..⟩
  have hext : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  refine (differentiableOn_compl_singleton_and_continuousAt_iff (c := 0)
    (ball_mem_nhds 0 one_pos)).1 ⟨fun ζ hζ => ?_, ?_⟩
  · have hζ0 : ζ ≠ 0 := by simpa using hζ.2
    have h1 : 1 < ‖ζ⁻¹‖ := by
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 hζ0)]
      simpa using hζ.1
    have hF : DifferentiableAt ℂ (fun ζ => F ζ⁻¹ - a * ζ⁻¹) ζ :=
      ((hd.differentiableAt (hext.mem_nhds h1)).comp ζ (differentiableAt_inv hζ0)).sub
        ((differentiableAt_inv hζ0).const_mul a)
    refine (hF.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hζ0] with x hx
    exact update_of_ne hx ..
  · rw [continuousAt_update_same]
    exact hb.comp tendsto_inv₀_nhdsNE_zero

/-- For an omitted value `v`, `a / (F(1/ζ) - v)` is a normalised univalent function on the unit disk. -/
lemma exists_chart (ha : a ≠ 0) (hd : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hi : InjOn F {z | 1 < ‖z‖})
    (hb : Tendsto (fun z => F z - a * z) (Bornology.cobounded ℂ) (𝓝 b)) {v : ℂ} (hv : v ∉ F '' {z | 1 < ‖z‖}) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      deriv (deriv f) 0 = -2 * (b - v) / a ∧ ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → f ζ = a / (F ζ⁻¹ - v) := by
  obtain ⟨m, hm, hm0, hmF⟩ := exists_fill hd hb
  set d : ℂ → ℂ := fun ζ => a + ζ * (m ζ - v) with hddef
  set e : ℂ → ℂ := fun ζ => a / d ζ with hedef
  have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → 1 < ‖ζ⁻¹‖ := fun ζ hζ hζ0 => by
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 hζ0)]
    simpa using hζ
  have hdζ : ∀ ζ : ℂ, ζ ≠ 0 → d ζ = ζ * (F ζ⁻¹ - v) := fun ζ hζ => by
    simp only [hddef, hmF ζ hζ]
    field_simp
    ring
  have hne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → F ζ⁻¹ - v ≠ 0 := fun ζ hζ hζ0 h =>
    hv ⟨ζ⁻¹, hmem ζ hζ hζ0, sub_eq_zero.1 h⟩
  have hd0 : ∀ ζ ∈ ball (0 : ℂ) 1, d ζ ≠ 0 := fun ζ hζ => by
    rcases eq_or_ne ζ 0 with h | h
    · simpa [hddef, h] using ha
    · rw [hdζ ζ h]
      exact mul_ne_zero h (hne ζ hζ h)
  have hdd : DifferentiableOn ℂ d (ball 0 1) :=
    (differentiableOn_const a).add (differentiableOn_id.mul (hm.sub_const v))
  have he : DifferentiableOn ℂ e (ball 0 1) := (differentiableOn_const a).div hdd hd0
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hff : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → ζ * e ζ = a / (F ζ⁻¹ - v) := fun ζ hζ hζ0 => by
    have := hne ζ hζ hζ0
    simp only [hedef, hdζ ζ hζ0]
    field_simp
  have he0 : e 0 = 1 := by simp [hedef, hddef, ha]
  have hmd : HasDerivAt m (deriv m 0) 0 := (hm.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hd' : HasDerivAt d (b - v) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul (hmd.sub_const v)).const_add a
    rw [hddef]
    simpa [hm0] using this
  have he' : deriv e 0 = -(b - v) / a := by
    have := (hasDerivAt_const (0 : ℂ) a).fun_div hd' (hd0 0 h0)
    rw [this.deriv]
    simp only [hddef, zero_mul, add_zero]
    field_simp
    ring
  have hea : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt e (deriv e ζ) ζ := fun ζ hζ =>
    (he.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
  have hfd : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt (fun ζ => ζ * e ζ) (e ζ + ζ * deriv e ζ) ζ := fun ζ hζ => by
    have := (hasDerivAt_id ζ).mul (hea ζ hζ)
    simpa only [one_mul, id_eq, Pi.mul_def] using this
  refine ⟨fun ζ => ζ * e ζ, differentiableOn_id.mul he, ?_, zero_mul _, ?_, ?_, hff⟩
  · intro x hx y hy hxy
    simp only at hxy
    have hz : ∀ ζ ∈ ball (0 : ℂ) 1, ζ * e ζ = 0 → ζ = 0 := fun ζ hζ h =>
      (mul_eq_zero.1 h).resolve_right (div_ne_zero ha (hd0 ζ hζ))
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [zero_mul] at hxy
      exact (hz y hy hxy.symm).symm
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [zero_mul] at hxy
      exact hz x hx hxy
    rw [hff x hx hx0, hff y hy hy0, div_eq_div_iff (hne x hx hx0) (hne y hy hy0)] at hxy
    have h : F y⁻¹ = F x⁻¹ := by
      have := mul_left_cancel₀ ha hxy
      linear_combination this
    exact (inv_injective (hi (hmem y hy hy0) (hmem x hx hx0) h)).symm
  · rw [(hfd 0 h0).deriv, he0, zero_mul, add_zero]
  · have hev : deriv (fun ζ => ζ * e ζ) =ᶠ[𝓝 0] fun ζ => e ζ + ζ * deriv e ζ := by
      filter_upwards [isOpen_ball.mem_nhds h0] with ζ hζ
      exact (hfd ζ hζ).deriv
    have he2 : HasDerivAt (deriv e) (deriv (deriv e) 0) 0 :=
      ((he.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h2 : HasDerivAt (fun ζ => e ζ + ζ * deriv e ζ) (deriv e 0 + (1 * deriv e 0 + 0 * deriv (deriv e) 0)) 0 :=
      (hea 0 h0).add ((hasDerivAt_id (0 : ℂ)).mul he2)
    rw [hev.deriv_eq, h2.deriv, he']
    ring

/-- The second coefficient bound: `b` is within `2‖a‖` of every omitted value. -/
lemma norm_sub_omitted_le (ha : a ≠ 0) (hd : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hi : InjOn F {z | 1 < ‖z‖})
    (hb : Tendsto (fun z => F z - a * z) (Bornology.cobounded ℂ) (𝓝 b)) {v : ℂ} (hv : v ∉ F '' {z | 1 < ‖z‖}) :
    ‖b - v‖ ≤ 2 * ‖a‖ := by
  obtain ⟨f, hfd, hfi, h0, h1, h2, -⟩ := exists_chart ha hd hi hb hv
  have h := IGBlueprint.Lib.KoebeBieberbach.secondCoeffBound_of_exterior
    IGBlueprint.Lib.KoebeAreaBound.norm_first_exterior_coefficient_le_one f hfd hfi h0 h1
  rw [h2, norm_div, norm_mul, norm_neg, div_le_iff₀ (norm_pos_iff.2 ha),
    show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  linarith

/-- The quarter theorem: omitted values are within `4‖a‖` of each other. -/
lemma norm_omitted_sub_le (ha : a ≠ 0) (hd : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hi : InjOn F {z | 1 < ‖z‖})
    (hb : Tendsto (fun z => F z - a * z) (Bornology.cobounded ℂ) (𝓝 b)) {v w : ℂ} (hv : v ∉ F '' {z | 1 < ‖z‖})
    (hw : w ∉ F '' {z | 1 < ‖z‖}) : ‖w - v‖ ≤ 4 * ‖a‖ := by
  by_contra h
  rw [not_le] at h
  obtain ⟨f, hfd, hfi, h0, h1, -, hfF⟩ := exists_chart ha hd hi hb hv
  have hwv : 0 < ‖w - v‖ := (by positivity : (0 : ℝ) ≤ 4 * ‖a‖).trans_lt h
  have hwv0 : w - v ≠ 0 := norm_pos_iff.1 hwv
  have hy : a / (w - v) ∈ ball (f 0) (‖deriv f 0‖ / 4) := by
    rw [h0, h1, mem_ball_zero_iff, norm_one, norm_div, div_lt_iff₀ hwv]
    linarith
  obtain ⟨ζ, hζ, hfζ⟩ := IGBlueprint.Lib.KoebeAreaBound.ball_subset_image_quarter hfd hfi hy
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [h0] at hfζ
    exact div_ne_zero ha hwv0 hfζ.symm
  rw [hfF ζ hζ hζ0] at hfζ
  have hF : F ζ⁻¹ - v ≠ 0 := by
    intro h'
    rw [h', div_zero] at hfζ
    exact div_ne_zero ha hwv0 hfζ.symm
  rw [div_eq_div_iff hF hwv0] at hfζ
  have h2 := mul_left_cancel₀ ha hfζ
  refine hw ⟨ζ⁻¹, ?_, by linear_combination -h2⟩
  show 1 < ‖ζ⁻¹‖
  rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 hζ0)]
  simpa using hζ

/-- Uniform expansion at infinity. -/
theorem exterior_tail {F : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0) (hd : DifferentiableOn ℂ F {z | 1 < ‖z‖})
    (hi : InjOn F {z | 1 < ‖z‖}) (hb : Tendsto (fun z => F z - a * z) (Bornology.cobounded ℂ) (𝓝 b))
    {z : ℂ} (hz : 2 ≤ ‖z‖) :
    ‖F z - a * z - b‖ ≤ 3 * ‖a‖ / ‖z‖ ∧ ‖deriv F z - a‖ ≤ 6 * ‖a‖ / ‖z‖ ^ 2 := by
  have hext : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  -- on each circle the value `F z₀` is omitted by the rescaled map
  have hcirc : ∀ z0 : ℂ, 1 < ‖z0‖ → ‖F z0 - b‖ ≤ 2 * ‖a‖ * ‖z0‖ := by
    intro z0 hz0
    set r : ℝ := ‖z0‖ with hr
    have hr0 : 0 < r := one_pos.trans hz0
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hmaps : MapsTo (fun w : ℂ => (r : ℂ) * w) {z | 1 < ‖z‖} {z | 1 < ‖z‖} := fun w hw => by
      show 1 < ‖(r : ℂ) * w‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact one_lt_mul_of_lt_of_le hz0 (le_of_lt hw)
    have hG : DifferentiableOn ℂ (fun w => F ((r : ℂ) * w)) {z | 1 < ‖z‖} :=
      hd.comp (differentiableOn_id.const_mul _) hmaps
    have hGi : InjOn (fun w => F ((r : ℂ) * w)) {z | 1 < ‖z‖} := fun x hx y hy h =>
      mul_left_cancel₀ hrc (hi (hmaps hx) (hmaps hy) h)
    have hGb : Tendsto (fun w => F ((r : ℂ) * w) - a * r * w) (Bornology.cobounded ℂ) (𝓝 b) := by
      have h := hb.comp (tendsto_mul_left_cobounded hrc)
      simpa only [Function.comp_def, mul_assoc] using h
    have hv : F z0 ∉ (fun w => F ((r : ℂ) * w)) '' {z | 1 < ‖z‖} := by
      rintro ⟨w, hw, h⟩
      have h' : (r : ℂ) * w = z0 := hi (hmaps hw) hz0 h
      have : r * ‖w‖ = r := by
        conv_rhs => rw [hr, ← h', norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have h1 : 1 < ‖w‖ := hw
      nlinarith [mul_lt_mul_of_pos_left h1 hr0]
    have h := norm_sub_omitted_le (mul_ne_zero ha hrc) hG hGi hGb hv
    rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h
    linarith
  obtain ⟨m, hm, hm0, hmF⟩ := exists_fill hd hb
  set ψ : ℂ → ℂ := fun ζ => m ζ - b with hψdef
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) := hm.sub_const b
  have hψ0 : ψ 0 = 0 := by simp [hψdef, hm0]
  have hψc : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 1 → ‖ψ ζ‖ ≤ 3 * ‖a‖ / ‖ζ‖ := by
    intro ζ hζ0 hζ
    have hζp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have h1 : 1 < ‖ζ⁻¹‖ := by rwa [norm_inv, one_lt_inv₀ hζp]
    have h := hcirc ζ⁻¹ h1
    have he : ψ ζ = (F ζ⁻¹ - b) - a * ζ⁻¹ := by simp only [hψdef, hmF ζ hζ0]; ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_inv] at *
    have : 3 * ‖a‖ / ‖ζ‖ = 2 * ‖a‖ * ‖ζ‖⁻¹ + ‖a‖ * ‖ζ‖⁻¹ := by ring
    linarith
  have hψb : ∀ ζ : ℂ, ‖ζ‖ < 1 → ‖ψ ζ‖ ≤ 3 * ‖a‖ := by
    intro ζ hζ
    have h : ∀ ρ ∈ Ioo ‖ζ‖ 1, ‖ψ ζ‖ ≤ 3 * ‖a‖ / ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := (norm_nonneg ζ).trans_lt hρ.1
      have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ.2
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) isBounded_ball
        ⟨hψ.mono (ball_subset_closedBall.trans hsub), ?_⟩ (fun x hx => ?_)
        (subset_closure (mem_ball_zero_iff.2 hρ.1))
      · rw [closure_ball _ hρ0.ne']
        exact hψ.continuousOn.mono hsub
      · rw [frontier_ball _ hρ0.ne', mem_sphere_zero_iff_norm] at hx
        have := hψc x (norm_pos_iff.1 (hx ▸ hρ0)) (hx ▸ hρ.2)
        rwa [hx] at this
    have ht : Tendsto (fun ρ : ℝ => 3 * ‖a‖ / ρ) (𝓝[<] 1) (𝓝 (3 * ‖a‖ / 1)) :=
      (tendsto_const_nhds.div tendsto_id one_ne_zero).mono_left nhdsWithin_le_nhds
    rw [div_one] at ht
    exact ge_of_tendsto ht (mem_of_superset (Ioo_mem_nhdsLT hζ) h)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (two_pos.trans_le hz)
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz0
  have hzn : ‖z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, one_div]
    exact inv_anti₀ two_pos hz
  have hzn1 : ‖z⁻¹‖ < 1 := hzn.trans_lt (by norm_num)
  have h1z : 1 < ‖z‖ := one_lt_two.trans_le hz
  have heq : ∀ w : ℂ, w ≠ 0 → ψ w⁻¹ = F w - a * w - b := fun w hw => by
    simp only [hψdef, hmF _ (inv_ne_zero hw), inv_inv]
  refine ⟨?_, ?_⟩
  · have hmaps : MapsTo ψ (ball 0 1) (closedBall (ψ 0) (3 * ‖a‖)) := fun x hx => by
      rw [hψ0, mem_closedBall_zero_iff]
      exact hψb x (mem_ball_zero_iff.1 hx)
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hψ hmaps (mem_ball_zero_iff.2 hzn1)
    rw [hψ0, dist_zero_right, dist_zero_right, div_one, heq z hz0, norm_inv] at h
    rwa [div_eq_mul_inv]
  · have hψ' : ‖deriv ψ z⁻¹‖ ≤ 6 * ‖a‖ := by
      have h : ∀ r ∈ Ioo (0 : ℝ) (1 / 2), ‖deriv ψ z⁻¹‖ ≤ 3 * ‖a‖ / r := by
        intro r hr
        have hsub : closedBall z⁻¹ r ⊆ ball (0 : ℂ) 1 := by
          intro x hx
          rw [mem_ball_zero_iff]
          rw [mem_closedBall, dist_eq_norm] at hx
          have := norm_le_norm_sub_add x z⁻¹
          linarith [hr.2]
        refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr.1
          ⟨hψ.mono (ball_subset_closedBall.trans hsub), ?_⟩ (fun x hx => ?_)
        · rw [closure_ball _ hr.1.ne']
          exact hψ.continuousOn.mono hsub
        · exact hψb x (mem_ball_zero_iff.1 (hsub (sphere_subset_closedBall hx)))
      have ht : Tendsto (fun r : ℝ => 3 * ‖a‖ / r) (𝓝[<] (1 / 2)) (𝓝 (3 * ‖a‖ / (1 / 2))) :=
        (tendsto_const_nhds.div tendsto_id (by norm_num)).mono_left nhdsWithin_le_nhds
      rw [show 3 * ‖a‖ / (1 / 2) = 6 * ‖a‖ by ring] at ht
      exact ge_of_tendsto ht (mem_of_superset (Ioo_mem_nhdsLT (by norm_num)) h)
    have hder : HasDerivAt (fun w => F w - a * w - b) (deriv F z - a) z := by
      have := ((hd.differentiableAt (hext.mem_nhds h1z)).hasDerivAt.sub
        ((hasDerivAt_id z).const_mul a)).sub_const b
      rw [mul_one] at this
      exact this
    have hder2 : HasDerivAt (fun w => ψ w⁻¹) (deriv ψ z⁻¹ * -(z ^ 2)⁻¹) z :=
      (hψ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzn1))).hasDerivAt.comp z
        (hasDerivAt_inv hz0)
    have hev : (fun w => ψ w⁻¹) =ᶠ[𝓝 z] fun w => F w - a * w - b := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      exact heq w hw
    rw [hder.unique (hder2.congr_of_eventuallyEq hev.symm), norm_mul, norm_neg, norm_inv, norm_pow,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hψ' (by positivity)

/-- The leading coefficient of an exterior map of a nondegenerate continuum does not vanish. -/
lemma coeff_ne_zero {A : Set ℂ} (hc : IsConnected A) (hn : A.Nontrivial)
    (hd : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hi : InjOn F {z | 1 < ‖z‖})
    (him : F '' {z | 1 < ‖z‖} = {w | w ∈ Aᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Aᶜ w)})
    (hb : Tendsto (fun z => F z - a * z) (Bornology.cobounded ℂ) (𝓝 b)) : a ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm, hm0, hmF⟩ := exists_fill hd hb
  replace hmF : ∀ ζ : ℂ, ζ ≠ 0 → m ζ = F ζ⁻¹ := fun ζ hζ => by rw [hmF ζ hζ, zero_mul, sub_zero]
  have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → 1 < ‖ζ⁻¹‖ := fun ζ hζ hζ0 => by
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 hζ0)]
    simpa using hζ
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hopen : ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (m '' s) := by
    rcases (hm.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with
      ⟨w, hw⟩ | h
    · exfalso
      have h2 : ((2 : ℂ)⁻¹) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      have h3 : ((3 : ℂ)⁻¹) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      have h := (hw _ h2).trans (hw _ h3).symm
      rw [hmF _ (by norm_num), hmF _ (by norm_num), inv_inv, inv_inv] at h
      have := hi (show (1 : ℝ) < ‖(2 : ℂ)‖ by norm_num) (show (1 : ℝ) < ‖(3 : ℂ)‖ by norm_num) h
      norm_num at this
    · exact h
  have hne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → m ζ ≠ b := by
    intro ζ1 hζ1 h10 h
    obtain ⟨U0, U1, hU0, hU1, h00, h11, hdis⟩ := t2_separation h10.symm
    have hO : IsOpen (m '' (U0 ∩ ball 0 1) ∩ m '' (U1 ∩ ball 0 1)) :=
      (hopen _ inter_subset_right (hU0.inter isOpen_ball)).inter
        (hopen _ inter_subset_right (hU1.inter isOpen_ball))
    have hbO : b ∈ m '' (U0 ∩ ball 0 1) ∩ m '' (U1 ∩ ball 0 1) :=
      ⟨⟨0, ⟨h00, h0⟩, hm0⟩, ⟨ζ1, ⟨h11, hζ1⟩, h⟩⟩
    obtain ⟨y, ⟨⟨x0, hx0, hy0⟩, x1, hx1, hy1⟩, hyb⟩ :=
      Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hbO))
        (self_mem_nhdsWithin : ({b}ᶜ : Set ℂ) ∈ 𝓝[≠] b))
    have hx00 : x0 ≠ 0 := by
      rintro rfl
      exact hyb (hy0.symm.trans hm0)
    have hx10 : x1 ≠ 0 := by
      rintro rfl
      exact hyb (hy1.symm.trans hm0)
    rw [hmF _ hx00] at hy0
    rw [hmF _ hx10] at hy1
    have := inv_injective (hi (hmem x0 hx0.2 hx00) (hmem x1 hx1.2 hx10) (hy0.trans hy1.symm))
    exact hdis.le_bot ⟨hx0.1, this ▸ hx1.1⟩
  obtain ⟨ε, hε, hεm⟩ := Metric.isOpen_iff.1 (hopen _ Subset.rfl isOpen_ball) b ⟨0, h0, hm0⟩
  have hU : ∀ y ∈ ball b ε, y ≠ b → y ∈ F '' {z | 1 < ‖z‖} := by
    intro y hy hyb
    obtain ⟨x, hx, rfl⟩ := hεm hy
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hyb hm0
    exact ⟨x⁻¹, hmem x hx hx0, (hmF x hx0).symm⟩
  have hbA : b ∈ A := by
    by_contra hbA
    have hsub : ball b ε ⊆ Aᶜ := fun y hy => by
      rcases eq_or_ne y b with rfl | hyb
      · exact hbA
      · have := hU y hy hyb
        rw [him] at this
        exact this.1
    obtain ⟨y, hy, hyb⟩ := Filter.nonempty_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b hε)) (self_mem_nhdsWithin : ({b}ᶜ : Set ℂ) ∈ 𝓝[≠] b))
    have hyU := hU y hy hyb
    rw [him] at hyU
    have hbc : b ∈ connectedComponentIn Aᶜ y :=
      (convex_ball b ε).isPreconnected.subset_connectedComponentIn hy hsub (mem_ball_self hε)
    have : b ∈ F '' {z | 1 < ‖z‖} := by
      rw [him]
      exact ⟨hbA, by rw [← connectedComponentIn_eq hbc]; exact hyU.2⟩
    obtain ⟨z, hz, hzb⟩ := this
    have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
    refine hne z⁻¹ ?_ (inv_ne_zero hz0) (by rw [hmF _ (inv_ne_zero hz0), inv_inv, hzb])
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hiso : ∀ y ∈ A, y ∈ ball b ε → y = b := fun y hy hyε => by
    by_contra hyb
    have := hU y hyε hyb
    rw [him] at this
    exact this.1 hy
  have hsub : A ⊆ ball b (ε / 2) := by
    refine hc.isPreconnected.subset_left_of_subset_union (v := (closedBall b (ε / 2))ᶜ) isOpen_ball
      isClosed_closedBall.isOpen_compl ?_ (fun y hy => ?_) ⟨b, hbA, mem_ball_self (half_pos hε)⟩
    · exact disjoint_compl_right.mono_left ball_subset_closedBall
    · by_cases h : y ∈ closedBall b (ε / 2)
      · have := hiso y hy (closedBall_subset_ball (half_lt_self hε) h)
        exact Or.inl (this ▸ mem_ball_self (half_pos hε))
      · exact Or.inr h
  obtain ⟨y, hy, hyb⟩ := hn.exists_ne b
  exact hyb (hiso y hy (ball_subset_ball (half_le_self hε.le) (hsub hy)))

/-- The inverse of a univalent function is holomorphic on the image. -/
lemma differentiableAt_invFunOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) {z0 : ℂ} (hz0 : z0 ∈ U) : DifferentiableAt ℂ (invFunOn f U) (f z0) := by
  have han : AnalyticAt ℂ f z0 := hf.analyticAt (hU.mem_nhds hz0)
  have hs : HasStrictDerivAt f (deriv f z0) z0 := han.hasStrictDerivAt
  have hne : deriv f z0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hU hf hi hz0
  set loc := hs.localInverse f (deriv f z0) z0 hne with hloc
  have h1 : ∀ᶠ y in 𝓝 (f z0), f (loc y) = y := (hs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have h2 : Tendsto loc (𝓝 (f z0)) (𝓝 z0) := (hs.hasStrictFDerivAt_equiv hne).localInverse_tendsto
  have h3 : invFunOn f U =ᶠ[𝓝 (f z0)] loc := by
    filter_upwards [h1, h2 (hU.mem_nhds hz0)] with y hy hyU
    have hex : ∃ x ∈ U, f x = y := ⟨loc y, hyU, hy⟩
    exact hi (invFunOn_mem hex) hyU ((invFunOn_eq hex).trans hy.symm)
  exact (hs.to_localInverse hne).hasDerivAt.differentiableAt.congr_of_eventuallyEq h3

/-- eq:cap. An exterior map `F z = a z + b + o(1)` of a continuum: capacity `‖a‖` and diameter are comparable,
and `b` is within `2‖a‖` of every point. -/
theorem exterior_cap_diam {A : Set ℂ} (hA : IsCompact A) (hc : IsConnected A) (hn : A.Nontrivial)
    {F : ℂ → ℂ} {a b : ℂ} (hd : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hi : InjOn F {z | 1 < ‖z‖})
    (him : F '' {z | 1 < ‖z‖} = {w | w ∈ Aᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Aᶜ w)})
    (hb : Tendsto (fun z => F z - a * z) (Bornology.cobounded ℂ) (𝓝 b)) :
    ‖a‖ ≤ Metric.diam A ∧ Metric.diam A ≤ 4 * ‖a‖ ∧ ∀ v ∈ A, ‖b - v‖ ≤ 2 * ‖a‖ := by
  have ha : a ≠ 0 := coeff_ne_zero hc hn hd hi him hb
  have homit : ∀ v ∈ A, v ∉ F '' {z | 1 < ‖z‖} := fun v hv h => by
    rw [him] at h
    exact h.1 hv
  refine ⟨?_, diam_le_of_forall_dist_le (by positivity) fun w hw v hv => ?_,
    fun v hv => norm_sub_omitted_le ha hd hi hb (homit v hv)⟩
  swap
  · rw [dist_eq_norm]
    exact norm_omitted_sub_le ha hd hi hb (homit v hv) (homit w hw)
  obtain ⟨v, hv⟩ := hc.nonempty
  set d := Metric.diam A with hddef
  have hdist : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d := fun x hx y hy => dist_le_diam_of_mem hA.isBounded hx hy
  have hd0 : 0 < d := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    exact (dist_pos.2 hxy).trans_le (hdist x hx y hy)
  obtain ⟨f, hfd, hfi, h0, h1, -, hfF⟩ := exists_chart ha hd hi hb (homit v hv)
  set ρ := ‖a‖ / d with hρ
  have hρ0 : 0 < ρ := div_pos (norm_pos_iff.2 ha) hd0
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsurj : ball (0 : ℂ) ρ ⊆ f '' ball 0 1 := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, h0m, h0⟩
    rw [mem_ball_zero_iff] at hy
    set w := v + a / y with hw
    have hwv : d < ‖w - v‖ := by
      rw [hw, add_sub_cancel_left, norm_div, lt_div_iff₀ (norm_pos_iff.2 hy0), mul_comm]
      exact (lt_div_iff₀ hd0).1 hy
    set S : Set ℂ := (fun t : ℝ => v + (t : ℂ) * (w - v)) '' Ici 1 with hS
    have hwS : w ∈ S := ⟨1, self_mem_Ici, by simp⟩
    have hnorm : ∀ t : ℝ, 1 ≤ t → ‖(t : ℂ) * (w - v)‖ = t * ‖w - v‖ := fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht)]
    have hSA : S ⊆ Aᶜ := by
      rintro x ⟨t, ht, rfl⟩ hx
      have h := hdist _ hx v hv
      rw [dist_eq_norm, add_sub_cancel_left, hnorm t ht] at h
      exact absurd (hwv.trans_le (le_mul_of_one_le_left (norm_nonneg _) ht)) (not_lt.2 h)
    have hSc : IsPreconnected S := isPreconnected_Ici.image _ (by fun_prop)
    have hwF : w ∈ F '' {z | 1 < ‖z‖} := by
      rw [him]
      refine ⟨hSA hwS, fun hbd => ?_⟩
      obtain ⟨R, hR⟩ := (hbd.subset (hSc.subset_connectedComponentIn hwS hSA)).exists_norm_le
      have hwvpos : 0 < ‖w - v‖ := hd0.trans hwv
      set t : ℝ := max 1 ((R + ‖v‖ + 1) / ‖w - v‖) with ht
      have ht1 : 1 ≤ t := le_max_left _ _
      have h := hR _ ⟨t, ht1, rfl⟩
      have h2 : R + ‖v‖ + 1 ≤ t * ‖w - v‖ := (div_le_iff₀ hwvpos).1 (le_max_right _ _)
      have h3 := norm_sub_le (v + (t : ℂ) * (w - v)) v
      rw [add_sub_cancel_left, hnorm t ht1] at h3
      linarith
    obtain ⟨z, hz, hzw⟩ := hwF
    have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
    have hzm : z⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ hz
    refine ⟨z⁻¹, hzm, ?_⟩
    rw [hfF _ hzm (inv_ne_zero hz0), inv_inv, hzw, hw, add_sub_cancel_left, div_div_cancel₀ ha]
  set g := invFunOn f (ball (0 : ℂ) 1) with hg
  have hg0 : g 0 = 0 := by
    have := hfi.leftInvOn_invFunOn h0m
    rwa [h0] at this
  have hgd : DifferentiableOn ℂ g (ball 0 ρ) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hsurj hy
    exact (differentiableAt_invFunOn isOpen_ball hfd hfi hx).differentiableWithinAt
  have hgm : MapsTo g (ball 0 ρ) (closedBall (g 0) 1) := fun y hy => by
    rw [hg0]
    exact ball_subset_closedBall (invFunOn_mem (hsurj hy))
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball hgd hgm hρ0
  have hg' : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (ball_mem_nhds 0 hρ0)).hasDerivAt
  have hf' : HasDerivAt f 1 (g 0) := by
    rw [hg0, ← h1]
    exact (hfd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hfg : (fun y => f (g y)) =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with y hy
    exact invFunOn_eq (hsurj hy)
  have hone : deriv g 0 = 1 := by
    have h2 := (hf'.comp (0 : ℂ) hg').congr_of_eventuallyEq hfg.symm
    rw [one_mul] at h2
    exact h2.unique (hasDerivAt_id 0)
  rw [hone, norm_one, le_div_iff₀ hρ0, one_mul, hρ, div_le_one hd0] at h
  exact h

end MoT.Pf.S22_G1
