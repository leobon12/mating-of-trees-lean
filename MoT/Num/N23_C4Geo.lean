import MoT.Num.N23_C4Ext
import MoT.Num.N23_C4Sine
import MoT.Num.N23_C4Meas
import MoT.Num.N23_C4Time

/-! # Radii and distances along one path

For a fixed driving function: the radius `slitRad` and the distance to the boundary differ by constant factors (`slitDist_le`,
`slitRad_le_slitDist`), the number `pairR` of two points is small as soon as one radius is small (`pairR_small`), the radius falls
with time (`logCR_anti`), and when both radii have become small there was a time at which one of the two points had a small sine
while one of the radii was already small (`exists_small_sine`). -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter
open scoped Topology ComplexConjugate

namespace MoT.N23

open QuantumZipper QuantumZipper.Thm18Asm MoT.N23.C4Sine

theorem pairR_comm (z w : ℂ) : pairR z w = pairR w z := by
  unfold pairR
  rw [norm_sub_rev z w, mul_comm z.im]
  congr 2
  rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev]

/-- If the disc of radius `r` about `z` lies in `Ω` and `g` maps `Ω` conformally onto the half-plane, then `r` is at most twice the
radius `Im g(z) / |g'(z)|`. -/
theorem le_two_radius {Ω : Set ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Ω) (hb : BijOn g Ω {u | 0 < u.im}) (hΩ : IsOpen Ω) {z : ℂ}
    {r : ℝ} (hr : 0 < r) (h : ball z r ⊆ Ω) : r ≤ 2 * ((g z).im / ‖deriv g z‖) := by
  set φ : ℂ → ℂ := fun x => z + r * x with hφ
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hφd : ∀ x, HasDerivAt φ (r : ℂ) x := fun x => by
    have h0 := (((hasDerivAt_id x).const_mul (r : ℂ)).const_add z).congr_deriv (mul_one (r : ℂ))
    exact h0
  have hφb : BijOn φ (φ ⁻¹' Ω) Ω := by
    refine ⟨fun x hx => hx, fun x _ y _ hxy => ?_, fun y hy => ⟨(y - z) / r, ?_, ?_⟩⟩
    · exact mul_left_cancel₀ hrc (add_left_cancel hxy)
    · show z + r * ((y - z) / r) ∈ Ω
      rw [mul_div_cancel₀ _ hrc]; simpa using hy
    · show z + r * ((y - z) / r) = y
      rw [mul_div_cancel₀ _ hrc]; ring
  have hsub : ball (0 : ℂ) 1 ⊆ φ ⁻¹' Ω := fun x hx => h <| by
    rw [mem_ball_zero_iff] at hx
    rw [mem_ball, dist_eq_norm, hφ]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  have hz : z ∈ Ω := h (mem_ball_self hr)
  have h0 : φ 0 = z := by simp [hφ]
  have h1 := half_le_slitRad_zero (D := φ ⁻¹' Ω) (f := g ∘ φ) (z := 0)
    (hg.comp (fun x _ => (hφd x).differentiableAt.differentiableWithinAt) fun x hx => hx) (hb.comp hφb) hsub
  have h2 : HasDerivAt g (deriv g (φ 0)) (φ 0) := by
    rw [h0]; exact (hg.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
  have h3 : deriv (g ∘ φ) 0 = deriv g z * r := by rw [(h2.comp 0 (hφd 0)).deriv, h0]
  rw [h3, Function.comp_apply, h0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← div_div,
    div_le_div_iff₀ (by norm_num) hr] at h1
  linarith

section

variable {D : Set ℂ} {f : ℂ → ℂ} {U : ℝ → ℝ} {t : ℝ}

/-- The radius is `Im F(z) / |F'(z)|` for the map `F` of what is left of `D` onto the half-plane. -/
theorem slitRad_eq_im (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U)
    (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ D) (hzt : f z ∉ fwdHull U t) :
    slitRad f U z t = (fwdMap U t (f z)).im / ‖deriv (fun x => fwdMap U t (f x)) z‖ := by
  have hfz : f z ∈ H \ fwdHull U t := ⟨hfb.mapsTo hz, hzt⟩
  have hZ : 0 < (fwdMap U t (f z)).im := FwdHolo.mapsTo_fwdMap hU ht hfz
  have h1 : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hD.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt (fun x => fwdMap U t (f x)) _ z := (FwdHolo.hasDerivAt_fwdMap hU ht hfz).comp z h1
  rw [h2.deriv, norm_mul, Complex.norm_exp, slitRad, FwdClock.fwdLogCR, Real.exp_sub, Real.exp_log hZ, div_div]

theorem mem_slitDom (hfb : BijOn f D {u | 0 < u.im}) {z : ℂ} (hz : z ∈ D) (hzt : f z ∉ fwdHull U t) : z ∈ slitDom D f U t :=
  ⟨hz, hfb.mapsTo hz, hzt⟩

theorem slitRad_pos (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) {z : ℂ} (hz : z ∈ D) :
    0 < slitRad f U z t :=
  div_pos (Real.exp_pos _) (norm_pos_iff.2 (CA.Koebe.deriv_ne_zero_of_injOn hD hf hfb.injOn hz))

/-- The distance to the boundary is at most twice the radius; in particular there is a boundary. -/
theorem slitDist_le (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U)
    (hU0 : U 0 = 0) (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ D) (hzt : f z ∉ fwdHull U t) :
    (slitDom D f U t)ᶜ.Nonempty ∧ slitDist D f U z t ≤ 2 * slitRad f U z t := by
  have hpos : 0 < slitRad f U z t := slitRad_pos hD hf hfb hz
  have key : ∀ r : ℝ, 2 * slitRad f U z t < r → ∃ p ∈ (slitDom D f U t)ᶜ, dist z p < r := fun r hr => by
    by_contra hcon
    push Not at hcon
    have hsub : ball z r ⊆ slitDom D f U t := fun p hp => by
      by_contra h
      have := hcon p h
      rw [mem_ball, dist_comm] at hp
      linarith
    have h1 := le_two_radius (differentiableOn_slit hU hf ht) (bijOn_slit hU hU0 hfb ht) (isOpen_slitDom hU hD hf ht)
      (by linarith) hsub
    rw [← slitRad_eq_im hD hf hfb hU ht hz hzt] at h1
    linarith
  refine ⟨?_, le_of_forall_gt_imp_ge_of_dense fun r hr => ?_⟩
  · obtain ⟨p, hp, -⟩ := key (2 * slitRad f U z t + 1) (by linarith)
    exact ⟨p, hp⟩
  · obtain ⟨p, hp, h1⟩ := key r hr
    exact (infDist_le_dist_of_mem hp).trans h1.le

/-- The radius is at most `48` times the distance to the boundary. -/
theorem slitRad_le_slitDist (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U)
    (hU0 : U 0 = 0) (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ D) (hzt : f z ∉ fwdHull U t) :
    slitRad f U z t ≤ 48 * slitDist D f U z t := by
  obtain ⟨p, hp, h1⟩ := (isOpen_slitDom hU hD hf ht).isClosed_compl.exists_infDist_eq_dist (slitDist_le hD hf hfb hU hU0 ht hz hzt).1 z
  rw [slitDist, h1]
  refine FarB4.slitRad_le hD hf hfb hU hU0 ht hz hzt fun hpD => ?_
  by_contra h
  exact hp (mem_slitDom hfb hpD h)

/-- `pairR` is small as soon as one of the two radii is small. -/
theorem pairR_small (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U)
    (hU0 : U 0 = 0) (ht : 0 ≤ t) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) (hal : Alive U (f z) (f w) t) {s : ℝ} (hs : 0 < s)
    (hzw : 8 * s ≤ ‖z - w‖) (h : slitRad f U z t ≤ s ∨ slitRad f U w t ≤ s) :
    pairR (fwdMap U t (f z)) (fwdMap U t (f w)) ≤ 2 * (2 * s / ‖z - w‖) ^ (1 / 2 : ℝ) := by
  have aux : ∀ a ∈ D, ∀ b ∈ D, f a ∉ fwdHull U t → f b ∉ fwdHull U t → 8 * s ≤ ‖a - b‖ → slitRad f U a t ≤ s →
      pairR (fwdMap U t (f a)) (fwdMap U t (f b)) ≤ 2 * (2 * s / ‖a - b‖) ^ (1 / 2 : ℝ) := fun a ha b hb ha' hb' hab h => by
    obtain ⟨h1, h2⟩ := slitDist_le hD hf hfb hU hU0 ht ha ha'
    exact pairR_le (g := fun x => fwdMap U t (f x)) (isOpen_slitDom hU hD hf ht) h1 (differentiableOn_slit hU hf ht)
      (bijOn_slit hU hU0 hfb ht) (mem_slitDom hfb ha ha') (mem_slitDom hfb hb hb') (by positivity) (h2.trans (by linarith)) (by linarith)
  rcases h with h | h
  · exact aux z hz w hw hal.1 hal.2 hzw h
  · rw [pairR_comm, norm_sub_rev]
    exact aux w hw z hz hal.2 hal.1 (by rwa [norm_sub_rev]) h

/-- The logarithm of the radius falls with time, as long as the point is not swallowed. -/
theorem logCR_anti (hU : Continuous U) {a : ℂ} (ha : 0 < a.im) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hat : a ∉ fwdHull U t) :
    FwdClock.fwdLogCR U t a ≤ FwdClock.fwdLogCR U s a := by
  have hsol := exists_isForwardSol_of_not_mem_fwdHull (hs.trans hst) ha hat
  have hder := fun r hr => FwdClock.hasDerivWithinAt_fwdLogCR hU ha hsol (t := r) hr
  have h1 : AntitoneOn (fun r => FwdClock.fwdLogCR U r a) (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (fun r hr => (hder r hr).continuousWithinAt) (fun r hr => ?_) fun r hr => ?_
    · exact (((hder r (interior_subset hr)).hasDerivAt (mem_interior_iff_mem_nhds.1 hr)).differentiableAt).differentiableWithinAt
    · rw [((hder r (interior_subset hr)).hasDerivAt (mem_interior_iff_mem_nhds.1 hr)).deriv]
      have : 0 ≤ 4 * (fwdMap U r a).im ^ 2 / ‖fwdMap U r a‖ ^ 4 := by positivity
      have h3 : -4 * (fwdMap U r a).im ^ 2 / ‖fwdMap U r a‖ ^ 4 = -(4 * (fwdMap U r a).im ^ 2 / ‖fwdMap U r a‖ ^ 4) := by ring
      rw [h3]; linarith
  exact h1 ⟨hs, hst⟩ ⟨hs.trans hst, le_rfl⟩ hst

theorem slitRad_anti_alive (hU : Continuous U) {z : ℂ} (ha : 0 < (f z).im) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hat : f z ∉ fwdHull U t) : slitRad f U z t ≤ slitRad f U z s :=
  div_le_div_of_nonneg_right (Real.exp_le_exp.2 (logCR_anti hU ha hs hst hat)) (norm_nonneg _)

/-- At the first time at which `ℓ` is at most `b`, it is not below `b`. -/
theorem le_logCR_first (hU : Continuous U) {a : ℂ} (ha : 0 < a.im) {b r : ℝ} (hr : 0 ≤ r) (har : a ∉ fwdHull U r)
    (h0 : b < FwdClock.fwdLogCR U 0 a) (h : ∀ s : ℝ, 0 ≤ s → s < r → b < FwdClock.fwdLogCR U s a) : b ≤ FwdClock.fwdLogCR U r a := by
  rcases hr.eq_or_lt with h1 | h1
  · rw [← h1]; exact h0.le
  obtain ⟨T', hT', -, hc⟩ := state1_continuousOn hU ha hr har
  have h2 : ContinuousWithinAt (fun t => FwdClock.fwdLogCR U t a) (Ico 0 r) r :=
    ((continuous_snd.comp_continuousOn hc) r ⟨hr, hT'.le⟩).mono fun s hs => ⟨hs.1, hs.2.le.trans hT'.le⟩
  have h3 : (𝓝[Ico 0 r] r).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h1.ne]
    exact ⟨hr, le_rfl⟩
  exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun s hs => (h s hs.1 hs.2).le)

/-- **Case A along one path.** If both radii are at most `c₁` at time `T`, then at some time before, one of the two points has a small
sine, and one of the two radii is at most `96 c₁`. -/
theorem exists_small_sine : ∃ C : ℝ, 0 < C ∧ ∀ {D : Set ℂ} {f : ℂ → ℂ} {z w : ℂ} {U : ℝ → ℝ}, TwoPoints D f z w → G1zDrvGood U →
    ∀ {c₁ T : ℝ}, 0 < c₁ → 4 * c₁ ≤ 1 → 8 * c₁ ≤ ‖z - w‖ → 0 ≤ T → Alive U (f z) (f w) T → slitRad f U z T ≤ c₁ → slitRad f U w T ≤ c₁ →
    ∃ t ∈ Icc 0 T, (sine (fwdMap U t (f z)) ≤ C * (2 * c₁ / ‖z - w‖) ^ (1 / 8 : ℝ) ∨
        sine (fwdMap U t (f w)) ≤ C * (2 * c₁ / ‖z - w‖) ^ (1 / 8 : ℝ)) ∧
      (slitRad f U z t ≤ 96 * c₁ ∨ slitRad f U w t ≤ 96 * c₁) := by
  obtain ⟨C, hC, hsm⟩ := small_sine_before
  refine ⟨C, hC, ?_⟩
  intro D f z w U h hU c₁ T hc hc4 hd hT hal hz hw
  have hzD : z ∈ D := h.left (mem_ball_self one_pos)
  have hwD : w ∈ D := h.right (mem_ball_self one_pos)
  have hUc := hU.1
  have hU0 := hU.2.1
  have hal0 : Alive U (f z) (f w) 0 := hal.mono hT
  have hsl0 : slitDom D f U 0 = D := by
    refine Subset.antisymm inter_subset_left fun x hx => ⟨hx, h.bij.mapsTo hx, fun hh => ?_⟩
    have := swallowTime_pos hUc (h.bij.mapsTo hx)
    have h2 : swallowTime U (f x) ≤ ENNReal.ofReal 0 := hh.2
    rw [ENNReal.ofReal_zero] at h2
    exact absurd this (not_lt.2 h2)
  have hstart : ∀ a ∈ D, ball a 1 ⊆ D → f a ∉ fwdHull U 0 → 2 * c₁ < slitDist D f U a 0 := fun a ha hb ha0 => by
    have h1 := (slitDist_le h.isOpen h.holo h.bij hUc hU0 le_rfl ha ha0).1
    have h2 : (1 : ℝ) ≤ slitDist D f U a 0 := by
      refine (le_infDist h1).2 fun p hp => ?_
      by_contra hlt
      push Not at hlt
      exact hp (by rw [hsl0]; exact hb (by rwa [mem_ball, dist_comm]))
    linarith
  obtain ⟨t, ht, h1, h2⟩ := hsm U hU D f h.isOpen h.holo h.bij z w (2 * c₁) T (mem_slitDom h.bij hzD hal.1)
    (mem_slitDom h.bij hwD hal.2) (by positivity) (by linarith) hT (hstart z hzD h.left hal0.1) (hstart w hwD h.right hal0.2)
    ((slitDist_le h.isOpen h.holo h.bij hUc hU0 hT hzD hal.1).2.trans (by linarith))
    ((slitDist_le h.isOpen h.holo h.bij hUc hU0 hT hwD hal.2).2.trans (by linarith))
  have halt := hal.mono ht.2
  refine ⟨t, ht, min_le_iff.1 h1, h2.imp (fun h3 => ?_) fun h3 => ?_⟩
  · exact (slitRad_le_slitDist h.isOpen h.holo h.bij hUc hU0 ht.1 hzD halt.1).trans (by linarith)
  · exact (slitRad_le_slitDist h.isOpen h.holo h.bij hUc hU0 ht.1 hwD halt.2).trans (by linarith)

end

end MoT.N23
