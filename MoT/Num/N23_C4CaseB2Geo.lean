import MoT.Num.N23_C4Sine
import MoT.Num.N23_C4Meas
import MoT.Num.N23_C4Drift
import QuantumZipper.Proofs.Thm11.AddendumAreaBound

/-! # Case B, the error: the geometry

Deterministic facts about what is left of the domain at a time. The radius `slitRad` and the distance to the complement differ
by at most the factor two. Meeting a small disc is the same as coming that close. The logarithm of the conformal radius
decreases, is at least a level at the first time it gets there, and falls by a definite amount when the distance falls by a
definite factor. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter
open scoped Real Topology NNReal

namespace MoT.N23

open QuantumZipper QuantumZipper.Thm18Asm C4Sine

variable {D : Set ℂ} {f : ℂ → ℂ} {U : ℝ → ℝ}

/-- **Koebe's bound with a radius**: a conformal map of `Ω` onto the half-plane and a disc of radius `s` in `Ω`. -/
theorem b2_half {Ω : Set ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Ω) (hb : BijOn g Ω H) {x : ℂ} {s : ℝ} (hs : 0 < s)
    (hball : ball x s ⊆ Ω) : s / 2 ≤ (g x).im / ‖deriv g x‖ := by
  set A : ℂ → ℂ := fun y => x + (s : ℂ) * (y - x) with hA
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hAx : A x = x := by simp [hA]
  have hAd : ∀ y, HasDerivAt A (s : ℂ) y := fun y => by
    simpa [hA] using (((hasDerivAt_id y).sub_const x).const_mul (s : ℂ)).const_add x
  have hk : DifferentiableOn ℂ (g ∘ A) (A ⁻¹' Ω) :=
    hg.comp (fun y _ => (hAd y).differentiableAt.differentiableWithinAt) fun y hy => hy
  have hkb : BijOn (g ∘ A) (A ⁻¹' Ω) H := by
    refine ⟨fun y hy => hb.mapsTo hy, fun y hy y' hy' h => ?_, fun v hv => ?_⟩
    · have h1 : A y = A y' := hb.injOn hy hy' h
      have h2 : (s : ℂ) * (y - x) = (s : ℂ) * (y' - x) := add_left_cancel h1
      exact sub_left_injective (mul_left_cancel₀ hsc h2)
    · obtain ⟨a, ha, rfl⟩ := hb.surjOn hv
      have h1 : A (x + (a - x) / s) = a := by
        show x + (s : ℂ) * (x + (a - x) / s - x) = a
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hsc, add_sub_cancel]
      exact ⟨x + (a - x) / s, show A _ ∈ Ω by rw [h1]; exact ha, show g (A _) = g a by rw [h1]⟩
  have h1 : ball x 1 ⊆ A ⁻¹' Ω := by
    intro y hy
    refine hball ?_
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have e : A y - x = (s : ℂ) * (y - x) := by simp [hA]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs hy
  have h2 := half_le_slitRad_zero hk hkb h1
  have hgd : HasDerivAt g (deriv g x) (A x) := by
    rw [hAx]
    exact (hg.differentiableAt (Filter.mem_of_superset (ball_mem_nhds x hs) hball)).hasDerivAt
  have h3 := hgd.comp x (hAd x)
  rw [h3.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at h2
  rw [Function.comp_apply, hAx, ← div_div, le_div_iff₀ hs] at h2
  linarith

theorem b2_compl_D (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) : (Dᶜ : Set ℂ).Nonempty := by
  by_contra hn
  have hD : D = univ := by
    rw [nonempty_compl, not_not] at hn
    exact hn
  have h : ∀ s : ℝ, 0 < s → s / 2 ≤ (f 0).im / ‖deriv f 0‖ := fun s hs =>
    b2_half hf hb (x := 0) hs (by rw [hD]; exact subset_univ _)
  have h1 := h (2 * |(f 0).im / ‖deriv f 0‖| + 2) (by positivity)
  have := le_abs_self ((f 0).im / ‖deriv f 0‖)
  linarith

theorem b2_compl (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) (t : ℝ) : (slitDom D f U t)ᶜ.Nonempty :=
  (b2_compl_D hf hb).mono (compl_subset_compl.2 inter_subset_left)

/-- The radius in terms of the map of what is left of the domain. -/
theorem b2_rad (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) (hU : Continuous U) {t : ℝ} (ht : 0 ≤ t)
    {x : ℂ} (hx : x ∈ slitDom D f U t) :
    0 < ‖deriv (fun y => fwdMap U t (f y)) x‖ ∧
      slitRad f U x t = (fwdMap U t (f x)).im / ‖deriv (fun y => fwdMap U t (f y)) x‖ := by
  have hfx : DifferentiableAt ℂ f x := hf.differentiableAt (hD.mem_nhds hx.1)
  have h1 := FwdHolo.hasDerivAt_fwdMap hU ht hx.2
  have h2 : HasDerivAt (fun y => fwdMap U t (f y)) (Complex.exp (logDerivFwd U t (f x)) * deriv f x) x :=
    h1.comp x hfx.hasDerivAt
  have h3 : deriv f x ≠ 0 := CA.Koebe.deriv_ne_zero_of_injOn hD hf hb.injOn hx.1
  have him : 0 < (fwdMap U t (f x)).im := FwdHolo.mapsTo_fwdMap hU ht hx.2
  rw [h2.deriv, norm_mul, Complex.norm_exp]
  refine ⟨mul_pos (Real.exp_pos _) (norm_pos_iff.2 h3), ?_⟩
  rw [slitRad, FwdClock.fwdLogCR, Real.exp_sub, Real.exp_log him, div_div]

/-- The radius is at most twice the distance to the complement. -/
theorem b2_rad_le (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) (hU : Continuous U) (hU0 : U 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ slitDom D f U t) : slitRad f U x t ≤ 2 * slitDist D f U x t := by
  have hO := isOpen_slitDom hU hD hf ht
  have hg := differentiableOn_slit (D := D) hU hf ht
  have hgb := bijOn_slit hU hU0 hb ht
  obtain ⟨ψ, hψb, hψ, hl, -⟩ := C4Sine.exists_inverse hO hg hgb
  have hv : fwdMap U t (f x) ∈ H := hgb.mapsTo hx
  have h := C4Sine.norm_deriv_le (b2_compl hf hb t) hψ hψb hv
  have hψx : ψ (fwdMap U t (f x)) = x := hl hx
  rw [hψx] at h
  have h1 : HasDerivAt ψ (deriv ψ (fwdMap U t (f x))) (fwdMap U t (f x)) :=
    (hψ.differentiableAt (C4Sine.isOpen_H.mem_nhds hv)).hasDerivAt
  have h2 := (hg.differentiableAt (hO.mem_nhds hx)).hasDerivAt
  have h3 := h1.comp x h2
  have h4 : HasDerivAt (ψ ∘ fun y => fwdMap U t (f y)) 1 x :=
    (hasDerivAt_id x).congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => hl hy)
  have h5 := congrArg (‖·‖) (h3.unique h4)
  rw [norm_mul, norm_one] at h5
  have h6 := b2_rad hD hf hb hU ht hx
  have e : ‖deriv ψ (fwdMap U t (f x))‖ = 1 / ‖deriv (fun y => fwdMap U t (f y)) x‖ := (eq_div_iff h6.1.ne').2 h5
  rw [e, one_div_mul_eq_div, ← h6.2] at h
  exact h

/-- The distance to the complement is at most twice the radius. -/
theorem b2_dist_le (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) (hU : Continuous U) (hU0 : U 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ slitDom D f U t) : slitDist D f U x t ≤ 2 * slitRad f U x t := by
  have hO := isOpen_slitDom hU hD hf ht
  have hg := differentiableOn_slit (D := D) hU hf ht
  have hgb := bijOn_slit hU hU0 hb ht
  have hs : 0 < slitDist D f U x t :=
    (hO.isClosed_compl.notMem_iff_infDist_pos (b2_compl hf hb t)).1 fun h => h hx
  have h := b2_half hg hgb hs ball_infDist_compl_subset
  rw [← (b2_rad hD hf hb hU ht hx).2] at h
  linarith

theorem b2_slitDom_zero (hG : G1zDrvGood U) (hb : BijOn f D H) : slitDom D f U 0 = D := by
  ext x
  refine ⟨fun h => h.1, fun h => ⟨h, hb.mapsTo h, ?_⟩⟩
  rw [hG.2.2.2.2 0 le_rfl, Ioc_self, image_empty]
  exact notMem_empty _

theorem b2_one_le_dist (hG : G1zDrvGood U) (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) {z : ℂ} (hz : ball z 1 ⊆ D) :
    1 ≤ slitDist D f U z 0 := by
  rw [slitDist, b2_slitDom_zero hG hb]
  exact (le_infDist (b2_compl_D hf hb)).2 fun y hy => not_lt.1 fun h => hy (hz (mem_ball'.2 h))

/-- **Coming close is meeting the disc.** -/
theorem b2_dist_lt_iff (hG : G1zDrvGood U) (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) {z : ℂ} (hz : ball z 1 ⊆ D)
    {s t : ℝ} (hs : s ≤ 1) (ht : 0 ≤ t) : slitDist D f U z t < s ↔ HitsBy D f U z s t := by
  have hh := hG.2.2.2.2 t ht
  rw [slitDist, infDist_lt_iff (b2_compl hf hb t)]
  constructor
  · rintro ⟨x, hx, hxs⟩
    have hxb : x ∈ ball z s := mem_ball'.2 hxs
    have hxD : x ∈ D := hz (ball_subset_ball hs hxb)
    have h1 : f x ∈ fwdHull U t := by
      by_contra h
      exact hx ⟨hxD, hb.mapsTo hxD, h⟩
    rw [hh] at h1
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨f x, ⟨x, ⟨hxb, hxD⟩, rfl⟩, ⟨u, ⟨hu.1.le, hu.2⟩, e⟩⟩
  · rintro ⟨y, ⟨x, ⟨hxb, hxD⟩, rfl⟩, u, hu, e⟩
    refine ⟨x, fun h => ?_, mem_ball'.1 hxb⟩
    have hu0 : 0 < u := by
      refine hu.1.lt_of_ne fun h0 => ?_
      rw [← h0, hG.2.2.2.1.1] at e
      have h1 : 0 < (f x).im := hb.mapsTo hxD
      rw [← e, Complex.zero_im] at h1
      exact lt_irrefl _ h1
    exact h.2.2 (by rw [hh]; exact ⟨u, ⟨hu0, hu.2⟩, e⟩)

theorem b2_hits_iff (z : ℂ) (e : ℝ) : Hits D f U z e ↔ ∃ t : ℝ, 0 ≤ t ∧ HitsBy D f U z e t := by
  constructor
  · rintro ⟨y, hy, u, hu, h⟩
    exact ⟨u, hu, y, hy, u, ⟨hu, le_rfl⟩, h⟩
  · rintro ⟨t, -, y, hy, u, hu, h⟩
    exact ⟨y, hy, u, hu.1, h⟩

/-- The two points are far from each other in the half-plane when one of them is close to the boundary. -/
theorem b2_pairR (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) (hU : Continuous U) (hU0 : U 0 = 0)
    {z w : ℂ} {t s : ℝ} (ht : 0 ≤ t) (hz : z ∈ slitDom D f U t) (hw : w ∈ slitDom D f U t) (hs : 0 < s)
    (hd : slitDist D f U z t ≤ s) (h4 : 4 * s ≤ ‖z - w‖) :
    pairR (fwdMap U t (f z)) (fwdMap U t (f w)) ≤ 2 * (s / ‖z - w‖) ^ (1 / 2 : ℝ) :=
  C4Sine.pairR_le (isOpen_slitDom hU hD hf ht) (b2_compl hf hb t) (differentiableOn_slit hU hf ht)
    (bijOn_slit hU hU0 hb ht) hz hw hs hd h4

theorem b2_logCR_anti (hU : Continuous U) {a : ℂ} (ha : 0 < a.im) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : a ∉ fwdHull U t) : FwdClock.fwdLogCR U t a ≤ FwdClock.fwdLogCR U s a := by
  obtain ⟨-, T, hT, u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff (hs.trans hst)).1 ⟨ha, h⟩
  exact Thm11Area.antitoneOn_fwdLogCR hU ha ⟨u, hu⟩ ⟨hs, hst.trans hT.le⟩ ⟨hs.trans hst, hT.le⟩ hst

/-- At the first time the logarithm of the conformal radius is at most a level it is at least that level. -/
theorem b2_logCR_level (hU : Continuous U) {a : ℂ} (ha : 0 < a.im) {q r c : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r)
    (h : a ∉ fwdHull U r) (hc : c < FwdClock.fwdLogCR U q a) (hfirst : ∀ s ∈ Icc q r, FwdClock.fwdLogCR U s a ≤ c → r ≤ s) :
    c ≤ FwdClock.fwdLogCR U r a := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨-, T, hT, u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff (hq.trans hqr)).1 ⟨ha, h⟩
  have hcont : ContinuousOn (fun s => FwdClock.fwdLogCR U s a) (Icc q r) := fun s hs =>
    ((FwdClock.hasDerivWithinAt_fwdLogCR hU ha ⟨u, hu⟩ ⟨hq.trans hs.1, hs.2.trans hT.le⟩).continuousWithinAt).mono
      (Icc_subset_Icc hq hT.le)
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' hqr hcont ⟨hlt.le, hc.le⟩
  have h1 := hfirst s hs (le_of_eq e)
  have h2 : s = r := le_antisymm hs.2 h1
  rw [h2] at e
  exact hlt.ne e

/-- **The distance falls by a factor**, so the conformal radius falls by a factor. -/
theorem b2_fall (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) (hU : Continuous U) (hU0 : U 0 = 0)
    {z : ℂ} {T t x : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) (hx : 0 < x) (hzt : f z ∉ fwdHull U t)
    (hpos : 0 < slitDist D f U z T) (hfall : slitDist D f U z t ≤ (1 - x) * slitDist D f U z T) :
    FwdClock.fwdLogCR U t (f z) ≤ FwdClock.fwdLogCR U T (f z) - x ^ 2 / 4 := by
  have ht : 0 ≤ t := hT.trans hTt
  have hO := isOpen_slitDom hU hD hf ht
  obtain ⟨β, hβ, hβd⟩ := hO.isClosed_compl.exists_infDist_eq_dist (b2_compl hf hb t) z
  have hd : dist z β ≤ (1 - x) * slitDist D f U z T := hβd ▸ hfall
  have hball : ball z (slitDist D f U z T) ⊆ slitDom D f U T := ball_infDist_compl_subset
  have hβT : β ∈ slitDom D f U T := by
    refine hball (mem_ball'.2 (lt_of_le_of_lt hd ?_))
    exact mul_lt_of_lt_one_left hpos (by linarith)
  have hβH : f β ∈ fwdHull U t := by
    by_contra h
    exact hβ ⟨hβT.1, hβT.2.1, h⟩
  refine fwdLogCR_le_sub_sq_image hU hU0 hT hTt hpos hx.le (hf.mono fun y hy => (hball hy).1)
    (fun y hy => (hball hy).2) hzt hβH ?_
  rw [← dist_eq_norm, dist_comm]
  exact hd

end MoT.N23
