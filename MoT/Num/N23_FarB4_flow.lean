import MoT.Num.N23_FarB4_growth
import QuantumZipper.Proofs.RS.OnePointFinalKoebe

/-! # The conformal map onto what is left of a domain, and distances

`leftMap f D U t` maps the upper half-plane onto the part of `D` which is not swallowed at time `t`. Its derivative gives
`slitRad`. From the growth theorem: `pairRho_flow_ge`. From the covering theorem with the constant `1/48`: `hits_reach` and
`infDist_reach`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped NNReal ENNReal

namespace MoT.N23.FarB4

open QuantumZipper QuantumZipper.FrozenMart

/-- The inverse of `f` followed by the Loewner map. -/
def leftMap (f : ℂ → ℂ) (D : Set ℂ) (U : ℝ → ℝ) (t : ℝ) (x : ℂ) : ℂ := Function.invFunOn f D (fwdMapInv U t x)

section Det

variable {D : Set ℂ} {f : ℂ → ℂ} {U : ℝ → ℝ} {t : ℝ}

theorem differentiableOn_leftMap (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im})
    (hU : Continuous U) (hU0 : U 0 = 0) (ht : 0 ≤ t) : DifferentiableOn ℂ (leftMap f D U t) {u | 0 < u.im} := by
  intro x hx
  have hx' : 0 < (fwdMapInv U t x).im := (RS.fwdMapInv_mem_compl_fwdHull hU hU0 ht (w := x) hx).1
  obtain ⟨p, hp, hpx⟩ := hfb.surjOn hx'
  have h1 := CA.Koebe.hasDerivAt_invFunOn_of_injOn hD hf hfb.injOn hp
  rw [hpx] at h1
  exact (h1.comp x (RS.differentiableAt_fwdMapInv hU hU0 ht hx).hasDerivAt).differentiableAt.differentiableWithinAt

theorem f_leftMap (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U) (hU0 : U 0 = 0) (ht : 0 ≤ t) {x : ℂ}
    (hx : 0 < x.im) : leftMap f D U t x ∈ D ∧ f (leftMap f D U t x) = fwdMapInv U t x := by
  have hx' : 0 < (fwdMapInv U t x).im := (RS.fwdMapInv_mem_compl_fwdHull hU hU0 ht (w := x) hx).1
  have hex : ∃ a ∈ D, f a = fwdMapInv U t x := hfb.surjOn hx'
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

theorem injOn_leftMap (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U) (hU0 : U 0 = 0) (ht : 0 ≤ t) :
    InjOn (leftMap f D U t) {u | 0 < u.im} := by
  intro x hx y hy e
  refine RS.injOn_fwdMapInv hU hU0 ht hx hy ?_
  rw [← (f_leftMap hfb hU hU0 ht hx).2, ← (f_leftMap hfb hU hU0 ht hy).2, e]

theorem leftMap_fwdMap (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U) (hU0 : U 0 = 0) (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ D) (hzt : f z ∉ fwdHull U t) : leftMap f D U t (fwdMap U t (f z)) = z := by
  rw [leftMap, RS.fwdMapInv_fwdMap hU hU0 ht ⟨hfb.mapsTo hz, hzt⟩]
  exact hfb.injOn.leftInvOn_invFunOn hz

/-- `slitRad` is `Im Z |g'(Z)|` for `g = leftMap` and `Z` the image of the point. -/
theorem slitRad_eq (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im})
    (hU : Continuous U) (hU0 : U 0 = 0) (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ D) (hzt : f z ∉ fwdHull U t) :
    slitRad f U z t = (fwdMap U t (f z)).im * ‖deriv (leftMap f D U t) (fwdMap U t (f z))‖ := by
  have hfz : f z ∈ H \ fwdHull U t := ⟨hfb.mapsTo hz, hzt⟩
  have hZ : 0 < (fwdMap U t (f z)).im := FwdHolo.mapsTo_fwdMap hU ht hfz
  have h1 : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hD.mem_nhds hz)).hasDerivAt
  have h2 := FwdHolo.hasDerivAt_fwdMap hU ht hfz
  have hHo : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have h3 := ((differentiableOn_leftMap hD hf hfb hU hU0 ht).differentiableAt (hHo.mem_nhds hZ)).hasDerivAt
  have hcomp := h3.comp z (h2.comp z h1)
  have hid : HasDerivAt (leftMap f D U t ∘ (fwdMap U t ∘ f)) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [hD.mem_nhds hz, h1.continuousAt.preimage_mem_nhds
      ((FwdHolo.isOpen_compl_fwdHull hU ht).mem_nhds hfz)] with p hp hp2
    exact leftMap_fwdMap hfb hU hU0 ht hp hp2.2
  have hprod := congrArg norm (hcomp.unique hid)
  rw [norm_mul, norm_mul, Complex.norm_exp, norm_one] at hprod
  have hne : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (CA.Koebe.deriv_ne_zero_of_injOn hD hf hfb.injOn hz)
  rw [slitRad, FwdClock.fwdLogCR, Real.exp_sub, Real.exp_log hZ, div_div]
  have he := (Real.exp_pos (logDerivFwd U t (f z)).re).ne'
  rw [div_eq_iff (mul_ne_zero he hne)]
  linear_combination (-(fwdMap U t (f z)).im) * hprod

/-- **The same in what is left of a domain** `D` at a time `t` at which `z` and `w` are not swallowed. -/
theorem pairRho_flow_ge (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im})
    (hU : Continuous U) (hU0 : U 0 = 0) (ht : 0 ≤ t) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (hzt : f z ∉ fwdHull U t) (hwt : f w ∉ fwdHull U t) :
    min (1 / 2) (‖z - w‖ / (8 * slitRad f U z t)) ≤ pairRho (fwdMap U t (f z)) (fwdMap U t (f w)) := by
  have h := pairRho_ge (differentiableOn_leftMap hD hf hfb hU hU0 ht) (injOn_leftMap hfb hU hU0 ht)
    (z := fwdMap U t (f z)) (w := fwdMap U t (f w)) (FwdHolo.mapsTo_fwdMap hU ht ⟨hfb.mapsTo hz, hzt⟩)
    (FwdHolo.mapsTo_fwdMap hU ht ⟨hfb.mapsTo hw, hwt⟩)
  rwa [leftMap_fwdMap hfb hU hU0 ht hz hzt, leftMap_fwdMap hfb hU hU0 ht hw hwt,
    ← slitRad_eq hD hf hfb hU hU0 ht hz hzt] at h

/-- The covering theorem: `slitRad` is at most 48 times the distance to a point which is not in what is left of `D`. -/
theorem slitRad_le (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im})
    (hU : Continuous U) (hU0 : U 0 = 0) (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ D) (hzt : f z ∉ fwdHull U t) {p : ℂ}
    (hp : p ∈ D → f p ∈ fwdHull U t) : slitRad f U z t ≤ 48 * dist z p := by
  have hK := CA.Koebe.infDist_compl_image_ge (differentiableOn_leftMap hD hf hfb hU hU0 ht)
    (injOn_leftMap hfb hU hU0 ht) (z := fwdMap U t (f z)) (FwdHolo.mapsTo_fwdMap hU ht ⟨hfb.mapsTo hz, hzt⟩)
  rw [leftMap_fwdMap hfb hU hU0 ht hz hzt, mul_assoc, ← slitRad_eq hD hf hfb hU hU0 ht hz hzt] at hK
  have hpc : p ∈ (leftMap f D U t '' {u : ℂ | 0 < u.im})ᶜ := by
    rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := f_leftMap hfb hU hU0 ht hx
    have h3 := hp h1
    rw [h2] at h3
    exact (RS.fwdMapInv_mem_compl_fwdHull hU hU0 ht (w := x) hx).2 h3
  have h := hK.trans (infDist_le_dist_of_mem hpc)
  rw [show CA.Koebe.koebeCovConst = 1 / 48 from rfl] at h
  linarith

end Det

variable {κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- Almost surely the driving function is continuous from `0`, and the curve lies in the hull or on the real line. -/
theorem ae_trace_mem (hκ : κ ∈ Ioo (0 : ℝ) 4) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (drive κ B ω) ∧ drive κ B ω 0 = 0 ∧
      ∀ s : ℝ, 0 ≤ s → trace (drive κ B ω) s ∈ fwdHull (drive κ B ω) s ∨ (trace (drive κ B ω) s).im = 0 := by
  obtain ⟨δ, hδ, hgood⟩ := RS.ae_sleTrace_good hB hκ.1 (by linarith [hκ.2])
  filter_upwards [hgood, hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω hc h0
  have hW : Continuous (drive κ B ω) := RS.continuous_drive_path hc
  have hW0 : drive κ B ω 0 = 0 := by simp [drive, h0]
  refine ⟨hW, hW0, fun s hs => ?_⟩
  obtain ⟨Cn, hCn⟩ := hω.2.2 ⌈s⌉₊
  exact RS.trace_mem_fwdHull_or_real hW hW0 hs (RS.tendsto_fwdMapInv_of_rpow_bound hδ (hCn s ⟨hs, Nat.le_ceil s⟩))

/-- Almost surely a fixed point is at no time swallowed. -/
theorem ae_notMem (hκ : κ ∈ Ioo (0 : ℝ) 4) (hB : IsBrownianReal B P) {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, z ∉ fwdHull (drive κ B ω) t := by
  filter_upwards [RS.ae_forall_notMem_fwdHull hB hκ.1 hκ.2.le hz] with ω h t ht
  exact h ⌈t⌉₊ (fwdHull_mono.1 (Nat.le_ceil t) ht)

/-- **From distances to conformal radii, in a domain.** Almost surely, if the curve in `D` meets `B(z,e)` and `B(w,e')`, then
after every time `s` there is a time at which both conformal radii are small. The discs need not lie in `D`. -/
theorem hits_reach (hκ : κ ∈ Ioo (0 : ℝ) 4) (hB : IsBrownianReal B P) {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    ∀ᵐ ω ∂P, ∀ s e e' : ℝ, 0 ≤ s → 0 < e → 0 < e' → Hits D f (drive κ B ω) z e → Hits D f (drive κ B ω) w e' →
      ∃ t : ℝ, s ≤ t ∧ f z ∉ fwdHull (drive κ B ω) t ∧ f w ∉ fwdHull (drive κ B ω) t ∧
        slitRad f (drive κ B ω) z t ≤ 96 * e ∧ slitRad f (drive κ B ω) w t ≤ 96 * e' := by
  filter_upwards [ae_trace_mem hκ hB, ae_notMem hκ hB (hfb.mapsTo hz), ae_notMem hκ hB (hfb.mapsTo hw)] with ω hω hnz hnw
  obtain ⟨hW, hW0, htr⟩ := hω
  have key : ∀ (q : ℂ) (r : ℝ), q ∈ D → (∀ t : ℝ, f q ∉ fwdHull (drive κ B ω) t) → 0 < r → Hits D f (drive κ B ω) q r →
      ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ t : ℝ, s₀ ≤ t → slitRad f (drive κ B ω) q t ≤ 96 * r := by
    rintro q r hq hnq hr ⟨-, ⟨p, ⟨hpb, hpD⟩, rfl⟩, s₀, hs₀, hs₀p⟩
    refine ⟨s₀, hs₀, fun t hst => ?_⟩
    have hmem : f p ∈ fwdHull (drive κ B ω) s₀ := by
      have h := htr s₀ hs₀
      rw [hs₀p] at h
      exact h.resolve_right (ne_of_gt (hfb.mapsTo hpD))
    have h := slitRad_le hD hf hfb hW hW0 (le_trans hs₀ hst) hq (hnq t) (p := p) fun _ => fwdHull_mono.1 hst hmem
    have hd : dist q p < r := by rw [dist_comm]; exact hpb
    linarith
  intro s e e' hs he he' h1 h2
  obtain ⟨s₁, hs₁, k₁⟩ := key z e hz hnz he h1
  obtain ⟨s₂, hs₂, k₂⟩ := key w e' hw hnw he' h2
  exact ⟨max s (max s₁ s₂), le_max_left _ _, hnz _, hnw _, k₁ _ ((le_max_left _ _).trans (le_max_right _ _)),
    k₂ _ ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- **From distances to conformal radii in the upper half-plane**, for the distance to the whole curve. -/
theorem infDist_reach (hκ : κ ∈ Ioo (0 : ℝ) 4) (hB : IsBrownianReal B P) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ∀ᵐ ω ∂P, ∀ s e e' : ℝ, 0 ≤ s → 0 < e → 0 < e' → infDist z (sleTrace κ B ω '' Ici 0) ≤ e →
      infDist w (sleTrace κ B ω '' Ici 0) ≤ e' →
      ∃ t : ℝ, s ≤ t ∧ z ∉ fwdHull (drive κ B ω) t ∧ w ∉ fwdHull (drive κ B ω) t ∧
        slitRad id (drive κ B ω) z t ≤ 96 * e ∧ slitRad id (drive κ B ω) w t ≤ 96 * e' := by
  have hHo : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [ae_trace_mem hκ hB, ae_notMem hκ hB hz, ae_notMem hκ hB hw] with ω hω hnz hnw
  obtain ⟨hW, hW0, htr⟩ := hω
  have key : ∀ (q : ℂ) (r : ℝ), 0 < q.im → (∀ t : ℝ, q ∉ fwdHull (drive κ B ω) t) → 0 < r →
      infDist q (sleTrace κ B ω '' Ici 0) ≤ r →
      ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ t : ℝ, s₀ ≤ t → slitRad id (drive κ B ω) q t ≤ 96 * r := by
    intro q r hq hnq hr h
    have hne : (sleTrace κ B ω '' Ici 0).Nonempty := ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩
    obtain ⟨-, ⟨s₀, hs₀, rfl⟩, hd⟩ := (infDist_lt_iff hne).1 (lt_of_le_of_lt h (by linarith : r < 2 * r))
    refine ⟨s₀, hs₀, fun t hst => ?_⟩
    have h1 := slitRad_le hHo differentiableOn_id (bijOn_id _) hW hW0 (le_trans hs₀ hst) (z := q) hq (hnq t)
      (p := sleTrace κ B ω s₀) fun hp => fwdHull_mono.1 hst ((htr s₀ hs₀).resolve_right (ne_of_gt hp))
    linarith
  intro s e e' hs he he' h1 h2
  obtain ⟨s₁, hs₁, k₁⟩ := key z e hz hnz he h1
  obtain ⟨s₂, hs₂, k₂⟩ := key w e' hw hnw he' h2
  exact ⟨max s (max s₁ s₂), le_max_left _ _, hnz _, hnw _, k₁ _ ((le_max_left _ _).trans (le_max_right _ _)),
    k₂ _ ((le_max_right _ _).trans (le_max_right _ _))⟩

end MoT.N23.FarB4
