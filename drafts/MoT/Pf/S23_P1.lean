import MoT.SfcCurve
import IGBlueprint.Lib.N32_2FinAreaScale
import IGBlueprint.Lib.N32_2FinAsm
import IGBlueprint.Lib.N28_4FinNode

/-!
# The space-filling contour under translations and dyadic dilations

`H ↦ H(z₀ + 2ⁿ ·)` preserves the law of the field modulo the period. Almost surely the contour of the moved field is the contour
of `H` seen from the time at which it goes through `z₀`, moved back by `z ↦ 2⁻ⁿ (z - z₀)`, with the time scaled by `4ⁿ`.

The rays of the moved field are the images of the rays of `H`, so the orders of the seeds agree. The right-hand side is a curve
through the seeds in this order, parametrized by area and at `0` at time `0`; the contour is the only such curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace MoT.Pf.S23_P1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N29_11Fin

/-! ## The affine pull-back of a field -/

/-- The pull-back by `u ↦ z₀ + a u`, tested: move the test by `a`, then by `z₀`. -/
theorem pull_affine {a : ℂ} (ha : a ≠ 0) (z₀ : ℂ) (h : PlaneField) (φ : Test (⊤ : Window)) :
    pullAdd ⊤ (fun u => z₀ + a * u) (fun _ => (0 : ℝ)) h φ =
      h (bk z₀ (maps_top z₀) (N24_5.push ha φ)) := by
  set f : ℂ → ℂ := fun u => z₀ + a * u with hf
  have hinj : Function.Injective f := fun x y hxy => mul_left_cancel₀ ha (add_left_cancel hxy)
  have hsur : ∀ y, f ((y - z₀) / a) = y := fun y => by
    show z₀ + a * ((y - z₀) / a) = y
    rw [mul_div_cancel₀ _ ha]; ring
  have huniv : points (⊤ : Window) = univ := rfl
  have hinv : Function.invFunOn f (points (⊤ : Window)) = fun y => (y - z₀) / a := by
    funext y
    have h1 : ∃ x ∈ points (⊤ : Window), f x = y := ⟨_, mem_univ _, hsur y⟩
    exact hinj ((Function.invFunOn_eq h1).trans (hsur y).symm)
  obtain ⟨P, hP, -, hform⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := ⊤) (V := ⊤) (f := f)
    (by fun_prop) hinj.injOn (mapsTo_univ _ _)
  rw [hform (fun _ => (0 : ℝ)) continuousOn_const h φ]
  simp only [zero_mul, integral_zero, add_zero]
  congr 1
  ext y
  have h2 : y ∈ f '' points (⊤ : Window) := ⟨_, mem_univ _, hsur y⟩
  have h3 : deriv (fun y : ℂ => (y - z₀) / a) y = a⁻¹ := by
    have := ((hasDerivAt_id y).sub_const z₀).div_const a
    exact this.deriv.trans (one_div a)
  rw [hP, indicator_of_mem h2, hinv, h3, bk_apply, N24_5.push_apply, norm_inv, inv_pow, inv_mul_eq_div]

variable {k d : ℝ} {z₀ : ℂ}

/-- The field `H(z₀ + e^d ·)` modulo the period. -/
def affH (k d : ℝ) (z₀ : ℂ) (H : WPField (sd k).r) : WPField (sd k).r :=
  H.inChart ⊤ (fun u => z₀ + (Real.exp d : ℂ) * u) (fun _ => 0)

/-- The same on plane fields. -/
def affP (k d : ℝ) (z₀ : ℂ) (h : PlaneField) : PlaneField := (affH k d z₀ (reduceField (sd k).r h)).rep

theorem pull_shift {a : ℂ} (ha : a ≠ 0) (z₀ : ℂ) (h : PlaneField) (c : ℝ) :
    pullAdd ⊤ (fun u => z₀ + a * u) (fun _ => (0 : ℝ)) (shift h c) =
      shift (pullAdd ⊤ (fun u => z₀ + a * u) (fun _ => (0 : ℝ)) h) c := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, pull_affine ha, pull_affine ha, N25_2Pin.shift_apply, mass_bk,
    N24_5.mass_push ha]

theorem affH_eq (hk : flowing k) (H : WPField (sd k).r) :
    affH k d z₀ H = (nf (sd k).r z₀ 0 H.rep).inChart ⊤ (fun u => (Real.exp d : ℂ) * u) (fun _ => 0) := by
  have hr := N21_2.seed_r_pos (good hk)
  have ha : (Real.exp d : ℂ) ≠ 0 := exp_ne d
  obtain ⟨m, hm⟩ := rep_reduce_ex hr (moveField ⊤ z₀ 0 H.rep)
  have e : pullAdd ⊤ (fun u => (Real.exp d : ℂ) * u) (fun _ => (0 : ℝ))
        (shift (moveField (⊤ : Window) z₀ 0 H.rep) (m * (sd k).r)) =
      shift (pullAdd ⊤ (fun u => z₀ + (Real.exp d : ℂ) * u) (fun _ => (0 : ℝ)) H.rep) (m * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N24_5.pullAdd_scale_apply ha, N25_2Pin.shift_apply, N25_2Pin.shift_apply, pull_affine ha,
      moveField_apply (maps_top z₀), N24_5.mass_push ha]
    ring
  show reduceField _ _ = reduceField _ (pullAdd ⊤ _ _ (reduceField (sd k).r (moveField ⊤ z₀ 0 H.rep)).rep)
  rw [hm, e, reduce_shift_int]

/-- **The affine change of variables preserves the law of the field modulo the period.** -/
theorem affH_law (hk : flowing k) (d : ℝ) (z₀ : ℂ) :
    MeasurePreserving (affH k d z₀) (wpField (sd k).r) (wpField (sd k).r) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h1 : (plaw (sd k)) = (wpField (sd k).r).map ModField.rep := N28_3.plane_background_law (good hk)
  have h2 : MeasurePreserving ModField.rep (wpField (sd k).r) (plaw (sd k)) := ⟨N21_2.measurable_rep hr, h1.symm⟩
  have h3 : MeasurePreserving (nf (sd k).r z₀ 0) (plaw (sd k)) (wpField (sd k).r) :=
    ⟨measurable_nf _ _ _, law_nf (good hk) z₀ 0⟩
  have h4 := N24_4.scale_preserving (exp_ne d) 0 hr
  have e : affH k d z₀ = (fun H : WPField (sd k).r => H.inChart ⊤ (fun u => (Real.exp d : ℂ) * u) (fun _ => 0)) ∘
      nf (sd k).r z₀ 0 ∘ ModField.rep := funext fun H => affH_eq hk H
  rw [e]
  exact h4.comp (h3.comp h2)

theorem affP_law (hk : flowing k) (d : ℝ) (z₀ : ℂ) : MeasurePreserving (affP k d z₀) (plaw (sd k)) (plaw (sd k)) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h1 : MeasurePreserving (reduceField (sd k).r) (plaw (sd k)) (wpField (sd k).r) :=
    ⟨N21_2.measurable_reduce _, reduce_law hk⟩
  have h2 : MeasurePreserving ModField.rep (wpField (sd k).r) (plaw (sd k)) :=
    ⟨N21_2.measurable_rep hr, (N28_3.plane_background_law (good hk)).symm⟩
  exact h2.comp ((affH_law hk d z₀).comp h1)

theorem reduce_affP (hk : flowing k) (h : PlaneField) :
    reduceField (sd k).r (affP k d z₀ h) = affH k d z₀ (reduceField (sd k).r h) :=
  N21_2.reduce_rep (N21_2.seed_r_pos (good hk)) _

/-! ## The rays of the moved field -/

theorem nf_affP (hk : flowing k) (d : ℝ) (z₀ u : ℂ) (c : ℝ) (h : PlaneField) :
    nf (sd k).r u c (affP k d z₀ h) = dil k d (nf (sd k).r ((Real.exp d : ℂ) * u + z₀) c h) := by
  have hr := N21_2.seed_r_pos (good hk)
  set r := (sd k).r
  set a : ℂ := (Real.exp d : ℂ) with ha0
  have ha : a ≠ 0 := exp_ne d
  obtain ⟨m, hm⟩ : ∃ m : ℤ, affP k d z₀ h =
      shift (pullAdd ⊤ (fun u => z₀ + a * u) (fun _ => (0 : ℝ)) h) (m * r) := by
    obtain ⟨m₁, h1⟩ := rep_reduce_ex hr h
    obtain ⟨m₂, h2⟩ := rep_reduce_ex hr
      (pullAdd ⊤ (fun u => z₀ + a * u) (fun _ => (0 : ℝ)) (reduceField r h).rep)
    refine ⟨m₁ + m₂, ?_⟩
    show (reduceField r (pullAdd ⊤ (fun u => z₀ + a * u) (fun _ => (0 : ℝ)) (reduceField r h).rep)).rep = _
    rw [h2, h1, pull_shift ha]
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
    push_cast; ring
  obtain ⟨m', hm'⟩ := rep_reduce_ex hr (moveField ⊤ (a * u + z₀) c h)
  have hb : (fun _ : ℂ => -(sd k).b * d) = fun _ => (0 : ℝ) := by
    funext _
    show -(0 : ℝ) * d = 0
    ring
  have e1 : moveField (⊤ : Window) u c (shift (pullAdd ⊤ (fun u => z₀ + a * u) (fun _ => (0 : ℝ)) h) (m * r)) =
      shift (moveField ⊤ u c (pullAdd ⊤ (fun u => z₀ + a * u) (fun _ => (0 : ℝ)) h)) (m * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top u), moveField_apply (maps_top u),
      N25_2Pin.shift_apply, mass_bk]
    ring
  have e2 : pullAdd ⊤ (fun u => a * u) (fun _ => (0 : ℝ)) (shift (moveField (⊤ : Window) (a * u + z₀) c h) (m' * r)) =
      shift (moveField ⊤ u c (pullAdd ⊤ (fun u => z₀ + a * u) (fun _ => (0 : ℝ)) h)) (m' * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N24_5.pullAdd_scale_apply ha, N25_2Pin.shift_apply, N25_2Pin.shift_apply,
      moveField_apply (maps_top u), moveField_apply (maps_top (a * u + z₀)), pull_affine ha,
      N24_5.mass_push ha]
    have : bk (a * u + z₀) (maps_top _) (N24_5.push ha φ) =
        bk z₀ (maps_top z₀) (N24_5.push ha (bk u (maps_top u) φ)) := by
      ext w
      rw [bk_apply, bk_apply, N24_5.push_apply, N24_5.push_apply, bk_apply]
      congr 2
      field_simp
      ring
    rw [this]; ring
  unfold nf dil
  rw [hb, hm, e1, reduce_shift_int]
  show _ = reduceField r (pullAdd ⊤ (fun u => a * u) (fun _ => (0 : ℝ))
    (reduceField r (moveField ⊤ (a * u + z₀) c h)).rep)
  rw [hm', e2, reduce_shift_int]

/-- The rays of the moved field are the images of the rays of the field. -/
theorem ln_aff (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (θ d : ℝ) (z₀ u : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ t, (Real.exp d : ℂ) * ln F θ u (affP k d z₀ h) t + z₀ =
      ln F θ ((Real.exp d : ℂ) * u + z₀) h (t + d) := by
  have h1 := ae_dil hk hF d
  rw [← law_nf (good hk) ((Real.exp d : ℂ) * u + z₀) (θ * (sd k).σ)] at h1
  filter_upwards [ae_of_ae_map (measurable_nf _ _ _).aemeasurable h1] with h h2 t
  unfold ln ray pos
  rw [nf_affP hk, h2]
  show (Real.exp d : ℂ) * ((Real.exp (-d) : ℂ) * _ + u) + z₀ = _
  rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul, add_assoc]

/-! ## The order of the seeds -/

/-- **An affine change of variables carries the order along.** -/
theorem lt_aff {k k' d : ℝ} {z₀ u v : ℂ} {e e' g g' : ℂ → PlaneRay} {S S' : Set ℂ}
    (W : World k e e' S) (W' : World k' g g' S') (hS : ∀ u ∈ S', (Real.exp d : ℂ) * u + z₀ ∈ S)
    (hu : u ∈ S') (hv : v ∈ S')
    (h : ∀ t, (Real.exp d : ℂ) * pth g v t + z₀ = pth e ((Real.exp d : ℂ) * v + z₀) (t + d))
    (h' : ∀ t, (Real.exp d : ℂ) * pth g' v t + z₀ = pth e' ((Real.exp d : ℂ) * v + z₀) (t + d)) :
    Lt g u v ↔ Lt e ((Real.exp d : ℂ) * u + z₀) ((Real.exp d : ℂ) * v + z₀) := by
  by_cases huv : u = v
  · subst huv; exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩
  have hne : (Real.exp d : ℂ) * u + z₀ ≠ (Real.exp d : ℂ) * v + z₀ := fun hc =>
    huv (mul_right_injective₀ (exp_ne d) (add_right_cancel hc))
  have relative : ∀ {g e : ℂ → PlaneRay},
      (∀ t, (Real.exp d : ℂ) * pth g v t + z₀ = pth e ((Real.exp d : ℂ) * v + z₀) (t + d)) →
      ∀ t, (Real.exp d : ℂ) * pos (g v) v t =
        pos (e ((Real.exp d : ℂ) * v + z₀)) ((Real.exp d : ℂ) * v) (t + d) := fun {g e} h t => by
    have h1 := h t
    unfold pth pos at h1
    unfold pos
    linear_combination h1
  refine and_congr (iff_of_true huv hne) ?_
  obtain ⟨m₀, hd⟩ := W'.alt v hv
  obtain ⟨n, hn⟩ := line_scale (W.nL _ (hS v hv)) (W'.nL v hv) (relative h)
  obtain ⟨n', hn'⟩ := line_scale (W.nR _ (hS v hv)) (W'.nR v hv) (relative h')
  have hD : Alt (e ((Real.exp d : ℂ) * v + z₀)) (e' ((Real.exp d : ℂ) * v + z₀)) (m₀ + n - n') := fun m => by
    have e1 : m + (m₀ + n - n') = m - n' + m₀ + n := by ring
    have e2 : m + 1 = m - n' + 1 + n' := by ring
    obtain ⟨h1, h2⟩ := hd (m - n')
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h3 := (hn' (m - n') (z - d)).2
      rw [sub_add_cancel, sub_add_cancel] at h3
      have h4 := (hn (m - n' + m₀) (z - d)).2.2 (h1 (h3.1 hz))
      rwa [sub_add_cancel, ← e1] at h4
    · have h3 := (hn (m - n' + m₀) (z - d)).2
      rw [sub_add_cancel, ← e1] at h3
      have h4 := (hn' (m - n' + 1) (z - d)).2.2 (h2 (h3.1 hz))
      rwa [sub_add_cancel, ← e2] at h4
  rw [idx_shift_iff W (hS v hv) 0 n, (region W (hS u hu) (hS v hv) hne hD n).1, (region W' hu hv huv hd 0).1,
    show n + 1 - (m₀ + n - n') = 0 + 1 - m₀ + n' by ring]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    refine ⟨a + d, ⟨?_, (hn' _ a).2.2 h2⟩, ?_⟩
    · have := (hn 0 a).1.2 h1; rwa [zero_add] at this
    · rw [← h3, Complex.exp_add, ← Complex.ofReal_exp]; ring
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    have e3 : a = a - d + d := (sub_add_cancel _ _).symm
    refine ⟨a - d, ⟨(hn 0 _).1.1 ?_, (hn' _ _).2.1 ?_⟩, ?_⟩
    · rwa [zero_add, ← e3]
    · rwa [← e3]
    · refine mul_right_injective₀ (exp_ne d) ?_
      have h4 : Complex.exp (a - d) * (Real.exp d : ℂ) = Complex.exp a := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, sub_add_cancel]
      show (Real.exp d : ℂ) * (Complex.exp (a - d) + v) = Real.exp d * u
      linear_combination h4 + h3

/-! ## The contour of the moved field -/

/-- The field `H(z₀ + 2ⁿ ·)` modulo `2πχ`. -/
def zoom (k : ℝ) (z₀ : ℂ) (n : ℤ) (H : WPField (period k)) : WPField (period k) :=
  H.inChart ⊤ (fun w => z₀ + (2 : ℂ) ^ n * w) (fun _ => 0)

theorem exp_int_log_two (n : ℤ) : (Real.exp ((n : ℝ) * Real.log 2) : ℂ) = (2 : ℂ) ^ n := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos two_pos n)]
  push_cast
  rfl

theorem zoom_eq (k : ℝ) (z₀ : ℂ) (n : ℤ) (H : WPField (period k)) :
    zoom k z₀ n H = H.inChart ⊤ (fun w => z₀ + (Real.exp ((n : ℝ) * Real.log 2) : ℂ) * w) (fun _ => 0) := by
  rw [exp_int_log_two]
  rfl

theorem zoom_law {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (z₀ : ℂ) (n : ℤ) :
    HasLawOn (wpField (period (γ ^ 2))) (zoom (γ ^ 2) z₀ n) (wpField (period (γ ^ 2))) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have h := affH_law hk ((n : ℝ) * Real.log 2) z₀
  have hper : (sd (γ ^ 2)).r = period (γ ^ 2) := N29_11Fin.sd_r hk
  have e : zoom (γ ^ 2) z₀ n = fun H => H.inChart ⊤
      (fun w => z₀ + (Real.exp ((n : ℝ) * Real.log 2) : ℂ) * w) (fun _ => 0) := funext fun H => zoom_eq _ _ _ _
  rw [e]
  unfold affH at h
  rw [hper] at h
  exact ⟨h.measurable.aemeasurable, h.map_eq⟩

/-- A curve seen from the time `t₀`, moved back by `z ↦ a⁻¹ (z - z₀)`, with the time scaled by `|a|²`, is still in area time. -/
theorem areaTime_moved {c : Contour} (hc : c.areaTime) {a z₀ : ℂ} (ha : a ≠ 0) {t₀ l : ℝ} (hl : l = ‖a‖ ^ 2)
    (h0 : c.η t₀ = z₀) : (MoT.Sfc.retime (MoT.Sfc.dilate a⁻¹ (MoT.Sfc.reroot c t₀)) fun t => l * t).areaTime := by
  intro s t hst
  have hl0 : 0 < l := by rw [hl]; exact pow_pos (norm_pos_iff.2 ha) 2
  have htime : (fun τ => t₀ + l * τ) '' Icc s t = Icc (t₀ + l * s) (t₀ + l * t) := by
    rw [show (fun τ => t₀ + l * τ) = (fun x => t₀ + x) ∘ fun τ => l * τ from rfl, image_comp,
      image_mul_left_Icc hl0.le hst, image_const_add_Icc]
  have himage : (MoT.Sfc.retime (MoT.Sfc.dilate a⁻¹ (MoT.Sfc.reroot c t₀)) fun t => l * t).interval s t =
      (fun w => a * w + z₀) ⁻¹' c.interval (t₀ + l * s) (t₀ + l * t) := by
    unfold Contour.interval
    rw [← htime, image_image]
    ext w
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨τ, hτ, ?_⟩
      show c.η (t₀ + l * τ) = a * (a⁻¹ * (c.η (t₀ + l * τ) - c.η t₀)) + z₀
      rw [mul_inv_cancel_left₀ ha, h0, sub_add_cancel]
    · rintro ⟨τ, hτ, h⟩
      refine ⟨τ, hτ, ?_⟩
      show a⁻¹ * (c.η (t₀ + l * τ) - c.η t₀) = w
      have h' : c.η (t₀ + l * τ) = a * w + z₀ := h
      rw [h', h0, add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  have hvol : ∀ S : Set ℂ, volume ((fun w => a * w + z₀) ⁻¹' S) = ENNReal.ofReal l⁻¹ * volume S := fun S => by
    rw [show (fun w => a * w + z₀) ⁻¹' S = (fun w => a * w) ⁻¹' ((fun w => w + z₀) ⁻¹' S) from rfl]
    have hdet : LinearMap.det (LinearMap.mulLeft ℝ a) = ‖a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply]
      rfl
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure ℂ) (f := LinearMap.mulLeft ℝ a)
      (by rw [hdet, ← hl]; exact hl0.ne') ((fun w => w + z₀) ⁻¹' S)
    rw [hdet, ← hl, abs_of_pos (inv_pos.2 hl0), measure_preimage_add_right] at h1
    exact h1
  rw [himage, hvol, hc _ _ (by gcongr), ← ENNReal.ofReal_mul (inv_nonneg.2 hl0.le)]
  congr 1
  field_simp
  ring

theorem planeContour_zoom {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (z₀ : ℂ) (n : ℤ) :
    ∀ᵐ H ∂wpField (period (γ ^ 2)),
      planeContour (γ ^ 2) (zoom (γ ^ 2) z₀ n H) =
        MoT.Sfc.retime (MoT.Sfc.dilate ((2 : ℂ) ^ n)⁻¹
            (MoT.Sfc.reroot (planeContour (γ ^ 2) H) ((planeContour (γ ^ 2) H).through z₀)))
          (fun t => (4 : ℝ) ^ n * t) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  set k := γ ^ 2 with hkdef
  set d : ℝ := (n : ℝ) * Real.log 2 with hd
  set a : ℂ := (Real.exp d : ℂ) with ha0
  have ha : a ≠ 0 := exp_ne d
  have ha2 : a = (2 : ℂ) ^ n := exp_int_log_two n
  have hr := N21_2.seed_r_pos (good hk)
  have hper : (sd k).r = period k := N29_11Fin.sd_r hk
  have key : ContourVersion k (planeContour k) := (IGBlueprint.n32_2 k hk).1
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  -- the seeds `q` and their images `w`
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  obtain ⟨i₀, hi₀⟩ : (0 : ℂ) ∈ range q := by rw [hq]; exact N31_2Fin.zero_mem_dy
  set w : ℕ → ℂ := fun i => a * q i + z₀ with hw
  have hwi : Function.Injective w := fun i j h => hqi (mul_right_injective₀ ha (add_right_cancel h))
  have hw0 : w i₀ = z₀ := by rw [hw]; simp [hi₀]
  have hqd : Dense (range q) := by rw [hq]; exact N32_1Fin.dense_dy
  have hwd : Dense (range w) := by
    have hsur : Function.Surjective fun u => a * u + z₀ := fun y =>
      ⟨a⁻¹ * (y - z₀), show a * (a⁻¹ * (y - z₀)) + z₀ = y by rw [mul_inv_cancel_left₀ ha, sub_add_cancel]⟩
    exact DenseRange.comp hsur.denseRange hqd (by fun_prop)
  -- two families of rays over one field, from each list of seeds
  have trees : ∀ z : ℕ → ℂ, Function.Injective z → Dense (range z) → ∃ L R : PlaneField → Tree,
      WholeTrees k (plaw (sd k)) z id L R ∧
      (∀ᵐ h ∂plaw (sd k), ∀ i, ∃ j : ℤ, L h i = ((ray F (π / 2) (z i) h).addIndex j).sequence) := by
    intro z hzi hzd
    choose L _ hL hL' using fun i => exists_ray_sample hk hF (π / 2) (z i)
    choose R _ hR _ using fun i => exists_ray_sample hk hF (-π / 2) (z i)
    have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray),
        (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (z i) θ id (A i)) →
        planeSamples k θ (plaw (sd k)) z id fun h i => A i h := fun θ A hA => by
      have : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => θ) id fun h i => A i h :=
        ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
      rw [hper] at this
      exact this
    exact ⟨fun h i => L i h, fun h i => R i h, ⟨⟨hzd, hzi⟩, fam _ L hL, fam _ R hR⟩, ae_all_iff.2 hL'⟩
  obtain ⟨L, R, ht, hL⟩ := trees q hqi hqd
  obtain ⟨Lw, Rw, htw, hLw⟩ := trees w hwi hwd
  have hmove := (affP_law hk d z₀).quasiMeasurePreserving
  have W0 := worldStep hk hF (range w) (countable_range w)
  have W1 := worldStep hk hF (range q) (countable_range q)
  have main : ∀ᵐ h ∂plaw (sd k), planeContour k (zoom k z₀ n (reduceField (period k) h)) =
      MoT.Sfc.retime (MoT.Sfc.dilate ((2 : ℂ) ^ n)⁻¹ (MoT.Sfc.reroot (planeContour k (reduceField (period k) h))
        ((planeContour k (reduceField (period k) h)).through z₀))) (fun t => (4 : ℝ) ^ n * t) := by
    filter_upwards [key.2 (plaw (sd k)) w id Lw Rw htw, hmove.ae (key.2 (plaw (sd k)) q id L R ht), W0, hmove.ae W1,
      hLw, hmove.ae hL,
      (ae_ball_iff (countable_range q)).2 fun u _ => ln_aff hk hF (π / 2) d z₀ u,
      (ae_ball_iff (countable_range q)).2 fun u _ => ln_aff hk hF (-π / 2) d z₀ u] with h R0 R1 W W' jw jq e1 e2
    have hz : reduceField (period k) (affP k d z₀ h) = zoom k z₀ n (reduceField (period k) h) := by
      have h1 := reduce_affP (d := d) (z₀ := z₀) hk h
      unfold affH at h1
      rw [hper] at h1
      rw [h1, zoom_eq]
    rw [id_eq] at R0 R1
    rw [hz] at R1
    set c := planeContour k (reduceField (period k) h) with hc
    set c' := planeContour k (zoom k z₀ n (reduceField (period k) h)) with hc'
    set t₀ := c.through z₀ with ht₀
    set cc := MoT.Sfc.retime (MoT.Sfc.dilate ((2 : ℂ) ^ n)⁻¹ (MoT.Sfc.reroot c t₀)) (fun t => (4 : ℝ) ^ n * t)
      with hcc
    -- the orders agree
    have horder : leftOrder k q (L (affP k d z₀ h)) = leftOrder k w (Lw h) := by
      choose J hJ using jw
      choose J' hJ' using jq
      rw [leftOrder_eq shiftStep W' hqi Subset.rfl hJ', leftOrder_eq shiftStep W hwi Subset.rfl hJ]
      funext i j
      exact propext (lt_aff W W' (d := d) (z₀ := z₀) (fun u hu => by
        obtain ⟨m, rfl⟩ := hu
        exact mem_range_self m) (mem_range_self i) (mem_range_self j)
        (e1 _ (mem_range_self j)) (e2 _ (mem_range_self j)))
    obtain ⟨⟨-, -, hcarea⟩, -, hu, hmark, -⟩ := R0
    obtain ⟨-, hzero', hu', hmark', -⟩ := R1
    have h0 : c.η t₀ = z₀ := by
      have h1 := hmark i₀
      rw [hw0] at h1
      have : t₀ ∈ c.η ⁻¹' {z₀} := by rw [h1]; rfl
      exact this
    have hcc_eta : ∀ t, cc.η t = a⁻¹ * (c.η (t₀ + (4 : ℝ) ^ n * t) - c.η t₀) := fun t => by
      rw [ha2]; rfl
    have h4 : (4 : ℝ) ^ n = ‖a‖ ^ 2 := by
      rw [ha2, norm_zpow, show ‖(2 : ℂ)‖ = 2 by norm_num, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      norm_num
    have h4p : (0 : ℝ) < (4 : ℝ) ^ n := zpow_pos (by norm_num) n
    have hccarea : cc.areaTime := by
      have := areaTime_moved (l := (4 : ℝ) ^ n) hcarea ha h4 h0
      rw [ha2] at this
      exact this
    have hccord : cc.ordered q (leftOrder k q (L (affP k d z₀ h))) := by
      obtain ⟨hcont, T, hTd, hTi, hTr, hTv⟩ := hu.1
      refine ⟨?_, fun i => (T i - t₀) / (4 : ℝ) ^ n, ?_, fun i j hij => ?_, fun i j => ?_, fun i => ?_⟩
      · exact continuous_const.mul ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const) |>.comp
          (continuous_const.mul continuous_id)
      · have hsur : Function.Surjective fun x : ℝ => (x - t₀) / (4 : ℝ) ^ n := fun y =>
          ⟨(4 : ℝ) ^ n * y + t₀,
            show ((4 : ℝ) ^ n * y + t₀ - t₀) / (4 : ℝ) ^ n = y by rw [add_sub_cancel_right]; field_simp⟩
        exact DenseRange.comp hsur.denseRange hTd (by fun_prop)
      · exact hTi (sub_left_injective ((div_left_inj' h4p.ne').1 hij))
      · rw [horder, hTr, div_lt_div_iff_of_pos_right h4p, sub_lt_sub_iff_right]
      · rw [hcc_eta, mul_div_cancel₀ _ h4p.ne', add_sub_cancel, hTv, h0]
        show a⁻¹ * (a * q i + z₀ - z₀) = q i
        rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha]
    obtain ⟨u, hu0⟩ := (hu'.2.2 cc hccord).2 hccarea
    have hu00 : u = 0 := by
      have h1 := hmark' i₀
      rw [hi₀] at h1
      have h2 : u ∈ c'.η ⁻¹' {0} := by
        have h3 := hu0 0
        rw [zero_add, hcc_eta, mul_zero, add_zero, sub_self, mul_zero] at h3
        exact h3.symm
      rw [h1, hzero'] at h2
      exact h2
    have : c'.η = cc.η := funext fun t => by rw [hu0 t, hu00, add_zero]
    calc c' = ⟨c'.η⟩ := rfl
      _ = ⟨cc.η⟩ := by rw [this]
      _ = cc := rfl
  -- from the plane fields to the fields modulo the period
  have hlaw : plaw (sd k) = (wpField (sd k).r).map ModField.rep := N28_3.plane_background_law (good hk)
  rw [hlaw] at main
  have h2 := ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable main
  have h3 : ∀ H : WPField (sd k).r, reduceField (sd k).r H.rep = H := fun H => N21_2.reduce_rep hr H
  rw [hper] at h2 h3
  filter_upwards [h2] with H hH
  rwa [h3 H] at hH

end MoT.Pf.S23_P1
