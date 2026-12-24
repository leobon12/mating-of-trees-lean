import MoT.Num.N24_10Tagged

/-!
# 24.10: the tagged curve is unique

`chart_rd`: the coordinate of 24.6, followed by the Cayley map, is the round chart with the centre `Upt`. `curve_iff`: the tagged curve of an experiment is that of any lift
of its tagged bead. So there is exactly one (`curve_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal NNReal

namespace MoT.Num.N24_10

open MoT.Sfc MoT.Sk24 MoT.Sk24t MoT.Sk26 MoT.Sk26t
open MoT.S26B (Lift)
open MoT.S24N12 (dilTag_eq)

/-- The Cayley map is the round chart with the centre `i`. -/
theorem cay_rd {z : ℂ} (hz : 0 ≤ z.im) : cayley (pt z) = rd Complex.I (pt z) := by
  rw [rd_pt N49_2Fin.I_mem hz]
  show (z - Complex.I) / (z + Complex.I) = _
  simp

theorem im_nn {x : Sph} (hx : x ∈ closure half) {z : ℂ} (h : x = pt z) : 0 ≤ z.im := N47_2Fin.mem_chalf.1 (h ▸ hx)

/-- The coordinate of 24.6, followed by the Cayley map, is a round chart. -/
theorem chart_rd {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {x : Sph} (hx : x ∈ closure half) :
    cayley (translate (-(a : ℝ) : ℝ) (dilation (a / t) x)) = rd ((t : ℂ) * (1 + Complex.I * ((a⁻¹ : ℝ) : ℂ))) x := by
  have hu : (t : ℂ) * (1 + Complex.I * ((a⁻¹ : ℝ) : ℂ)) ∈ H := by
    show 0 < ((t : ℂ) * (1 + Complex.I * ((a⁻¹ : ℝ) : ℂ))).im
    rw [Complex.im_ofReal_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simpa using mul_pos ht (inv_pos.2 ha)
  induction x using OnePoint.rec with
  | infty => exact (rd_pole hu).symm
  | coe z =>
    have hz : 0 ≤ z.im := im_nn hx rfl
    refine Eq.trans ?_ (rd_pt hu hz).symm
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    show (((a / t : ℝ) : ℂ) * z + ((-a : ℝ) : ℂ) - Complex.I) / (((a / t : ℝ) : ℂ) * z + ((-a : ℝ) : ℂ) + Complex.I) = _
    have e1 : ((a / t : ℝ) : ℂ) * z + ((-a : ℝ) : ℂ) - Complex.I = (a : ℂ) / t * (z - (t : ℂ) * (1 + Complex.I * ((a⁻¹ : ℝ) : ℂ))) := by
      push_cast; field_simp; ring
    have e2 : ((a / t : ℝ) : ℂ) * z + ((-a : ℝ) : ℂ) + Complex.I = (a : ℂ) / t * (z - star ((t : ℂ) * (1 + Complex.I * ((a⁻¹ : ℝ) : ℂ)))) := by
      have e3 : star ((t : ℂ) * (1 + Complex.I * ((a⁻¹ : ℝ) : ℂ))) = (t : ℂ) * (1 - Complex.I * ((a⁻¹ : ℝ) : ℂ)) := by
        simp [Complex.ext_iff]
      rw [e3]; push_cast; field_simp; ring
    rw [e1, e2, mul_div_mul_left _ _ (div_ne_zero ha' ht')]

theorem Upt_eq {γ : ℝ} {H : HField → ℝ} {x : HField × ℝ} (hx : 0 < x.2) :
    Upt γ H x = ((x.2 : ℝ) : ℂ) * (1 + Complex.I * (((Real.exp (H (atTag γ 1 x)) * Real.exp 1)⁻¹ : ℝ) : ℂ)) := by
  unfold Upt
  rw [dilTag_eq 1 x.1 hx, ← Real.exp_add, ← Real.exp_neg]

variable {γ : ℝ} {Ω : Type} {h : Ω → PlaneField} {η : Ω → Contour} {m : ℝ≥0 → Ω → ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ} {H : HField → ℝ}
  {q : Exper Ω} {x : (HField × ℝ) × (Fin 1 → Curve)}

/-- Any tagged curve is read from the lift `β₀` of the tagged bead. -/
theorem curve_iff (T : Tagged γ h η m Z q x) {F₀ : SphereMap} {β₀ : ℝ → Sph}
    (L₀ : Lift γ (h q.1.1) (η q.1.1) (tagOpen m Z q) (tagClose m Z q) F₀ x.1.1 β₀) (h0 : β₀ (tagOpen m Z q) = pt 0) (h1 : β₀ (tagClose m Z q) = pole)
    {R : ℝ} (hR : 0 < R) (c : C(ℝ≥0, ℂ)) (d : ℝ) :
    IsTaggedCurve γ h η m Z H R q c d ↔ d = ((tagClose m Z q : ℝ) - tagOpen m Z q) / R ^ 2 ∧
      ∀ u : ℝ≥0, c u = rd (Upt γ H x.1) (β₀ (tagOpen m Z q + R ^ 2 * min (u : ℝ) d)) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hmem : d = ((tagClose m Z q : ℝ) - tagOpen m Z q) / R ^ 2 → ∀ u : ℝ≥0,
      (tagOpen m Z q : ℝ) + R ^ 2 * min (u : ℝ) d ∈ Icc (tagOpen m Z q : ℝ) (tagClose m Z q) := fun hd u => by
    have hlt := L₀.lt
    have h2 : 0 ≤ min (u : ℝ) d := le_min u.2 (by rw [hd]; exact (div_pos (sub_pos.2 hlt) hR2).le)
    have h3 : R ^ 2 * min (u : ℝ) d ≤ (tagClose m Z q : ℝ) - tagOpen m Z q := by
      calc _ ≤ R ^ 2 * d := mul_le_mul_of_nonneg_left (min_le_right _ _) hR2.le
        _ = _ := by rw [hd, mul_div_cancel₀ _ hR2.ne']
    exact ⟨le_add_of_nonneg_right (mul_nonneg hR2.le h2), by linarith⟩
  have hcl : ∀ {F : SphereMap} {k : HField} {β : ℝ → Sph}, Lift γ (h q.1.1) (η q.1.1) (tagOpen m Z q) (tagClose m Z q) F k β →
      ∀ u ∈ Icc (tagOpen m Z q : ℝ) (tagClose m Z q), β u ∈ closure half := fun L u hu => by rw [← L.onto]; exact mem_image_of_mem _ hu
  -- the coordinate of `x`
  have hval : ∀ {k : HField} {t : ℝ}, 0 < t → atTag γ 1 (k, t) = atTag γ 1 x.1 → ∀ {y : Sph}, y ∈ closure half →
      cayley (translate (-(Real.exp (H (atTag γ 1 (k, t))) * Real.exp 1 : ℝ)) (dilation (Real.exp (H (atTag γ 1 (k, t))) * Real.exp 1 / t) y)) =
        rd ((t : ℂ) * (1 + Complex.I * (((Real.exp (H (atTag γ 1 x.1)) * Real.exp 1)⁻¹ : ℝ) : ℂ))) y := fun ht e y hy => by
    rw [e, ← chart_rd (mul_pos (Real.exp_pos _) (Real.exp_pos _)) ht hy]
    push_cast; rfl
  constructor
  · rintro ⟨F, k, β, t, L, b0, b1, ht, hb, hd, hc⟩
    refine ⟨hd, fun u => ?_⟩
    obtain ⟨a, ha, hk, hβ⟩ := two_lifts L L₀ b0 b1 h0 h1
    have h2 : bankLen γ k .right (Ioc 0 t) = bankLen γ x.1.1 .right (Ioc 0 (a * t)) := by
      rw [hk]; exact T.nic.len.initial ha .right t
    have h3 : a * t = x.1.2 := by
      have h4 : bankLen γ x.1.1 .right (Ioc 0 (a * t)) = bankLen γ x.1.1 .right (Ioc 0 x.1.2) := by rw [← h2, hb, T.bank]
      rcases lt_trichotomy (a * t) x.1.2 with h5 | h5 | h5
      · exact absurd h4 (T.nic.strict .right (mul_pos ha ht).le h5).ne
      · exact h5
      · exact absurd h4 (T.nic.strict .right T.pos.le h5).ne'
    have h5 : atTag γ 1 (k, t) = atTag γ 1 x.1 := by
      show chg γ hWin (mulChart ((t * Real.exp (-1) : ℝ) : ℂ)) k = chg γ hWin (mulChart ((x.1.2 * Real.exp (-1) : ℝ) : ℂ)) x.1.1
      rw [hk, S16C6.dil_dil γ ha (mul_pos ht (Real.exp_pos _)), ← mul_assoc, h3]
    have h6 := hmem hd u
    rw [hc u, hβ _ h6, Upt_eq T.pos]
    have h7 : dilation a (β (tagOpen m Z q + R ^ 2 * min (u : ℝ) d)) ∈ closure half := by rw [← hβ _ h6]; exact hcl L₀ _ h6
    have h8 := hval (k := x.1.1) T.pos rfl h7
    rw [← h8, h5]
    show cayley (translate _ (dilation _ _)) = cayley (translate _ (dilation _ (dilation a _)))
    congr 2
    have ht0 : t ≠ 0 := ht.ne'
    have ha0 : a ≠ 0 := ha.ne'
    have h9 : ∀ E : ℝ, E / t = E / x.1.2 * a := fun E => by rw [← h3]; field_simp
    induction β (tagOpen m Z q + R ^ 2 * min (u : ℝ) d) using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (_ * z) = pt (_ * ((a : ℂ) * z))
      rw [← mul_assoc, ← Complex.ofReal_mul, ← h9]
  · rintro ⟨hd, hc⟩
    refine ⟨F₀, x.1.1, β₀, x.1.2, L₀, h0, h1, T.pos, T.bank, hd, fun u => ?_⟩
    rw [hc u, Upt_eq T.pos]
    exact (hval (k := x.1.1) T.pos rfl (hcl L₀ _ (hmem hd u))).symm

/-- **Exactly one tagged curve.** -/
theorem curve_unique (T : Tagged γ h η m Z q x) {R : ℝ} (hR : 0 < R) :
    ∃! y : C(ℝ≥0, ℂ) × ℝ, IsTaggedCurve γ h η m Z H R q y.1 y.2 := by
  obtain ⟨F₀, β₀, L₀, h0, h1, -⟩ := T.lift
  have hR2 : 0 < R ^ 2 := by positivity
  set d := ((tagClose m Z q : ℝ) - tagOpen m Z q) / R ^ 2 with hd
  have hlt := L₀.lt
  have hd0 : 0 < d := div_pos (sub_pos.2 hlt) hR2
  have hmem : ∀ u : ℝ≥0, (tagOpen m Z q : ℝ) + R ^ 2 * min (u : ℝ) d ∈ Icc (tagOpen m Z q : ℝ) (tagClose m Z q) := fun u => by
    have h3 : R ^ 2 * min (u : ℝ) d ≤ (tagClose m Z q : ℝ) - tagOpen m Z q := by
      calc _ ≤ R ^ 2 * d := mul_le_mul_of_nonneg_left (min_le_right _ _) hR2.le
        _ = _ := by rw [hd, mul_div_cancel₀ _ hR2.ne']
    exact ⟨le_add_of_nonneg_right (mul_nonneg hR2.le (le_min u.2 hd0.le)), by linarith⟩
  have hc : Continuous fun u : ℝ≥0 => rd (Upt γ H x.1) (β₀ (tagOpen m Z q + R ^ 2 * min (u : ℝ) d)) :=
    ((rd_cont (Upt_mem T.pos)).comp L₀.cont fun u hu => by rw [← L₀.onto]; exact mem_image_of_mem _ hu).comp_continuous (by fun_prop) hmem
  refine ⟨(⟨_, hc⟩, d), (curve_iff T L₀ h0 h1 hR _ _).2 ⟨rfl, fun u => rfl⟩, ?_⟩
  rintro ⟨c, d'⟩ hy
  obtain ⟨e1, e2⟩ := (curve_iff T L₀ h0 h1 hR _ _).1 hy
  replace e1 : d' = d := e1
  subst e1
  exact Prod.ext (ContinuousMap.ext e2) rfl

end MoT.Num.N24_10
