import MoT.Num.N14Def
import MoT.S15A1D
import MoT.S15A22F
import MoT.Num.N14_2v
import MoT.Num.N14_2m

/-!
# The boundary one point bound for the contacts

The steps: the maximal inequality for a local martingale, a comparison of `Y - U` with `g'(u)` at the first visit of the
chord to `[x - s, x + s]`, and the value of the martingale at a contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15 MoT.S15A22
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-- `g_t'(u)`, from the gap `Y - U = (Y - V) + (V - U)`. -/
def gder (w : Dr) (u : ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (-∫ r in (0 : ℝ)..t, 2 / (gp u w r.toNNReal + gap0 w r.toNNReal) ^ 2)

/-- The local martingale `g'_t(u)^q (Y - U)^(ξ/κ) (Y - V)^(ρξ/(2κ))` with `κ = γ²`, `ρ = w - 2`, `ξ = κ - 8 - 2ρ`. -/
def contactM (γ w : ℝ) (b : Dr) (u : ℝ) (t : ℝ≥0) : ℝ :=
  gder b u t ^ qExp γ w * (gp u b t + gap0 b t) ^ ((γ ^ 2 - 8 - 2 * (w - 2)) / γ ^ 2) *
    gp u b t ^ ((w - 2) * (γ ^ 2 - 8 - 2 * (w - 2)) / (2 * γ ^ 2))

theorem qExp_eq {γ w : ℝ} (hγ : 0 < γ) : qExp γ w = w * (4 - γ ^ 2 + 2 * w) / (2 * γ ^ 2) := by
  have := hγ.ne'
  simp only [qExp, dExp, cExp]
  field_simp
  ring

theorem qExp_pos {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : 0 < qExp γ w := by
  rw [qExp_eq hγ.1]
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have h1 : 0 < 4 - γ ^ 2 + 2 * w := by linarith
  have h2 : 0 < γ := hγ.1
  positivity

/-- **Maximal inequality.** The local martingale of `eq:contactM` starts at `u ^ (-q)` and is nonnegative up to the
swallowing of `u`; it reaches the level `b` with probability at most `u ^ (-q) / b`. -/
theorem contactM_maximal {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {u b : ℝ} (hu : 0 < u)
    (hb : 0 < b) :
    fwdLaw γ w {a | ∃ t : ℝ≥0, (∀ r ≤ t, 0 < gp u (drv a) r) ∧ b ≤ contactM γ w (drv a) u t} ≤
      ENNReal.ofReal (u ^ (-qExp γ w) / b) :=
  contactM_maximal_proof hγ hw hu hb

/-- **First visit.** If the chord touches `[x - s, x + s]` then at its first visit there `u = x + 2 s` is not swallowed. -/
theorem first_visit_alive {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ a ∂fwdLaw γ w, ∀ x s : ℝ, 0 < s → s < x / 4 → (∃ y ∈ contacts a, |y - x| ≤ s) →
      ∃ t : ℝ≥0, ∃ y : ℝ, a.η t = (y : ℂ) ∧ |y - x| ≤ s ∧ gap0 (drv a) t = 0 ∧
        ∀ r ≤ t, 0 < gp (x + 2 * s) (drv a) r :=
  first_visit_alive_proof hγ hw

/-- The image of an unswallowed point. -/
theorem im_alive {w : Dr} {y : ℝ} {t : ℝ≥0} (ha : Alive (rl w) y t) : im y w t = w t + cflow (rl w) y t := by
  rw [im_apply, rightImg_eq_gImg (continuous_rl w) t.coe_nonneg ha, gImg, rl_coe]

theorem gder_eq_dflow {w : Dr} {u : ℝ} {t : ℝ≥0} (ha : Alive (rl w) u t) :
    gder w u t = Lib.N6_1.dflow (rl w) u t := by
  have e : ∫ r in (0 : ℝ)..t, 2 / (gp u w r.toNNReal + gap0 w r.toNNReal) ^ 2 =
      ∫ r in (0 : ℝ)..t, 2 / cflow (rl w) u r ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    obtain ⟨X, hX⟩ := ha
    have hr' : Alive (rl w) u (r.toNNReal : ℝ) := ⟨X, hX.mono (by rw [Real.coe_toNNReal r hr.1]; exact hr.2)⟩
    have h := im_alive hr'
    rw [Real.coe_toNNReal r hr.1] at h
    have hs : gp u w r.toNNReal + gap0 w r.toNNReal = cflow (rl w) u r := by
      rw [gp_apply, gap0_apply, h]; ring
    simp only [hs]
  rw [gder, Lib.N6_1.dflow, e]

/-- The derivative of the real flow increases with the starting point. -/
theorem dflow_mono {w : ℝ → ℝ} (hw : Continuous w) {c u t : ℝ} (ht : 0 ≤ t) (hc : Alive w c t) (hcu : c ≤ u) :
    Lib.N6_1.dflow w c t ≤ Lib.N6_1.dflow w u t := by
  rcases hcu.eq_or_lt with rfl | h
  · exact le_rfl
  have hu : Alive w u t := hc.of_le hw hcu ht
  have hpos : ∀ y, Alive w y t → ∀ r ∈ Icc 0 t, 0 < cflow w y r := fun y hy r hr => ((hy.isPosSol hw).2 r hr).1
  have hi : ∀ y, Alive w y t → IntervalIntegrable (fun r => 2 / cflow w y r ^ 2) volume 0 t := fun y hy => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact continuousOn_const.div ((hy.isPosSol hw).1.pow 2) fun r hr => pow_ne_zero _ (hpos y hy r hr).ne'
  refine Real.exp_le_exp.2 (neg_le_neg (intervalIntegral.integral_mono_on ht (hi u hu) (hi c hc) fun r hr => ?_))
  have h1 := (cflow_lt_and_sub_le hw hc h ht hr).1
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (hpos c hc r hr) 2) (pow_le_pow_left₀ (hpos c hc r hr).le h1.le 2)

/-- At a contact `y` left of an unswallowed `u`, `Y - U ≤ 4 (u - y) g'(u)`. The constant `1` comes out: `g_t` is convex to
the right of the hull. -/
theorem koebe_contact {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ a ∂fwdLaw γ w, ∀ (t : ℝ≥0) (u y : ℝ), a.η t = (y : ℂ) → 0 < y → y < u → gap0 (drv a) t = 0 →
      0 < gp u (drv a) t → gp u (drv a) t ≤ 4 * (u - y) * gder (drv a) u t := by
  filter_upwards [MoT.S15A1.ae_chord' hγ hw] with a hch
  intro t u y hη hy0 hyu h0 hZ
  have hal : Alive (rl (drv a)) u t := alive_of_gp (hy0.trans hyu) hZ.ne'
  have hc := continuous_rl (drv a)
  have hct : t ∈ contactTimes a := by rw [← zeros_gap0 hch]; exact h0
  have hyd : gp y (drv a) t = 0 := gp_dead hch hct hy0 (by rw [hη]; simp)
  have hgd := gder_eq_dflow hal
  have h00 : im 0 (drv a) t = drv a t := by
    have h := h0
    rw [gap0_apply] at h
    linarith
  have hZ' : gp u (drv a) t = im u (drv a) t - drv a t := by rw [gp_apply, h00]
  have hg0 : 0 ≤ gder (drv a) u t := (Real.exp_pos _).le
  have key : gp u (drv a) t ≤ gder (drv a) u t * (u - y) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g, ⟨y', hy'0, hy'a, rfl⟩, hg⟩ := exists_lt_of_csInf_lt (imgSet_nonempty hc 0 t.coe_nonneg)
      (show sInf (imgSet (rl (drv a)) 0 t) < drv a t + ε by
        have e : sInf (imgSet (rl (drv a)) 0 t) = drv a t := h00
        linarith)
    have h1 : im y' (drv a) t < drv a t + ε := by
      rw [im_apply, rightImg_eq_gImg hc t.coe_nonneg hy'a]; exact hg
    have hyy : y < y' := by
      by_contra h
      have h2 := gp_mono (not_lt.1 h) (drv a) t
      rw [hyd] at h2
      exact absurd ((gp_pos_iff hy'0).2 hy'a) (not_lt.2 h2)
    rcases le_or_gt u y' with h | h
    · have h2 := im_mono h (drv a) t
      have h3 := mul_nonneg hg0 (sub_pos.2 hyu).le
      linarith
    · obtain ⟨c, hcm, hcd⟩ := exists_hasDerivAt_eq_slope (fun z => im z (drv a) t)
        (fun z => Lib.N6_1.dflow (rl (drv a)) z t) h
        (fun z hz => (hasDerivAt_im (hy'0.trans_le hz.1)
          (hy'a.of_le hc hz.1 t.coe_nonneg)).continuousAt.continuousWithinAt)
        (fun z hz => hasDerivAt_im (hy'0.trans hz.1) (hy'a.of_le hc hz.1.le t.coe_nonneg))
      have hca : Alive (rl (drv a)) c t := hy'a.of_le hc hcm.1.le t.coe_nonneg
      have h3 : Lib.N6_1.dflow (rl (drv a)) c t ≤ gder (drv a) u t := by
        rw [hgd]; exact dflow_mono hc t.coe_nonneg hca hcm.2.le
      have h4 : im u (drv a) t - im y' (drv a) t = Lib.N6_1.dflow (rl (drv a)) c t * (u - y') := by
        rw [hcd, div_mul_cancel₀ _ (sub_pos.2 h).ne']
      have h5 : Lib.N6_1.dflow (rl (drv a)) c t * (u - y') ≤ gder (drv a) u t * (u - y) :=
        mul_le_mul h3 (by linarith) (sub_pos.2 h).le hg0
      linarith
  have h6 := mul_nonneg hg0 (sub_pos.2 hyu).le
  nlinarith

/-- **First visit.** If the chord touches `[x - s, x + s]` then, at its first visit there, `u = x + 2 s` is not
swallowed, the tip is a contact, and `Y - U ≤ 12 s g'(u)`. -/
theorem first_visit {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ a ∂fwdLaw γ w, ∀ x s : ℝ, 0 < s → s < x / 4 → (∃ y ∈ contacts a, |y - x| ≤ s) →
      ∃ t : ℝ≥0, (∀ r ≤ t, 0 < gp (x + 2 * s) (drv a) r) ∧ gap0 (drv a) t = 0 ∧
        gp (x + 2 * s) (drv a) t ≤ 12 * s * gder (drv a) (x + 2 * s) t := by
  filter_upwards [first_visit_alive hγ hw hw', koebe_contact hγ hw hw'] with a ha hk
  intro x s hs hsx hy
  obtain ⟨t, y, hη, hyx, h0, hpos⟩ := ha x s hs hsx hy
  have h1 := abs_le.1 hyx
  refine ⟨t, hpos, h0, le_trans (hk t (x + 2 * s) y hη (by linarith) (by linarith) h0 (hpos t le_rfl)) ?_⟩
  refine mul_le_mul_of_nonneg_right (by linarith) ?_
  exact (Real.exp_pos _).le

/-- At a contact the martingale is `(g'(u) / (Y - U)) ^ q`. -/
theorem contactM_at_contact {γ w : ℝ} (hγ : 0 < γ) {b : Dr} {u : ℝ} {t : ℝ≥0} (h0 : gap0 b t = 0)
    (hp : 0 < gp u b t) : contactM γ w b u t = (gder b u t / gp u b t) ^ qExp γ w := by
  have hg : 0 < gder b u t := Real.exp_pos _
  have e : (γ ^ 2 - 8 - 2 * (w - 2)) / γ ^ 2 + (w - 2) * (γ ^ 2 - 8 - 2 * (w - 2)) / (2 * γ ^ 2) = -qExp γ w := by
    have := hγ.ne'
    rw [qExp_eq hγ]; field_simp; ring
  rw [contactM, h0, add_zero, mul_assoc, ← Real.rpow_add hp, e, Real.rpow_neg hp.le, Real.div_rpow hg.le hp.le,
    div_eq_mul_inv]

/-- **The boundary one point bound**, `eq:contactbound`. -/
theorem contact_bound {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {x₀ x₁ : ℝ} (h₀ : 0 < x₀)
    (_h₁ : x₀ ≤ x₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Ioo (0 : ℝ) 1,
      fwdLaw γ w {a | ∃ y ∈ contacts a, |y - x| ≤ s} ≤ ENNReal.ofReal (C * s ^ qExp γ w) := by
  have := MoT.S15A1.prob_fwd hγ.1 w
  set q := qExp γ w with hq
  have hq0 : 0 < q := qExp_pos hγ hw
  set C := max (12 ^ q * x₀ ^ (-q)) ((4 / x₀) ^ q) with hC
  have hC0 : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_right _ _)
  refine ⟨C, hC0, fun x hx s hs => ?_⟩
  have hs0 : 0 < s := hs.1
  have hx0 : 0 < x := lt_of_lt_of_le h₀ hx.1
  rcases lt_or_ge s (x / 4) with h | h
  · set u := x + 2 * s with hu
    have hu0 : 0 < u := by positivity
    set b := (12 * s) ^ (-q) with hb
    have hb0 : 0 < b := Real.rpow_pos_of_pos (by positivity) _
    have hsub : fwdLaw γ w {a | ∃ y ∈ contacts a, |y - x| ≤ s} ≤
        fwdLaw γ w {a | ∃ t : ℝ≥0, (∀ r ≤ t, 0 < gp u (drv a) r) ∧ b ≤ contactM γ w (drv a) u t} := by
      refine measure_mono_ae ?_
      filter_upwards [first_visit hγ hw hw'] with a ha hy
      obtain ⟨t, hpos, h0, hk⟩ := ha x s hs0 h hy
      refine ⟨t, hpos, ?_⟩
      have hp := hpos t le_rfl
      have hg : 0 < gder (drv a) u t := Real.exp_pos _
      rw [contactM_at_contact hγ.1 h0 hp, ← hq, hb, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 12 * s),
        ← Real.inv_rpow (by positivity : (0 : ℝ) ≤ 12 * s)]
      refine Real.rpow_le_rpow (inv_nonneg.2 (by positivity)) ?_ hq0.le
      rw [le_div_iff₀ hp, inv_mul_le_iff₀ (by positivity)]
      exact hk
    refine le_trans (le_trans hsub (contactM_maximal hγ hw hw' hu0 hb0)) (ENNReal.ofReal_le_ofReal ?_)
    rw [← hq, hb, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 12 * s), div_inv_eq_mul,
      Real.mul_rpow (by norm_num) hs0.le]
    have h1 : u ^ (-q) ≤ x₀ ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos h₀ (le_trans hx.1 (by rw [hu]; linarith)) (neg_nonpos.2 hq0.le)
    calc u ^ (-q) * (12 ^ q * s ^ q) ≤ x₀ ^ (-q) * (12 ^ q * s ^ q) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 12 ^ q * x₀ ^ (-q) * s ^ q := by ring
      _ ≤ C * s ^ q := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine le_trans prob_le_one (ENNReal.one_le_ofReal.2 ?_)
    have h1 : 1 ≤ 4 / x₀ * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h₀]; linarith [hx.1]
    calc (1 : ℝ) ≤ (4 / x₀ * s) ^ q := Real.one_le_rpow h1 hq0.le
      _ = (4 / x₀) ^ q * s ^ q := Real.mul_rpow (by positivity) hs0.le
      _ ≤ C * s ^ q := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MoT.N14
