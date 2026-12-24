import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.N34_4BandLiftProof
import IGBlueprint.Lib.N36_2FinWidSwp
import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S32Walls
import IGBlueprint.S76WeldingData
import LQGMetric
import MoT.SfcCurve

/-!
# S17BR, fourth part: the clock of a field moved by a small negative bump

If the density `e^{γ u g}`, `g ≤ 0`, is put on the clock, the time at which the clock shows a fixed number `t` moves with `u` at a speed
bounded below, as soon as `g` does not vanish before `t`. So this time avoids a given null set of times for almost every `u` (`null_times`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology intervalIntegral
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.S17BR

theorem null_times {g : ℝ → ℝ} (hg : Continuous g) {K : ℝ} (hK : ∀ v, -K ≤ g v) (hle : ∀ v, g v ≤ 0) {γ : ℝ} (hγ : 0 < γ)
    {t : ℝ} (ht : 0 < t) {θ : ℝ → ℝ} (hθ : ∀ u ∈ Ioo (0 : ℝ) 1, ∫ v in (0 : ℝ)..θ u, Real.exp (γ * (u * g v)) = t)
    (hneg : ∫ v in (0 : ℝ)..t, g v < 0) {N : Set ℝ} (hN : volume N = 0) :
    volume {u | u ∈ Ioo (0 : ℝ) 1 ∧ θ u ∈ N} = 0 := by
  have hc : ∀ u : ℝ, Continuous fun v => Real.exp (γ * (u * g v)) := fun u => by fun_prop
  have hi : ∀ u a b : ℝ, IntervalIntegrable (fun v => Real.exp (γ * (u * g v))) volume a b := fun u a b =>
    (hc u).intervalIntegrable a b
  have hsplit : ∀ u x y : ℝ, (∫ v in (0 : ℝ)..y, Real.exp (γ * (u * g v))) - ∫ v in (0 : ℝ)..x, Real.exp (γ * (u * g v)) =
      ∫ v in x..y, Real.exp (γ * (u * g v)) := fun u x y => integral_interval_sub_left (hi _ _ _) (hi _ _ _)
  have hone : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v, Real.exp (γ * (u * g v)) ≤ 1 := fun u hu v =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hγ.le (mul_nonpos_of_nonneg_of_nonpos hu.1.le (hle v)))
  have hup : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y → ∫ v in x..y, Real.exp (γ * (u * g v)) ≤ y - x := fun u hu x y hxy => by
    have := integral_mono_on hxy (hi u x y) (intervalIntegrable_const (c := (1 : ℝ))) fun v _ => hone u hu v
    simpa using this
  have hpos : ∀ u x y : ℝ, x ≤ y → 0 ≤ ∫ v in x..y, Real.exp (γ * (u * g v)) := fun u x y hxy =>
    integral_nonneg hxy fun v _ => (Real.exp_pos _).le
  have hge : ∀ u ∈ Ioo (0 : ℝ) 1, t ≤ θ u := fun u hu => by
    have h1 := hθ u hu
    have h0 : 0 ≤ θ u := by
      by_contra hlt
      have h2 := hpos u _ _ (not_le.1 hlt).le
      rw [integral_symm] at h2
      linarith
    have := hup u hu 0 _ h0
    linarith
  set A : ℝ := -∫ v in (0 : ℝ)..t, g v with hA
  have hA0 : 0 < A := neg_pos.2 hneg
  set C : ℝ := γ * Real.exp (-(γ * K)) * A with hC
  have hC0 : 0 < C := mul_pos (mul_pos hγ (Real.exp_pos _)) hA0
  have key : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, u < w → C * (w - u) ≤ θ w - θ u := by
    intro u hu w hw huw
    have hpt : ∀ v, γ * Real.exp (-(γ * K)) * (w - u) * -g v ≤ Real.exp (γ * (u * g v)) - Real.exp (γ * (w * g v)) := fun v => by
      have h1 : Real.exp (γ * (w * g v)) * (γ * (u * g v) - γ * (w * g v) + 1) ≤ Real.exp (γ * (u * g v)) := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (γ * (u * g v) - γ * (w * g v))) (Real.exp_pos (γ * (w * g v))).le
        rwa [← Real.exp_add, add_sub_cancel] at this
      have h2 : Real.exp (-(γ * K)) ≤ Real.exp (γ * (w * g v)) := Real.exp_le_exp.2 (by
        have h3 : -K ≤ w * g v := by nlinarith [hK v, hle v, hw.1, hw.2]
        nlinarith)
      have h4 : 0 ≤ γ * (w - u) * -g v := mul_nonneg (mul_nonneg hγ.le (sub_pos.2 huw).le) (neg_nonneg.2 (hle v))
      nlinarith [mul_le_mul_of_nonneg_right h2 h4]
    have hθu := hge u hu
    have h1 : C * (w - u) ≤ ∫ v in (0 : ℝ)..θ u, (Real.exp (γ * (u * g v)) - Real.exp (γ * (w * g v))) := by
      have h2 : C * (w - u) = ∫ v in (0 : ℝ)..t, γ * Real.exp (-(γ * K)) * (w - u) * -g v := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]; ring
      have hd : Continuous fun v => Real.exp (γ * (u * g v)) - Real.exp (γ * (w * g v)) := (hc u).sub (hc w)
      have h0 : ∀ v, 0 ≤ Real.exp (γ * (u * g v)) - Real.exp (γ * (w * g v)) := fun v =>
        le_trans (mul_nonneg (mul_nonneg (mul_nonneg hγ.le (Real.exp_pos _).le) (sub_pos.2 huw).le) (neg_nonneg.2 (hle v))) (hpt v)
      rw [h2]
      refine (integral_mono_on ht.le ((continuous_const.mul hg.neg).intervalIntegrable _ _) (hd.intervalIntegrable _ _)
        fun v _ => hpt v).trans ?_
      rw [← integral_add_adjacent_intervals (hd.intervalIntegrable 0 t) (hd.intervalIntegrable t (θ u))]
      exact le_add_of_nonneg_right (integral_nonneg hθu fun v _ => h0 v)
    rw [intervalIntegral.integral_sub (hi _ _ _) (hi _ _ _), hθ u hu, ← hθ w hw, hsplit] at h1
    have h5 : θ u ≤ θ w := by
      by_contra hlt
      have h6 := hpos w _ _ (not_le.1 hlt).le
      rw [integral_symm] at h6
      nlinarith [mul_pos hC0 (sub_pos.2 huw)]
    exact h1.trans (hup w hw _ _ h5)
  have habs : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, C * |u - w| ≤ |θ u - θ w| := by
    intro u hu w hw
    rcases lt_trichotomy u w with h | h | h
    · rw [abs_sub_comm u, abs_sub_comm (θ u), abs_of_pos (sub_pos.2 h)]
      exact (key u hu w hw h).trans (le_abs_self _)
    · simp [h]
    · rw [abs_of_pos (sub_pos.2 h)]
      exact (key w hw u hu h).trans (le_abs_self _)
  set U := {u | u ∈ Ioo (0 : ℝ) 1 ∧ θ u ∈ N} with hU
  have hinj : InjOn θ (Ioo 0 1) := fun u hu w hw h => by
    have := habs u hu w hw
    rw [h, sub_self, abs_zero] at this
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this hC0) (abs_nonneg _)))
  set ψ := Function.invFunOn θ (Ioo 0 1) with hψ
  have hψu : ∀ u ∈ Ioo (0 : ℝ) 1, ψ (θ u) = u := fun u hu => hinj.leftInvOn_invFunOn hu
  have hL : LipschitzOnWith (Real.toNNReal C⁻¹) ψ (θ '' U) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hψu u hu.1, hψu w hw.1, Real.coe_toNNReal _ (inv_pos.2 hC0).le, Real.dist_eq, Real.dist_eq, ← div_eq_inv_mul,
      le_div_iff₀ hC0, mul_comm]
    exact habs u hu.1 w hw.1
  have e : U = ψ '' (θ '' U) := by
    ext u
    constructor
    · exact fun hu => ⟨θ u, ⟨u, hu, rfl⟩, hψu u hu.1⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hψu w hw.1]; exact hw
  have h1 := hL.hausdorffMeasure_image_le zero_le_one
  rw [← e, hausdorffMeasure_real] at h1
  have h2 : volume (θ '' U) = 0 := measure_mono_null (by rintro _ ⟨u, hu, rfl⟩; exact hu.2) hN
  rw [h2, mul_zero] at h1
  exact le_antisymm h1 bot_le

/-! ## On the curve -/

/-- The time `r` is strictly between `0` and `t`. -/
def Btw (t r : ℝ) : Prop := 0 < r ∧ r < t ∨ t < r ∧ r < 0

/-- The curve is, at a rational time before `t`, at a point where `f` is negative. -/
def Sees (f : ℂ → ℝ) (t : ℝ) (c : Contour) : Prop := ∃ r : ℚ, Btw t r ∧ f (c.η r) < 0

theorem integral_neg_of {g : ℝ → ℝ} (hg : Continuous g) (hle : ∀ v, g v ≤ 0) {t r : ℝ} (h0 : 0 < r) (h1 : r < t) (hr : g r < 0) :
    ∫ v in (0 : ℝ)..t, g v < 0 := by
  have h := intervalIntegral.integral_pos (f := fun v => -g v) (h0.trans h1) hg.neg.continuousOn (fun v _ => neg_nonneg.2 (hle v))
    ⟨r, ⟨h0.le, h1.le⟩, neg_pos.2 hr⟩
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem null_times' {c : Contour} (hc : Continuous c.η) {f : ℂ → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ z, -K ≤ f z)
    (hle : ∀ z, f z ≤ 0) {γ : ℝ} (hγ : 0 < γ) {t : ℝ} (hs : Sees f t c) {θ : ℝ → ℝ}
    (hθ : ∀ u ∈ Ioo (0 : ℝ) 1, ∫ v in (0 : ℝ)..θ u, Real.exp (γ * (u * f (c.η v))) = t) {N : Set ℝ} (hN : volume N = 0) :
    volume {u | u ∈ Ioo (0 : ℝ) 1 ∧ θ u ∈ N} = 0 := by
  obtain ⟨r, h | h, hr⟩ := hs
  · exact null_times (hf.comp hc) (fun v => hK _) (fun v => hle _) hγ (h.1.trans h.2) hθ
      (integral_neg_of (hf.comp hc) (fun v => hle _) h.1 h.2 hr) hN
  · have hg : Continuous fun v => f (c.η (-v)) := hf.comp (hc.comp continuous_neg)
    have h1 := null_times (g := fun v => f (c.η (-v))) hg (fun v => hK _) (fun v => hle _) hγ (t := -t) (θ := fun u => -θ u)
      (neg_pos.2 (h.1.trans h.2)) (fun u hu => by
        rw [intervalIntegral.integral_comp_neg (fun v => Real.exp (γ * (u * f (c.η v)))), neg_neg, neg_zero, integral_symm, hθ u hu])
      (integral_neg_of hg (fun v => hle _) (r := -r) (neg_pos.2 h.2) (neg_lt_neg h.1) (by simpa using hr))
      (N := Neg.neg ⁻¹' N) (by rw [← hN]; exact Measure.measure_preimage_neg volume N)
    simpa using h1

/-- A change of clock by the density `e^{γ u f}` does not change whether `f` is seen before `t`. -/
theorem sees_of_retime {c : Contour} {f : ℂ → ℝ} (hc : Continuous c.η) (hf : Continuous f) (hle : ∀ z, f z ≤ 0) {γ u t : ℝ}
    {θ : ℝ ≃o ℝ} (h0 : θ 0 = 0) (hθ : ∀ s, θ.symm s = ∫ v in (0 : ℝ)..s, Real.exp (γ * (u * f (c.η v))))
    (h : Sees f t (retime c θ)) : Sees f t c := by
  by_contra hn
  have hz : ∀ v, Btw t v → f (c.η v) = 0 := fun v hv => by
    by_contra hne
    have hlt : f (c.η v) < 0 := lt_of_le_of_ne (hle _) hne
    have hO : IsOpen {v | Btw t v ∧ f (c.η v) < 0} := by
      refine IsOpen.inter ?_ (isOpen_lt (hf.comp hc) continuous_const)
      exact ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)).union
        ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const))
    obtain ⟨_, h1, r, rfl⟩ := Rat.isDenseEmbedding_coe_real.dense.inter_open_nonempty _ hO ⟨v, hv, hlt⟩
    exact hn ⟨r, h1⟩
  have hfix : θ t = t := by
    have h1 : θ.symm t = t := by
      rw [hθ]
      have : ∫ v in (0 : ℝ)..t, Real.exp (γ * (u * f (c.η v))) = ∫ v in (0 : ℝ)..t, (1 : ℝ) := by
        refine integral_congr_ae ?_
        have : ∀ᵐ v : ℝ, v ≠ 0 ∧ v ≠ t := (Measure.ae_ne volume 0).and (Measure.ae_ne volume t)
        filter_upwards [this] with v hv hvt
        have hb : Btw t v := by
          rcases le_total 0 t with h2 | h2
          · rw [uIoc_of_le h2] at hvt
            exact Or.inl ⟨hvt.1, lt_of_le_of_ne hvt.2 hv.2⟩
          · rw [uIoc_of_ge h2] at hvt
            exact Or.inr ⟨hvt.1, lt_of_le_of_ne hvt.2 hv.1⟩
        rw [hz v hb, mul_zero, mul_zero, Real.exp_zero]
      rw [this]; simp
    conv_lhs => rw [← h1]
    exact θ.apply_symm_apply t
  obtain ⟨r, hr, h2⟩ := h
  have h3 : Btw t (θ r) := by
    rcases hr with hr | hr
    · exact Or.inl ⟨by rw [← h0]; exact θ.strictMono hr.1, by rw [← hfix]; exact θ.strictMono hr.2⟩
    · exact Or.inr ⟨by rw [← hfix]; exact θ.strictMono hr.1, by rw [← h0]; exact θ.strictMono hr.2⟩
  have h4 : f (c.η (θ r)) < 0 := h2
  rw [hz _ h3] at h4
  exact lt_irrefl _ h4

end MoT.S17BR
