import IGBlueprint.S32Contour
import MoT.S04L5G

/-!
# 22.G7a, part B: the two lengths up to `e^{-T_y}`

`Lam γ s (R, Y)`: the length of the bank `s` up to the distance one for the field with radial path `-R` near the root. By the change of chart `z ↦ e^{-T_y} z` the length
of the wedge up to `e^{-T_y}` is `e^{-γy/2} Lam` of the path after `T_y`, less `y`, and of the dilated lateral field (`len_last`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S22G7A

open Anc S04L4 S04L5 S03S2

variable {γ d q y : ℝ}

/-- The length up to one. -/
def Lam (γ : ℝ) (s : Side) (z : HalfPath × HField) : ℝ≥0∞ := bankLen γ (fieldOf γ (two (0, z.1), z.2)) s (Ioc 0 1)

theorem measurable_len (γ : ℝ) (s : Side) (x : ℝ) : Measurable fun h : HField => bankLen γ h s (Ioc 0 x) :=
  (Measure.measurable_coe measurableSet_Ioc).comp (measurable_bankLen γ s)

theorem measurable_Lam (γ : ℝ) (s : Side) : Measurable (Lam γ s) :=
  (measurable_len γ s 1).comp ((measurable_fieldOf γ).comp
    ((measurable_two.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))

/-- The good lateral fields. -/
def Gl (γ : ℝ) (Y : HField) : Prop := Sk03.EdgeGood γ {0}ᶜ (latField γ Y)

theorem ae_Gl (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField hWin latH, Gl γ Y :=
  ae_of_ae_map (measurable_latField γ).aemeasurable (MoT.Sk03.A2b_of hγ flat0 (edge_lat γ).2)

/-- Change of chart by a dilation, on a part of the bank. -/
theorem len_dil (hγ : γ ∈ Ioo 0 2) (s : Side) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) (T a : ℝ) :
    bankLen γ (chg γ hWin (mulChart (Real.exp T)) (shift h (-a))) s (Ioc 0 1) =
      ENNReal.ofReal (Real.exp (-(γ / 2 * a))) * bankLen γ h s (Ioc 0 (Real.exp T)) := by
  have key := MoT.Sk03.A2d_of hγ flat0 H (u := fun _ => -a) continuousOn_const
  obtain ⟨H1, h1⟩ : Sk03.EdgeGood γ {0}ᶜ (shift h (-a)) ∧ edgeLen γ {0}ᶜ (shift h (-a)) = _ := key
  obtain ⟨-, -, -, h2⟩ := MoT.S03A4.edge_chart hγ flat0 H1 (edge_dil T)
  have hm : ∀ x : ℝ, MeasurableSet ((fun t : ℝ => s.sign * t) ⁻¹' Ioc 0 x) := fun x => measurable_const_mul _ measurableSet_Ioc
  have hs : ∀ x : ℝ, ((fun t : ℝ => s.sign * t) ⁻¹' Ioc 0 x) ⊆ ({0}ᶜ : Set ℝ) := fun x t ht => ray_sub s ht.1
  have hE := Real.exp_pos T
  have e : (fun x : ℝ => Real.exp T * x) '' ((fun t : ℝ => s.sign * t) ⁻¹' Ioc 0 1) = (fun t : ℝ => s.sign * t) ⁻¹' Ioc 0 (Real.exp T) := by
    ext x
    constructor
    · rintro ⟨t, ⟨h3, h4⟩, rfl⟩
      show 0 < s.sign * (Real.exp T * t) ∧ s.sign * (Real.exp T * t) ≤ Real.exp T
      have h3 : 0 < s.sign * t := h3
      have h4 : s.sign * t ≤ 1 := h4
      rw [mul_left_comm]
      exact ⟨mul_pos hE h3, mul_le_of_le_one_right hE.le h4⟩
    · rintro ⟨h3, h4⟩
      have h3 : 0 < s.sign * x := h3
      have h4 : s.sign * x ≤ Real.exp T := h4
      refine ⟨(Real.exp T)⁻¹ * x, ?_, by show Real.exp T * ((Real.exp T)⁻¹ * x) = x; rw [mul_inv_cancel_left₀ hE.ne']⟩
      show 0 < s.sign * ((Real.exp T)⁻¹ * x) ∧ s.sign * ((Real.exp T)⁻¹ * x) ≤ 1
      rw [mul_left_comm]
      exact ⟨mul_pos (inv_pos.2 hE) h3, by rw [inv_mul_le_iff₀ hE, mul_one]; exact h4⟩
  rw [bankLen_apply γ _ s measurableSet_Ioc fun x hx => hx.1, bankLen_apply γ _ s measurableSet_Ioc fun x hx => hx.1, qLen_eq, qLen_eq,
    h2 _ (hs 1) (hm 1), e, h1, withDensity_apply _ (hm _), setLIntegral_const, mul_neg]

/-- The length up to one does not see the right half of the radial path. -/
theorem len_left (hγ : γ ∈ Ioo 0 2) (s : Side) {Y : HField} (hY : Gl γ Y) {g R : HalfPath} (hg : g 0 = 0) (hT : Tme (two (g, R))) :
    bankLen γ (fieldOf γ (two (g, R), Y)) s (Ioc 0 1) = Lam γ s (R, Y) := by
  have hT0 : Tme (two (0, R)) := by
    have h1 : Tme (two (-g, 0)) := tme_two (-g) (r := 0) (locallyIntegrable_const (0 : ℝ))
    refine (hT.add h1).congr (ae_of_all _ fun z => ?_)
    show (g _ - R _) + (-g _ - (0 : ℝ)) = (0 : ℝ) - R _
    ring
  unfold Lam fieldOf
  rw [ite_eq_left hT, ite_eq_left hT0, (len_weyl hγ s hY hT).2, (len_weyl hγ s hY hT0).2, withDensity_apply _ measurableSet_Ioc,
    withDensity_apply _ measurableSet_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have hl : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
  show ENNReal.ofReal (Real.exp (γ / 2 * two (g, R) (Real.log r))) = ENNReal.ofReal (Real.exp (γ / 2 * two (0, R) (Real.log r)))
  rw [two_nonpos hg hl, two_nonpos (p := 0) rfl hl]

/-- **The length up to `e^{-T_y}`.** -/
theorem len_last (hγ : γ ∈ Ioo 0 2) (s : Side) (hy : 0 < y) {p r : HalfPath} (hG : Gd p r) (hT : Tme (two (p, r))) {Y : HField} (hY : Gl γ Y)
    (hY' : Gl γ (dil hWin (-(Lev.lastVisit r y : ℝ)) Y)) :
    bankLen γ (fieldOf γ (two (p, r), Y)) s (Ioc 0 (Real.exp (-(Lev.lastVisit r y : ℝ)))) =
      ENNReal.ofReal (Real.exp (-(γ / 2 * y))) *
        Lam γ s (S04L2.fwdT y (Lev.lastVisit r y, r), dil hWin (-(Lev.lastVisit r y : ℝ)) Y) := by
  set T := Lev.lastVisit r y with hTd
  have hgood : Sk03.EdgeGood γ {0}ᶜ (fieldOf γ (two (p, r), Y)) := by
    unfold fieldOf; rw [ite_eq_left hT]; exact (len_weyl hγ s hY hT).1
  have h1 := len_dil hγ s hgood (-(T : ℝ)) (-y)
  rw [fieldOf_chart γ .strip hT] at h1
  have h2 := rec_neg hy hG
  have ht : tau (-y) (two (p, r)) = -(T : ℝ) := by
    unfold tau; rw [ite_eq_left (neg_lt_zero.2 hy), halves_two hG.p0 hG.r0, neg_neg]
  unfold S04L4.rec at h2
  rw [ht] at h2
  have hg0 : fwd y (p, (S04L2.splitP y r).1) 0 = 0 := by
    have hL : r T = y := by
      obtain ⟨t, -, ht⟩ := hG.good.visit (s := 0) (a := y) (by rw [hG.r0]; exact hy.le)
      exact hG.good.apply_lastVisit ⟨t, ht⟩
    show y - r (T - 0) + p (0 - T) = 0
    rw [tsub_zero, hL, tsub_eq_zero_of_le zero_le, hG.p0]; ring
  have hT' : Tme (two (fwd y (p, (S04L2.splitP y r).1), (S04L2.splitP y r).2)) := h2 ▸ hT.shR (-(T : ℝ)) (-y)
  rw [h2, len_left hγ s hY' hg0 hT'] at h1
  show _ = _ * Lam γ s ((S04L2.splitP y r).2, _)
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show -(γ / 2 * y) + -(γ / 2 * -y) = 0 by ring, Real.exp_zero,
    ENNReal.ofReal_one, one_mul]

end MoT.S22G7A
