import MoT.S06P8AB
import MoT.S06P9A
import MoT.S05M5B
import MoT.S31B2AA

/-!
# 24.N1b2, part A: the chart of the radial maximum is a Borel function of the bead

`Top γ h`: the radial part of `h` has its strict maximum on the unit circle. Almost every bead has it, and a dilated field has it in one chart only.
So (`S31B2A.exists_section`) the field in this chart is a Borel function of the bead, on a measurable set of beads: `exists_chart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N1D

variable {γ c : ℝ}

/-- The radial part has its strict maximum on the unit circle. -/
def Top (γ : ℝ) (h : HField) : Prop := ∀ x : ℝ, x ≠ 0 → S06P8A.rad γ h x < S06P8A.rad γ h 0

theorem rad_dl (h : HField) (t x : ℝ) : S06P8A.rad γ (S06P9.dl γ (Real.exp t) h) x = S06P8A.rad γ h (x + t) := by
  unfold S06P8A.rad
  rw [S06P9.toStrip_dl γ (Real.exp_pos t), Real.log_exp]
  exact S06O2.mode_moveX 0 _ t x

theorem top_rigid {h : HField} {t : ℝ} (h1 : Top γ h) (h2 : Top γ (S06P9.dl γ (Real.exp t) h)) : t = 0 := by
  by_contra ht
  have a1 := h1 t ht
  have a2 := h2 (-t) (neg_ne_zero.2 ht)
  rw [rad_dl, rad_dl, neg_add_cancel, zero_add] at a2
  exact lt_asymm a1 a2

theorem ae_top (γ : ℝ) (hc : 0 < c) : ∀ᵐ h ∂beadMeasure γ c, Top γ h := by
  filter_upwards [S06P8A.ae_shape γ hc 0] with h ⟨h1, h2, h3, _⟩ x hx
  have h2 := h2 1 one_pos
  have e := S06P8A.rad_eq h1
  have e0 : S06P8A.rad γ h 0 = S06P8A.peak γ h := rfl
  rw [e0, e]
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [S04B2.two_left h3.zero hx.le]
    have := h2.pos (-x).toNNReal (Real.toNNReal_pos.2 (by linarith))
    linarith
  · rw [S04B2.two_right h2.zero hx.le]
    have := h3.pos x.toNNReal (Real.toNNReal_pos.2 hx)
    linarith

/-- **The chart of the radial maximum**: one Borel map `R`, right on a measurable set `D` of beads which contains almost every bead, with every filling. -/
theorem exists_chart (γ : ℝ) (hc : 0 < c) :
    ∃ (D : Set (DBead γ 1)) (R : DBead γ 1 → Dec hWin 1), MeasurableSet D ∧ Measurable R ∧ (∀ b ∈ D, DBead.mk γ (R b) = b) ∧
      ∀ᵐ h ∂beadMeasure γ c, ∀ b, DBead.mk γ (h, b) ∈ D ∧ R (DBead.mk γ (h, b)) = (h, b) := by
  have := S05M5.std_dec (n := 1)
  obtain ⟨A, a1, a2, a3⟩ := ae_iff_exists_measurableSet_conull (ae_top γ hc)
  set S : Set (Dec hWin 1) := Prod.fst ⁻¹' A with hS
  have hSm : MeasurableSet S := measurable_fst a2
  have hT : Measurable fun q : ℝ × Dec hWin 1 => S05M5.act γ q.1 q.2 := S05M5.measurable_act measurable_fst measurable_snd
  have act0 : ∀ p : Dec hWin 1, S05M5.act γ 0 p = p := fun p => by
    unfold S05M5.act; rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]
  have rig : ∀ p ∈ S, ∀ t, S05M5.act γ t p ∈ S → t = 0 := fun p hp t ht => top_rigid (a1 _ hp) (a1 _ ht)
  obtain ⟨hD, r, hr, hr'⟩ := S31B2A.exists_section (mk := DBead.mk γ (n := 1)) (S := S) (fun _ h => h) hT
    (fun x y => ⟨S05M5.mk_eq_act, by rintro ⟨g, rfl⟩; exact (S05M5.mk_act g x).symm⟩) hSm
    (by
      rintro ⟨t, p⟩ ⟨-, hp⟩ ⟨t', p'⟩ ⟨-, hp'⟩ h
      have h3 : S05M5.act γ t p = S05M5.act γ t' p' := h
      have h4 : S05M5.act γ (t + -t') p = p' := by rw [← S05M5.act_act, h3, S05M5.act_act, add_neg_cancel, act0]
      have h5 := rig p hp (t + -t') (h4 ▸ hp')
      rw [h5, act0] at h4
      exact Prod.ext (by show t = t'; linarith) h4)
    (fun x hx y hy h => by
      obtain ⟨t, rfl⟩ := S05M5.mk_eq_act h
      rw [rig x hx t hy, act0])
  refine ⟨_, r, hD, hr, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [hr' x hx]
  · filter_upwards [a3] with h hh b
    have hx : ((h, b) : Dec hWin 1) ∈ S := hh
    exact ⟨⟨_, hx, rfl⟩, hr' _ hx⟩

end MoT.S24N1D
