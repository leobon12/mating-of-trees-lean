/- The record of an interval with relative labels: `recAt s d η` is the record of the curve on `[s, s + d]` with the
time labels `s + r`, `r` rational, and `incrAt s d z` are the increments of the pair after `s`, on `[0, d]`. It is the
record of `[0, d]` of the curve restarted at `s`, with the rational labels, so it does not move when the start does. -/
import MoT.Sec23Records

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal

namespace MoT.Sec23

/-- The record of `η` on `[s, s + d]` with the labels `s + r`, `r` rational. Only the labels in `(s, s + d)` count. -/
def recAt (s d : ℝ) (η : ℝ → ℂ) : ℚ × ℚ × ℚ → OnePoint ℂ :=
  intervalRec (fun r : ℚ => s + r) s (s + d) η

/-- The increments `u ↦ z (s + u) - z s` on `[0, d]`, constant outside. -/
def incrAt (s d : ℝ) (z : C(ℝ, ℝ × ℝ)) : C(ℝ, ℝ × ℝ) :=
  incr 0 d (z.comp ⟨fun u => s + u, by fun_prop⟩)

/-- What the interval of length `d` after `s` retains. -/
def xRecAt (s d : ℝ) (η : ℝ → ℂ) (z : C(ℝ, ℝ × ℝ)) : (ℚ × ℚ × ℚ → OnePoint ℂ) × C(ℝ, ℝ × ℝ) :=
  (recAt s d η, incrAt s d z)

theorem incrAt_apply (s d : ℝ) (z : C(ℝ, ℝ × ℝ)) (u : ℝ) :
    incrAt s d z u = z (s + max 0 (min u d)) - z s := by
  change z (s + max 0 (min u d)) - z (s + 0) = _
  rw [add_zero]

/-- The increments after `s` are the increments of the interval `[s, s + d]`, read from `s`. -/
theorem incrAt_eq_incr (s d : ℝ) (z : C(ℝ, ℝ × ℝ)) (u : ℝ) : incrAt s d z u = incr s (s + d) z (s + u) := by
  rw [incrAt_apply]
  change _ = z (max s (min (s + u) (s + d))) - z s
  rw [min_add_add_left]
  conv_rhs => rw [show max s (s + min u d) = s + max 0 (min u d) by rw [← max_add_add_left, add_zero]]

/-- The record with relative labels is the record of `[0, d]` of the curve restarted at `s`. -/
theorem recAt_eq_intervalRec_shift (s d : ℝ) (η : ℝ → ℂ) :
    recAt s d η = intervalRec (fun r : ℚ => (r : ℝ)) 0 d (fun u => η (s + u)) := by
  have himg : (fun u => η (s + u)) '' Icc 0 d = η '' Icc s (s + d) := by
    rw [← image_image η (fun u => s + u), image_const_add_Icc, add_zero]
  have hmem : ∀ x : ℝ, s + x ∈ Ioo s (s + d) ↔ x ∈ Ioo 0 d := fun x => by
    simp only [mem_Ioo, lt_add_iff_pos_right, add_lt_add_iff_left]
  funext t
  simp only [recAt, intervalRec, himg, hmem]

end MoT.Sec23
