import MoT.Pf.S18_N1
import MoT.Pf.S18_N2
import MoT.Pf.S21_O2
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N79_1FstHgt

/-!
# 18.2: the words of the statement

`paper/proof.tex`, lines 7513 to 7547 (label `l:visits`): the offset which is read on a bank of an arc, the lattice of the real differences, and
the order of two passages at a common point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

/-- The upper half of the disk of radius `r` with its open diameter. -/
def halfBase (r : ℝ) : Set ℂ := {z | ‖z‖ < r ∧ 0 ≤ z.im}

/-- **The offset `C` is read on the bank `e` of the arc `pos|I`, for the lift `A` of the argument of its secants.** For every conformal map `F` of a half-disk
which is one-to-one up to the diameter and carries the diameter into the arc, with the half-disk on the side `e` of the arc, and for the lift `L` of the
argument of the divided differences of `F` which goes with `A` (the direction of the arc is `0` on the diameter on the left bank, `π` on the right bank),
the field in the coordinate of the half-disk has on the diameter the constant boundary value `C ∓ λ`: `C - λ` on the left, `C + λ` on the right. -/
def BankOffset (k : ℝ) (h : PlaneField) (pos : ℝ → ℂ) (I : Set ℝ) (A : ℝ → ℝ → ℝ) (e : Side) (C : ℝ) : Prop :=
  ∀ (r : ℝ) (F : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (α : ℂ → ℝ) (σ : ℝ → ℝ), 0 < r →
    ContinuousOn F (halfBase r) → InjOn F (halfBase r) → DifferentiableOn ℂ F (Metric.ball 0 r ∩ H) →
    PairLift (halfBase r) F L → Lift (Metric.ball 0 r ∩ H) F α → (∀ z ∈ Metric.ball 0 r ∩ H, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) →
    MapsTo σ (Ioo (-r) r) I → StrictMonoOn (fun x => -e.sign * σ x) (Ioo (-r) r) →
    (∀ x ∈ Ioo (-r) r, F (x : ℂ) = pos (σ x)) →
    (∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, σ x < σ y → A (σ x) (σ y) = L x y + e.select 0 π) →
    boundaryValue (coordField (win (Metric.ball 0 r ∩ H)) F α (chi k) h) (Ioo (-r) r) (e.sign * lam k + C)

/-- The lattice `Λ` of the text, with `P = period k`: `P ℤ` for equal colours, `P / 2 + P ℤ` for opposite colours. -/
def gapLattice (k : ℝ) (i j : Side) : Set ℝ :=
  {d | ∃ n : ℤ, d = (if i = j then 0 else period k / 2) + n * period k}

/-- Near the times `s`, `t`, before and after, `b` is on the closed right side of `a`, `a` is on the closed left side of `b`, and the real difference is `d`
(in the reflected reading from `b`, a left arrival, it is `-d`). -/
def RightOf (k : ℝ) (a b : Passage) (s t d : ℝ) : Prop :=
  a.onSide b s t .right ∧ b.onSide a t s .left ∧ a.signed b k s t .right d ∧ b.signed a k t s .left (-d)

end MoT.Num
