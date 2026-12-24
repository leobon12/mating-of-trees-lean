import MoT.S33P2D

/-!
# Piece 33.P2: nothing is lost at the pinches (47-orient.tex 256 to 278; statement `S33P2.n33_P2`)

Difference from the text: that `y ↦ τ_y` has almost surely no atom in an independent null set is not taken from the Poisson sum, but from
the stationary increments of `y ↦ τ_y` and Tonelli (`null_fixed`, part D).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P2

/-- **33.P2, nothing is lost at the pinches.** `(l_n, u_n)` is a random countable family of disjoint open intervals in `[0,∞)` whose complement is
null, independent of `X` (`l_n = u_n`: no interval). Almost surely 1. the whole descent of every jump lies over one interval, inside; 2. the
durations of the intervals fill the time up to `τ_y`, for every `y`; 3. almost every time lies over an interval; 4. at the ends of the intervals
the contour is on the line at just one time. -/
theorem n33_P2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hp : 1 < p ∧ p < 2) (hX : Lev.IsPosStable p 1 X P) (l u : ℕ → Ω → ℝ)
    (hm : AEMeasurable (fun ω n => (l n ω, u n ω)) P) (hi : IndepFun (fun ω n => (l n ω, u n ω)) (Lev.path X) P)
    (h0 : ∀ᵐ ω ∂P, ∀ n, 0 ≤ l n ω ∧ l n ω ≤ u n ω)
    (hd : ∀ᵐ ω ∂P, Pairwise fun m n => Disjoint (Ioo (l m ω) (u m ω)) (Ioo (l n ω) (u n ω)))
    (hn : ∀ᵐ ω ∂P, volume (Ioi (0 : ℝ) \ ⋃ n, Ioo (l n ω) (u n ω)) = 0) :
    ∀ᵐ ω ∂P, let x := Lev.path X ω
      (∀ r ∈ Lev.jumps x, ∃ n, Lev.lineCoord x r ∈ Ioo (l n ω) (u n ω) ∧ Lev.lineTime x (l n ω) < r ∧
        Lev.circleTime x r 0 < Lev.lineTime x (u n ω)) ∧
      (∀ y : ℝ, 0 ≤ y → HasSum (fun n => (Lev.lineTime x (min (u n ω) y) : ℝ) - Lev.lineTime x (min (l n ω) y)) (Lev.lineTime x y)) ∧
      (∀ᵐ t ∂Lev.leb, ∃ n, t ∈ Ioo (Lev.lineTime x (l n ω)) (Lev.lineTime x (u n ω))) ∧
      ∀ n, l n ω < u n ω → (∀ t, Lev.lineCoord x t = u n ω → t = Lev.lineTime x (u n ω)) ∧
        ∀ t, Lev.lineCoord x t = l n ω → t = Lev.lineTime x (l n ω) := by
  filter_upwards [ae_good hp hX, null_indep hp hX hm hi hn, h0, hd] with ω hg hN h0 hd
  exact clauses h0 hd hg.1 ((clk hg.1 hg.2).null (tau hg.1) (fun _ => rfl) hN) hg.2

end MoT.S33P2
