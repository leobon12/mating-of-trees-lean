/- 19.N19.5, the one input which is not yet a statement: the lengths of a block, read in its chart.
docs/reading/sections-17-20.md, node N19.5 (b), with the area of a block.

Words: `Coupled`, `quantumCurve`, `outward`, `halfImage`, `IsHalf`, `IsBlock`, `increment`, `filledIn` (Sfc), `planeArea`,
`qArea`, `DBead`, `beads`, `forget`, `prefixLen`. No new word.

`a` is a fixed quantum time, `e` the half, `q > 0` a time on this side, `V` a block of the half, `p` its field and filling in
the chart, `r` the list of the half and `n` the place of the block in it. There is one function `F` of the side, the colour,
the decorated bead and the local time, the same for every time `a` and every space, such that
  D_i(a, a + e q) = F e i ([p], v) - (sum of the bank lengths of colour i of the blocks before V),
`v` the area of the part of `V` filled up to `q`. Three clauses: the area of a block is the area of its bead; the formula
for almost every `q`; the formula at a fixed `q`, almost surely.

What a proof uses (none of it is in this file): 19.N19.4 (the walk up to its merger is an arc in the chart), that length and
area are read from the field of the chart (3.A4), and the scaling and stationarity of 17.N17.6 and 17.N17.7 to pass from
time 0 to the time `a` and from almost every `q` to every `q`.

No claim is made on the measurability of `F`: that is what 19.N19.5 itself proves from this statement.

POINTS A READER SHOULD CHECK FIRST
 (1) `F` is outside the space: it depends on γ only.
 (2) The side of the bank in `prefixLen` is `e.select i.opp i`: the wall `s` of the half `e` has the colour
     `e.select s.opp s` (19.N19.1, 19.N19.3).
 (3) The sign: `increment γ h c i a t` is the length of the walk at `t` minus that of the walk at `a`.
-/
import MoT.SfcCone
import MoT.AncLen

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19

open MoT MoT.Sfc MoT.Anc

/-- **The reading of a block.** -/
theorem n19_5_reading (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ F : Side → Side → DBead γ 1 × ℝ → ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (a : ℝ) (e : Side),
          (∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
            ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
              planeArea γ (h x) (pt ⁻¹' V) = qArea γ p.1 univ) ∧
          (∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
            ∀ r, IsHalf γ (h x) η a e r → ∀ (n : ℕ) (l : ℝ) (p : Dec hWin 1) (V : Region), r n = some (l, p) →
              IsComp (onSphere (win (halfImage η a e))) V → l = (outward η a e).firstIn V →
              IsBlock γ (h x) (outward η a e) V p →
              ∀ i : Side, ∀ᵐ q : ℝ, 0 < q → pt (η.η (a + e.sign * q)) ∈ V →
                increment γ (h x) η i a (a + e.sign * q) =
                  F e i (DBead.mk γ p, filledIn γ (h x) η a e V q) -
                    (prefixLen γ (forget r) (e.select i.opp i) n).toReal) ∧
          ∀ q : ℝ, 0 < q → ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
            ∀ r, IsHalf γ (h x) η a e r → ∀ (n : ℕ) (l : ℝ) (p : Dec hWin 1) (V : Region), r n = some (l, p) →
              IsComp (onSphere (win (halfImage η a e))) V → l = (outward η a e).firstIn V →
              IsBlock γ (h x) (outward η a e) V p → pt (η.η (a + e.sign * q)) ∈ V →
              ∀ i : Side, increment γ (h x) η i a (a + e.sign * q) =
                F e i (DBead.mk γ p, filledIn γ (h x) η a e V q) -
                  (prefixLen γ (forget r) (e.select i.opp i) n).toReal := by
  sorry

end MoT.S19
