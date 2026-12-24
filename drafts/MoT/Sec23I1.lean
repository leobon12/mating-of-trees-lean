/- 23.I1: for a fixed time `c`, records of intervals before `c` are independent of records of
intervals after `c`.

Words: `intervalRec`, `incr`, `xRec` of `MoT.Sec23Words` and `MoT.Sec23Records`
(branch s23-t3); `Coupled`, `quantumCurve`, `IsHalf`, `beads`, `halfLaw`, `lengthPair`, `IsPair` of
Sections 17-19. No new definition.

`i23_1` is the hypothesis `hI1` of `t23_3_indep` and `t23_3_cond`, word for word, for the sample of
Theorem 1.9: `η` is any version of the quantum curve and `Z` any version of the pair. `η` and `Z`
are asked nothing but to agree almost surely with `quantumCurve` and with a continuous version of the
increments; the conditions of `t23_3_indep` (continuity for every `ω`, measurability) are not needed
here, and the existence of versions that have them is not part of this node.

Its three hypotheses:
* `h191` is the conclusion of `MoT.Sfc.prop19_1` for this sample;
* `h193` is the last clause of `MoT.Sfc.thm19_3` for this sample;
* `hread` is the conclusion of `i23_1_read`: the record of `[a, b]` is a Borel function of the beads
  of a half at `c` that contains `[a, b]` (the past half `left` if `b ≤ c`, the future half `right`
  if `c ≤ a`). This is the sentence "`X_I` is a Borel function of each intrinsic half containing `I`". -/
import MoT.SfcCone
import MoT.Sec23Records

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set IGBlueprint MoT MoT.Sec23 MoT.Sfc

namespace MoT.Sec23I1

theorem i23_1_read {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (q : ι → ℝ) (γ : ℝ)
    (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a b c : ℝ) (e : Side) (hab : a < b) (he : e.select (b ≤ c) (c ≤ a)) :
    ∃ g : Chain (DBead γ 1) → (ι × ι × ι → OnePoint ℂ), Measurable g ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) c e r →
        g (beads γ r) = intervalRec q a b (quantumCurve γ (h x) (ξ x)).η := sorry

theorem i23_1 {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (q : ι → ℝ) (γ : ℝ)
    (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ)
    (h191 : ∀ c : ℝ, ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) c e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ))
    (h193 : ∀ (a : ℝ) (e : Side), ∃ g : Chain (DBead γ 1) → ℝ → ℝ × ℝ, Measurable g ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r → ∀ u, 0 ≤ u →
        g (beads γ r) u = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (a + e.sign * u) -
          lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) a)
    (hread : ∀ (a b c : ℝ) (e : Side), a < b → e.select (b ≤ c) (c ≤ a) →
      ∃ g : Chain (DBead γ 1) → (ι × ι × ι → OnePoint ℂ), Measurable g ∧
        ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) c e r →
          g (beads γ r) = intervalRec q a b (quantumCurve γ (h x) (ξ x)).η)
    (η : Ω → ℝ → ℂ) (hη : ∀ᵐ x ∂P, η x = (quantumCurve γ (h x) (ξ x)).η)
    (Z : Ω → C(ℝ, ℝ × ℝ)) (hZ : ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x)) (Z x))
    (c : ℝ) (A B : ℕ → ℝ × ℝ) (hA : ∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c)
    (hB : ∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) :
    IndepFun (fun x m => xRec q (A m).1 (A m).2 (η x) (Z x))
      (fun x m => xRec q (B m).1 (B m).2 (η x) (Z x)) P := sorry

end MoT.Sec23I1
