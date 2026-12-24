import MoT.S34ZAG

/-!
# Pieces 34.Z1'a and 34.Z1'c: Proposition 34.2 at all times at once (`48-bank.tex` 192 to 299)

`upper` is `S34ZA.upper`, `lower` is `S34ZA.lower`, literally. Both are read from `RatData` (part D), which holds almost surely
(part G). The proof does not use the sum (sumd), 34.Z1'b, nor the arcs of the disks, 35.S3b.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace MoT.S34ZA

open scoped ProbabilityTheory Filter Topology NNReal ENNReal Real Classical in
/-- **34.Z1'a [all times], upper bound.** Almost surely for all `u`, both sides and every `y` beyond the outermost hit: both lengths are
finite, and the new one is at most `L + Y_u`. -/
theorem upper : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → IGBlueprint.HField} {c : Ω → IGBlueprint.Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e u y, Zip.outer (Zip.capOf x.2) e (Zip.qnt γ x u) < y → bankLen γ x.1 e (Ioc 0 y) < ⊤ ∧
        bankLen γ (Zip.cutNat γ x u).1 e (Ioc 0 (Zip.imgPos (Zip.capOf x.2) e (Zip.qnt γ x u) y)) < ⊤ ∧
        (bankLen γ (Zip.cutNat γ x u).1 e (Ioc 0 (Zip.imgPos (Zip.capOf x.2) e (Zip.qnt γ x u) y))).toReal ≤
          (bankLen γ x.1 e (Ioc 0 y)).toReal + Zip.netPath γ x e u := by
  intro γ Ω _ P h c hγ H
  filter_upwards [ae_ratData hγ H] with ω hω
  intro x e u y hy
  have h1 := (hω e).upper (s := u) hy
  refine ⟨(hω e).finite (s := u) hy, h1.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal ((hω e).nonneg (s := u) hy) h1

open scoped ProbabilityTheory Filter Topology NNReal ENNReal Real Classical in
/-- **34.Z1'c [all times], lower bound.** Almost surely for all `u`: the new length is at least `L + Y_u`. -/
theorem lower : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → IGBlueprint.HField} {c : Ω → IGBlueprint.Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e u y, Zip.outer (Zip.capOf x.2) e (Zip.qnt γ x u) < y →
        ENNReal.ofReal ((bankLen γ x.1 e (Ioc 0 y)).toReal + Zip.netPath γ x e u) ≤
          bankLen γ (Zip.cutNat γ x u).1 e (Ioc 0 (Zip.imgPos (Zip.capOf x.2) e (Zip.qnt γ x u) y)) := by
  intro γ Ω _ P h c hγ H
  filter_upwards [ae_ratData hγ H] with ω hω
  intro x e u y hy
  exact (hω e).lower (s := u) hy

end MoT.S34ZA
