import MoT.Anc11Slit

/-! # Anchor 11.2 (text Lemma 11.2, `l:matchfinite`, `paper/parts/13-roots.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Text 11.2 (equal lengths on the forced finite slit).** `w > k/2`. In the sample of §11.2 almost
surely: the map `f` has boundary values on the real line, the root `0` of the slit has the two accesses
`-1` and one `y > 0`, the intervals `[-1, 0]` and `[0, y]` are paired by `f` (each point of one with
exactly one point of the other), and **for all paired points `x' ≤ 0 ≤ y'` the quantum lengths of
`[x', 0]` and `[0, y']` for `H = f^*K₀ - C` are equal**, and finite.

The first three assertions are the sentences before the lemma; they are repeated here, so that the last one
speaks about something. Repair G5 (`docs/reading/sections-11-13.md`) concerns the proof only.

The lengths are on `ℝ ∖ {-1, 0}`, that is off both insertions (`qLenOn`); the second and third clause say that they are the limit of the
length approximations, finite on compact sets off the marks, without atoms and of full support (repair of the independent reader:
without them the equality could be `0 = 0`). -/
theorem anc_11_2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hS : SlitSample γ w P S G σ) :
    ∀ᵐ ω ∂P,
      (∀ x : ℝ, Tendsto (slitMap (S ω)) (𝓝[H] (x : ℂ)) (𝓝 (bdry (slitMap (S ω)) x))) ∧
      QuantumZipper.IsVagueLimitOnR {-1, 0}ᶜ (lenSeq γ (fieldS γ w σ (S ω) (G ω)))
        (qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω))) ∧
      diffuseSupport {-1, 0}ᶜ (qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω))) ∧
      ∃ y : ℝ, 0 < y ∧ (∀ x : ℝ, bdry (slitMap (S ω)) x = 0 ↔ x = -1 ∨ x = y) ∧
        (∀ x' ∈ Icc (-1 : ℝ) 0, ∃! y', y' ∈ Icc 0 y ∧
          bdry (slitMap (S ω)) x' = bdry (slitMap (S ω)) y') ∧
        (∀ y' ∈ Icc (0 : ℝ) y, ∃! x', x' ∈ Icc (-1 : ℝ) 0 ∧
          bdry (slitMap (S ω)) x' = bdry (slitMap (S ω)) y') ∧
        ∀ x' ∈ Icc (-1 : ℝ) 0, ∀ y' ∈ Icc (0 : ℝ) y,
          bdry (slitMap (S ω)) x' = bdry (slitMap (S ω)) y' →
            qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω)) (Icc x' 0) =
              qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω)) (Icc 0 y') ∧
            qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω)) (Icc x' 0) < ⊤ := by
  sorry

end MoT.Anc
