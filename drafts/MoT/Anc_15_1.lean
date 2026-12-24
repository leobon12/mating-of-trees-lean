import MoT.Anc15Def
import IGBlueprint.Lib.N7_1

/-! # Anchor of Lemma 15.1, first half (label `l:incoming`; `paper/parts/20-incoming.tex`, lines 10 to 25) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Lemma 15.1, first half (the incoming arc at a contact), with the contact chosen by the local time of the driver.**

Let `0 < w < k/2`, `ρ = w - 2`, `p = 2w/k`, and let `η` be chordal `SLE_k(0; ρ)`, that is the word right `[(0,ρ)]`, with driver `U` and force
point `V`. Let `ℓ` be the local time of the zero set `{V = U}`, of index `(1-p)/2`, normalized by the count of gaps, `T_s` its right inverse
and `x_s = η(T_s)`.
1. Under `ds ⊗ P` the point `x_s` has the density `C x^{-p}` on `(0,∞)`; `Q x` is the conditional law, given `x_s = x`, of the arc of `η` from `0`
   up to `x`. (Laws of stopped paths: repair P5 of `docs/reading/sections-14-16.md`.)
2. For almost every `x` the arc is a simple curve from `0` to `x`, and its image under `z ↦ z/(x-z)` is chordal `SLE_k` with right adjacent
   force `ρ` and the force `k - w` at `-1`.
3. "Thus the incoming arc, reversed and mapped by `J_x(z) = 1 - x/z` from `x` to zero, is locally absolutely continuous at its launch relative
   to" `SLE_k(ρ; k-w)` from `0` to `∞`. (By 2 the reversed and mapped arc has the law `reverseLaw (chordal …)` for every `x`: `exchange_toContact`.)

**Difference from the text** (`docs/reading/sections-14-16.md` 2.1, nodes A1 to A3; accepted in `docs/reading/sections-15-16-second.md`, Section 1). The text chooses the contact by the
quantum count `m_h` of Section 14 (the contact Palm law of Lemma 14.4); then the force at `-1`, and the right force of the reversed arm, is `w`.
Here the contact is chosen by the local time, and this force is `k - w`. For `w = k/2` the two agree. The second half of the text's lemma
(reversal) is clause 3. -/
theorem anc_15_1 (γ w : ℝ) (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    let k := γ ^ 2
    let P := stageLaw k (.one .right 0 (w - 2))
    let W : Word := ⟨[(-1, k - w)], [(0, w - 2)]⟩
    ∃ (ℓ : Stage → ℝ≥0 → ℝ≥0) (C : ℝ) (Q : ℝ → Measure Curve),
      (∀ t, AEMeasurable (fun a => ℓ a t) P) ∧
      (∀ᵐ a ∂P, Lev.IsClock (contactTimes a) (ℓ a) ∧ Lev.GapClock ((1 - 2 * w / k) / 2) (contactTimes a) (ℓ a)) ∧
      0 < C ∧ AEMeasurable Q (volume.restrict (Ioi 0)) ∧ (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), IsProbabilityMeasure (Q x)) ∧
      (∀ F : ℝ × Curve → ℝ≥0∞, Measurable F →
        ∫⁻ a, ∫⁻ s, F (contactPoint (ℓ a) a s, a.segment (Lev.invR (ℓ a) s)) ∂Lev.leb ∂P =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (C * x ^ (-(2 * w / k))) * ∫⁻ c, F (x, c) ∂Q x) ∧
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        (∀ᵐ c ∂Q x, c.Simple ∧ c.start = pt 0 ∧ c.finish = realPt x ∧ c.trace ⊆ closure half) ∧
        HasLawOn (Q x) (fun c => c.map (toContact x)) (chordal k W)) ∧
      LocAbsCont (reverseLaw (chordal k W)) (adjLaw k (w - 2) (k - w)) := by
  sorry

/-! ## Tests -/

/-- The word of the arc is legal, with one separate mark: its law is an honest chordal law, and the reversal `n6_5` applies to it. -/
theorem anc_15_1_word {k w : ℝ} (hw : 0 < w) (hw' : w < k / 2) :
    (⟨[(-1, k - w)], [(0, w - 2)]⟩ : Word).cum .left 1 = k - w ∧ -2 < k - w ∧ -2 < w - 2 ∧
      (⟨[(-1, k - w)], [(0, w - 2)]⟩ : Word).atMostOne := by
  refine ⟨?_, by linarith, by linarith, fun s => ?_⟩
  · change (∑ i : Fin 1, if |([((-1 : ℝ), k - w)].get i).1| ≤ 1 then ([((-1 : ℝ), k - w)].get i).2 else 0) = k - w
    rw [Fin.sum_univ_one]; simp
  cases s
  · rintro x ⟨⟨b, hb⟩, -⟩ y ⟨⟨b', hb'⟩, -⟩
    simp [Word.atSide, Side.select] at hb hb'
    rw [hb.1, hb'.1]
  · rintro x ⟨⟨b, hb⟩, hx⟩
    simp [Word.atSide, Side.select] at hb
    exact absurd hb.1 hx

/-- The index of the local time lies in `(0, 1/2)`, and the density `x^{-p}` is integrable at `0`. -/
theorem anc_15_1_index {k w : ℝ} (hw : 0 < w) (hk : 0 < k) (hw' : w < k / 2) :
    (1 - 2 * w / k) / 2 ∈ Ioo (0 : ℝ) (1 / 2) ∧ -1 < -(2 * w / k) := by
  have h1 : 0 < 2 * w / k := by positivity
  have h2 : 2 * w / k < 1 := by rw [div_lt_one hk]; linarith
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end MoT.Anc
