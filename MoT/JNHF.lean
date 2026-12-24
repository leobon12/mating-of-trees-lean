import MoT.Pf.S23_T10
import MoT.Pf.S23_T9

/-!
# 23.T10 joined

* `lemma19_2_one`: Lemma 19.2 with one function for all couplings and all times, from `Pf/S19_N5.lean`.
* `JNH.T10_half_decoder`: from it and from 23.T9(i) (typed, `Pf.S23_T9.t23_9`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.JNH

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5e MoT.Pf.S19_N5f MoT.Pf.S19_N5g MoT.Pf.S19_N5

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- **Lemma 19.2 with one function** for all coupled settings and all times: the proof of `Pf/S19_N5.lean`, which now uses a version of the
lengths that is continuous in probability and no longer the continuous path of 1.10, so there is no circle. -/
theorem lemma19_2_one : type_of% @Pf.S19_N5.lemma19_2_one := @Pf.S19_N5.lemma19_2_one

/-- **23.T10**, the half decoder. -/
theorem T10_half_decoder : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2),
    ∃ G : Side → (ℝ → ℝ × ℝ) → Chain (DBead γ 1), (∀ e, Measurable (G e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
          beads γ r = G e (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := fun γ hγ =>
  Pf.S23_T10.T10_half_decoder γ hγ MoT.Pf.S23_T9.t23_9 (lemma19_2_one γ hγ)

end MoT.JNH
