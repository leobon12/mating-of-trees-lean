import MoT.Pf.S23_T10
import MoT.Pf.S19_N5

/-!
# Theorem 23.3 from 23.T9

A **reduction**. It rests on two statements, taken as hypotheses:

* 23.T9, part (i) (`MoT.Pf.S23_T11.T9`): curve and field, turned by the argument of `η(1)`, are a Borel function of `Z`;
* 23.T9, part (ii) (`T9cap`): the same after the dilation which gives `η[-1,1]` capacity one.

23.T10 (`T10`: each intrinsic half is a Borel function of its own increments, one function for each side) follows from part
(i) by `MoT.Pf.S23_T10.T10_half_decoder` and the reader of the increments, `MoT.Pf.S19_N5.lemma19_2_one` (19.N19.5).
Each of the three clauses of `MoT.Sfc.thm23_3` comes from one of these, so no clause is left without a piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open IGBlueprint

namespace MoT.Pf.S23_main

open MoT.Sfc
open MoT.Pf.S23_T10 (similar_similar undo)

/-- 23.T9, part (ii). -/
def T9cap : Prop :=
  ∀ (γ : ℝ) (_ : γ ∈ Ioo (0 : ℝ) 2),
    ∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, ∃ r : ℝ, HasCap ((η x).interval (-1) 1) r ∧
          similar γ (((r⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ))) (h x, η x) =
            Φ (Z x)

/-- 23.T10. -/
def T10 : Prop :=
  ∀ (γ : ℝ) (_ : γ ∈ Ioo (0 : ℝ) 2),
    ∃ G : Side → (ℝ → ℝ × ℝ) → Chain (DBead γ 1), (∀ e, Measurable (G e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
          beads γ r = G e (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0)

/-- 23.T10 holds, given 23.T9, part (i). -/
theorem t10_of (h9 : MoT.Pf.S23_T11.T9) : T10 := fun γ hγ =>
  MoT.Pf.S23_T10.T10_half_decoder γ hγ h9 fun e u hu => MoT.Pf.S19_N5.lemma19_2_one γ hγ e u hu

/-- **Theorem 23.3** from 23.T9. -/
theorem thm23_3_of (h9 : MoT.Pf.S23_T11.T9) (h9c : T9cap) {Ω : Type} [MeasurableSpace Ω]
    (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ r, HasCap ((η x).interval (-1) 1) r ∧
        ∃ θ : ℝ, similar γ ((r⁻¹ : ℝ) : ℂ) (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    ∀ (a : ℝ) (e : Side), ∃ G : (ℝ → ℝ × ℝ) → Chain (DBead γ 1), Measurable G ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
        beads γ r = G (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := by
  intro η Z
  obtain ⟨Φ, hΦ, H⟩ := h9 γ hγ
  refine ⟨⟨Φ, hΦ, (H P h ξ hC).mono fun x hx => undo γ hx.1 hx.2⟩, ?_, fun a e => ?_⟩
  · obtain ⟨Ψ, hΨ, H'⟩ := h9c γ hγ
    refine ⟨Ψ, hΨ, ?_⟩
    filter_upwards [H P h ξ hC, H' P h ξ hC] with x hx hx'
    obtain ⟨r, hr, e⟩ := hx'
    refine ⟨r, hr, undo γ hx.1 ?_⟩
    have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hr.1).ne'
    have h0 : (starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ) ≠ 0 :=
      div_ne_zero ((map_ne_zero _).2 hx.1) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx.1))
    rw [similar_similar γ h0 hr0]
    exact e
  · obtain ⟨G, hG, H'⟩ := t10_of h9 γ hγ
    exact ⟨G e, hG e, H' P h ξ hC a e⟩

end MoT.Pf.S23_main
