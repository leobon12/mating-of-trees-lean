import MoT.Pf.S23_T10c
import MoT.Pf.S19_N5a
import MoT.Pf.S18_main

/-!
# 23.T10: each half is read from its own increments, by one function

The typed statement `MoT.Sfc.T10_half_decoder`, from two inputs taken as hypotheses:

* `h9` (23.T9, part (i), `MoT.Pf.S23_T11.T9`);
* `hread` (19.N19.5 with one function for all times): the increments over a given time are one Borel function of the chain
  of beads of the half.

The increments are additive over three fixed times (`ae_increment_add`, from Lemma 18.1). The separation of the halves (`t10_sep`) follows from Lemma 5 (decorated chains have records in a standard Borel space).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set IGBlueprint MoT MoT.Sfc

namespace MoT.Pf.S23_T10

/-- The increments are additive over three fixed times. -/
theorem ae_increment_add (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (s t u : ℝ) :
    ∀ᵐ x ∂P, ∀ i, increment γ (h x) (quantumCurve γ (h x) (ξ x)) i s u
      = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i s t
        + increment γ (h x) (quantumCurve γ (h x) (ξ x)) i t u := by
  have h1 := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun n => if n = 0 then s else if n = 1 then t else u) 0).1
  filter_upwards [h1] with x hx i
  obtain ⟨_, hw⟩ := hx.exists
  exact MoT.Pf.S19_N5a.increment_add hw (Or.inl (Or.inr ⟨0, by simp⟩)) (Or.inl (Or.inr ⟨1, by simp⟩))
    (Or.inl (Or.inr ⟨2, by simp⟩)) i

/-- **23.T10**, the half decoder. -/
theorem T10_half_decoder (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (h9 : MoT.Pf.S23_T11.T9)
    (hread : ∀ (e : Side) (u : ℝ), 0 ≤ u → ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u)) :
    ∃ G : Side → (ℝ → ℝ × ℝ) → Chain (DBead γ 1), (∀ e, Measurable (G e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
          beads γ r = G e (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) :=
  T10_half_decoder_of γ hγ h9 hread (fun P h ξ hC => ae_increment_add γ hγ P h ξ hC) (t10_sep γ hγ)

end MoT.Pf.S23_T10
