import MoT.Pf.S23_T10b
import MoT.Anc_5_text
import MoT.Pf.S19_mainA

/-!
# 23.T10: almost every half is told apart by countably many events

A chain of beads is, almost surely, a Borel function of its record (Lemma 5, records of decorated chains), and records lie in a standard Borel space.
So one countable family of Borel sets separates the chains on a set which holds almost every half.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open IGBlueprint
open MoT MoT.Sfc

noncomputable section

namespace MoT.Pf.S23_T10

/-- An optional object is coded by a sequence of bits when the object is. -/
def codeOption {Y : Type} (f : Y → ℕ → Bool) : Option Y → ℕ → Bool
  | none => fun _ => false
  | some y => fun n => Nat.casesOn n true (f y)

lemma measurable_codeOption {Y : Type} [MeasurableSpace Y] {f : Y → ℕ → Bool} (hf : Measurable f) :
    Measurable (codeOption f) := by
  refine measurable_pi_iff.2 fun n => measurable_to_bool ?_
  have key : ∀ A : Set Y, MeasurableSet A →
      (fun o => codeOption f o n) ⁻¹' {true} = some '' A → MeasurableSet ((fun o => codeOption f o n) ⁻¹' {true}) := by
    intro A hA e
    rw [e]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)
  cases n with
  | zero =>
    refine key univ MeasurableSet.univ ?_
    ext o
    cases o <;> simp [codeOption]
  | succ m =>
    refine key {y | f y m = true} ((measurable_pi_apply m).comp hf (measurableSet_singleton true)) ?_
    ext o
    cases o <;> simp [codeOption]

lemma injective_codeOption {Y : Type} {f : Y → ℕ → Bool} (hf : Injective f) : Injective (codeOption f) := by
  rintro (_ | y) (_ | z) h
  · rfl
  · exact absurd (congrFun h 0) (by simp [codeOption])
  · exact absurd (congrFun h 0) (by simp [codeOption])
  · exact congrArg some (hf (funext fun m => congrFun h (m + 1)))

/-- Raw chains of objects of a standard Borel space are coded by sequences of bits. -/
lemma exists_code_rawChain (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ g : RawChain Y → ℕ → Bool, Measurable g ∧ Injective g := by
  obtain ⟨f, hf, hfi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℝ × Y)
  refine ⟨fun r k => codeOption f (r k.unpair.1) k.unpair.2, ?_, ?_⟩
  · exact measurable_pi_iff.2 fun k =>
      (measurable_pi_apply k.unpair.2).comp ((measurable_codeOption hf).comp (measurable_pi_apply k.unpair.1))
  · intro r s h
    funext i
    refine injective_codeOption hfi (funext fun m => ?_)
    have := congrFun h (Nat.pair i m)
    simpa only [Nat.unpair_pair] using this

/-- **Separation of the halves.** -/
theorem t10_sep (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ F : Chain (DBead γ 1) → (ℕ → Bool), Measurable F ∧ ∃ S : Set (Chain (DBead γ 1)), InjOn F S ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (t : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r,
          IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e r → beads γ r ∈ S := by
  have hW : 0 < 2 - γ ^ 2 / 2 := by
    have h1 := hγ.1
    have h2 := hγ.2
    nlinarith
  obtain ⟨-, ⟨Ψ, hΨ, hae⟩, -⟩ := MoT.Anc.anc_5_text_record (n := 1) hγ hW (fillLaw γ)
  have := MoT.Anc.anc_5_text_spaces.1 hWin
  have := MoT.Anc.anc_5_text_spaces.2
  have : StandardBorelSpace (Dec hWin 1) := inferInstance
  obtain ⟨g, hg, hgi⟩ := exists_code_rawChain (Dec hWin 1)
  -- the conull set, made measurable
  have hae' : ∀ᵐ c ∂halfLaw γ, beads γ (Ψ c) = c := hae.mono fun c hc => hc.1
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae')
  refine ⟨g ∘ Ψ, hg.comp hΨ, Nᶜ, ?_, fun {Ω} _ P h ξ hC t e => ?_⟩
  · intro c hc c' hc' hcc
    have h1 : beads γ (Ψ c) = c := by
      by_contra hne; exact hc (hN hne)
    have h2 : beads γ (Ψ c') = c' := by
      by_contra hne; exact hc' (hN hne)
    rw [← h1, ← h2, hgi hcc]
  · have := hC.prob
    obtain ⟨R, hRm, hRhalf, hlaw⟩ := MoT.Pf.S19_mainA.prop19_1 γ hγ P h ξ hC t
    have hb : AEMeasurable (fun x => beads γ (R e x)) P := (measurable_beads γ 1).comp_aemeasurable (hRm e)
    have hmap : P.map (fun x => beads γ (R e x)) = halfLaw γ := map_side γ P _ (fun e => (measurable_beads γ 1).comp_aemeasurable (hRm e)) hlaw e
    have h0 : ∀ᵐ c ∂(P.map fun x => beads γ (R e x)), c ∈ Nᶜ := by
      rw [hmap, ae_iff]
      simpa using hN0
    filter_upwards [ae_of_ae_map hb h0, hRhalf, MoT.Pf.S19_N19_U.isHalf_unique γ hγ P h ξ hC t e] with x hx hH hu r hr
    rw [hu r (R e x) hr (hH e)]
    exact hx

end MoT.Pf.S23_T10
