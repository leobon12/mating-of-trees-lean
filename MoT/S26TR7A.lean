import QuantumZipper.Proofs.Thm18.G4CMeasCoan
import InteractingSLE.Foundations.Brownian.Harmonic
import InteractingSLE.Spec.Sec2.RestartMarkov
import Mathlib
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.TailTrivial

/-!
# 26.Tr7, part A: a Borel function from a Borel relation with one solution

If `S` is a Borel relation and, almost surely, for each of countably many random elements `X i` there is exactly one `y` with `(X i, y) ∈ S`, then this `y`
is one Borel function of `X i`, the same for all `i`. No measurability of `y` in the sample is needed (it replaces 5.M1).
-/

set_option autoImplicit false

open MeasureTheory Set

namespace MoT.S26TR7

theorem exists_solution {Ω E F ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsFiniteMeasure P] [MeasurableSpace E]
    [StandardBorelSpace E] [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F] {X : ι → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    {S : Set (E × F)} (hS : MeasurableSet S) {Q : ι → Ω → Prop} (hu : ∀ i, ∀ᵐ x ∂P, Q i x → ∃! y, (X i x, y) ∈ S) :
    ∃ f : E → F, Measurable f ∧ ∀ i, ∀ᵐ x ∂P, Q i x → (X i x, f (X i x)) ∈ S := by
  classical
  let _ := upgradeStandardBorel E
  let _ := upgradeStandardBorel F
  set ρ : Measure E := Measure.sum fun i => P.map (X i) with hρ
  have hG : NullMeasurableSet {e : E | ∃! y, (e, y) ∈ S} ρ := by
    have h1 : AnalyticSet (Prod.fst '' S) := hS.analyticSet_image measurable_fst
    have h2 : AnalyticSet ((fun p : E × F × F => p.1) '' {p | (p.1, p.2.1) ∈ S ∧ (p.1, p.2.2) ∈ S ∧ p.2.1 ≠ p.2.2}) := by
      refine MeasurableSet.analyticSet_image ?_ measurable_fst
      refine (hS.preimage (by fun_prop : Measurable fun p : E × F × F => (p.1, p.2.1))).inter
        ((hS.preimage (by fun_prop : Measurable fun p : E × F × F => (p.1, p.2.2))).inter ?_)
      exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    have e : {e : E | ∃! y, (e, y) ∈ S} =
        Prod.fst '' S ∩ ((fun p : E × F × F => p.1) '' {p | (p.1, p.2.1) ∈ S ∧ (p.1, p.2.2) ∈ S ∧ p.2.1 ≠ p.2.2})ᶜ := by
      ext e
      constructor
      · rintro ⟨y, hy, hy'⟩
        refine ⟨⟨(e, y), hy, rfl⟩, ?_⟩
        rintro ⟨⟨_, y1, y2⟩, ⟨h1, h2, h3⟩, rfl⟩
        exact h3 ((hy' _ h1).trans (hy' _ h2).symm)
      · rintro ⟨⟨⟨_, y⟩, hy, rfl⟩, hn⟩
        refine ⟨y, hy, fun y' hy' => ?_⟩
        by_contra hne
        exact hn ⟨(_, y', y), ⟨hy', hy, hne⟩, rfl⟩
    rw [e]
    exact (QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet_of_sFinite h1 ρ).inter (QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet_of_sFinite h2 ρ).compl
  obtain ⟨T, hTG, hT, hTe⟩ := hG.exists_measurable_subset_ae_eq
  set W : Set (E × F) := S ∩ Prod.fst ⁻¹' T with hW
  have hWm : MeasurableSet W := hS.inter (hT.preimage measurable_fst)
  have := hWm.standardBorel
  have hinj : Function.Injective fun w : W => w.1.1 := by
    rintro ⟨⟨e, y⟩, h1, h2⟩ ⟨⟨e', y'⟩, h1', h2'⟩ (rfl : e = e')
    obtain rfl := (hTG h2).unique h1 h1'
    rfl
  have hemb := (measurable_fst.comp measurable_subtype_coe : Measurable fun w : W => w.1.1).measurableEmbedding hinj
  obtain ⟨f, hf, hfe⟩ := hemb.exists_measurable_extend (measurable_snd.comp measurable_subtype_coe : Measurable fun w : W => w.1.2)
    fun _ => inferInstance
  refine ⟨f, hf, fun i => ?_⟩
  have h1 : ∀ᵐ e ∂P.map (X i), e ∈ {e : E | ∃! y, (e, y) ∈ S} → e ∈ T := by
    have h2 : ∀ᵐ e ∂ρ, e ∈ {e : E | ∃! y, (e, y) ∈ S} → e ∈ T := hTe.mono fun e he => (iff_of_eq he).2
    exact (Measure.absolutelyContinuous_of_le (Measure.le_sum (fun i => P.map (X i)) i)).ae_le h2
  filter_upwards [ae_of_ae_map (hX i) h1, hu i] with x hx hx' hQ
  obtain ⟨y, hy, -⟩ := hx' hQ
  have h3 := congrFun hfe ⟨(X i x, y), hy, hx (hx' hQ)⟩
  have h4 : f (X i x) = y := h3
  rwa [h4]

end MoT.S26TR7
