import MoT.Num.N24_8

/-!
# 24.9: a closed set which is constant on the fibres is a function of the restriction

`read`: a random closed set of the plane which is the same for any two good samples with the same value of `F` is a measurable rule of `F`. The sets of the values of `F` for which the closed set meets,
or does not meet, an open set are analytic and disjoint, so a Borel set separates them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N24_9

open MoT.Num.N24_8

/-- **A closed set read from `F`.** `r ω` is a closed set for each good `ω ∈ S`, the event "`r ω` meets `U`" is measurable for each open `U`, and `r` is the same for two good samples with the same value of `F`. Then `r` is almost surely a
measurable rule `T` of `F`. -/
theorem read {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X}
    (hF : Measurable F) {r : Ω → Set ℂ} {S : Set Ω} (hS : ∀ᵐ ω ∂P, ω ∈ S) {M : Set ℂ → Set Ω} (hM : ∀ U, IsOpen U → MeasurableSet (M U))
    (h1 : ∀ ω ∈ S, ∀ U, IsOpen U → ((r ω ∩ U).Nonempty ↔ ω ∈ M U)) (h2 : ∀ ω ∈ S, IsClosed (r ω)) (h3 : ∀ ω ∈ S, ∀ ω' ∈ S, F ω = F ω' → r ω = r ω') :
    ∃ T : X → Set ℂ, (∀ U, IsOpen U → MeasurableSet {x | (T x ∩ U).Nonempty}) ∧ ∀ᵐ ω ∂P, r ω = T (F ω) := by
  let _ := upgradeStandardBorel X
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  set S' : Set Ω := Nᶜ with hS'
  have sS : S' ⊆ S := fun ω h => by by_contra h'; exact h (hN h')
  have aS : ∀ᵐ ω ∂P, ω ∈ S' := measure_eq_zero_iff_ae_notMem.1 hN0
  have mS : MeasurableSet S' := hNm.compl
  -- the events are read off `F`
  have sep : ∀ U, IsOpen U → ∃ B : Set X, MeasurableSet B ∧ ∀ ω ∈ S', ((r ω ∩ U).Nonempty ↔ F ω ∈ B) := fun U hU => by
    have a1 : AnalyticSet (F '' (S' ∩ M U)) := (mS.inter (hM U hU)).analyticSet_image hF
    have a2 : AnalyticSet (F '' (S' \ M U)) := (mS.diff (hM U hU)).analyticSet_image hF
    obtain ⟨B, b1, b2, b3⟩ := a1.measurablySeparable a2 (by
      rw [disjoint_left]
      rintro _ ⟨ω, hω, rfl⟩ ⟨ω', hω', e⟩
      refine hω'.2 ((h1 ω' (sS hω'.1) U hU).1 ?_)
      rw [h3 ω' (sS hω'.1) ω (sS hω.1) e]; exact (h1 ω (sS hω.1) U hU).2 hω.2)
    refine ⟨B, b3, fun ω hω => ⟨fun h => b1 ⟨ω, ⟨hω, (h1 ω (sS hω) U hU).1 h⟩, rfl⟩, fun h => ?_⟩⟩
    by_contra h'
    exact disjoint_left.1 b2 ⟨ω, ⟨hω, fun h4 => h' ((h1 ω (sS hω) U hU).2 h4)⟩, rfl⟩ h
  choose! B hBm hB using sep
  obtain ⟨N', hN', hNm', hN0'⟩ := exists_measurable_superset_of_null (ae_iff.1 (pick hF aS))
  have good : ∀ x ∈ N'ᶜ, ∃ ω ∈ S', F ω = x := fun x hx => by by_contra h; exact hx (hN' h)
  set b := TopologicalSpace.countableBasis ℂ with hb
  have bo : ∀ U ∈ b, IsOpen U := fun U hU => TopologicalSpace.isOpen_of_mem_countableBasis hU
  have hbb := TopologicalSpace.isBasis_countableBasis ℂ
  set T : X → Set ℂ := fun x => if x ∈ N'ᶜ then {p | ∀ U ∈ b, p ∈ U → x ∈ B U} else ∅ with hT
  have eq : ∀ ω ∈ S', F ω ∈ N'ᶜ → T (F ω) = r ω := fun ω hω hx => by
    rw [hT]; simp only [hx, ite_true]
    refine Subset.antisymm (fun p hp => ?_) fun p hp U hU hpU => (hB U (bo U hU) ω hω).1 ⟨p, hp, hpU⟩
    rw [← (h2 ω (sS hω)).closure_eq, hbb.mem_closure_iff]
    intro U hU hpU
    rw [inter_comm]; exact (hB U (bo U hU) ω hω).2 (hp U hU hpU)
  refine ⟨T, fun U hU => ?_, ?_⟩
  · have e : {x | (T x ∩ U).Nonempty} = N'ᶜ ∩ B U := by
      ext x; constructor
      · intro h
        by_cases hx : x ∈ N'ᶜ
        · obtain ⟨ω, hω, rfl⟩ := good x hx
          exact ⟨hx, (hB U hU ω hω).1 (by rw [← eq ω hω hx]; exact h)⟩
        · obtain ⟨p, hp, -⟩ := h
          rw [hT] at hp; simp only [hx, ite_false] at hp; exact hp.elim
      · rintro ⟨hx, h⟩
        obtain ⟨ω, hω, rfl⟩ := good x hx
        show (T (F ω) ∩ U).Nonempty
        rw [eq ω hω hx]; exact (hB U hU ω hω).2 h
    rw [e]; exact hNm'.compl.inter (hBm U hU)
  · filter_upwards [aS, ae_of_ae_map hF.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0')] with ω hω hx using (eq ω hω hx).symm

end MoT.Num.N24_9
