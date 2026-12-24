import InteractingSLE.Spec.Sec7.Aux122DisintMart
import Mathlib
import QuantumZipper.Proofs.Probability.BMExistence

/-!
# 31.B2a, part A: two abstract lemmas

* `exists_section`: a group acts on a standard Borel space `X`, `mk` is the quotient map, and `S` is a Borel set which meets each orbit in at most one point, with
  trivial stabilizer. Then `mk '' S` is measurable, and there is a measurable map which gives back the points of `S` from their orbits (Lusin and Souslin).
* `ae_eq_of_section`: two random measures on `T × D` which agree almost surely on each measurable set, agree almost surely, if the marks are carried by
  such a set of orbits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace MoT.S31B2A

open InteractingSLE.Sec7

/-- **A Borel section on a slice.** -/
theorem exists_section {G X Y : Type} [MeasurableSpace G] [StandardBorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {mk : X → Y} (hY : ∀ A : Set Y, MeasurableSet (mk ⁻¹' A) → MeasurableSet A) {T : G × X → X} (hT : Measurable T)
    (hmk : ∀ x y, mk x = mk y ↔ ∃ g, y = T (g, x)) {S : Set X} (hS : MeasurableSet S)
    (hinj : InjOn T (univ ×ˢ S)) (hone : ∀ x ∈ S, ∀ y ∈ S, mk x = mk y → x = y) :
    MeasurableSet (mk '' S) ∧ ∃ r : Y → X, Measurable r ∧ ∀ x ∈ S, r (mk x) = x := by
  have him : ∀ B ⊆ S, MeasurableSet B → MeasurableSet (mk '' B) := fun B hB hBm => by
    refine hY _ ?_
    have e : mk ⁻¹' (mk '' B) = T '' (univ ×ˢ B) := by
      ext y
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨g, rfl⟩ := (hmk x y).1 h
        exact ⟨(g, x), ⟨mem_univ _, hx⟩, rfl⟩
      · rintro ⟨⟨g, x⟩, ⟨-, hx⟩, rfl⟩
        exact ⟨x, hx, (hmk _ _).2 ⟨g, rfl⟩⟩
    rw [e]
    exact (MeasurableSet.univ.prod hBm).image_of_measurable_injOn hT (hinj.mono (prod_mono_right hB))
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let r : Y → X := fun y => if h : ∃ x ∈ S, mk x = y then h.choose else x₀
  have hr : ∀ x ∈ S, r (mk x) = x := fun x hx => by
    have h : ∃ x' ∈ S, mk x' = mk x := ⟨x, hx, rfl⟩
    show (if h : ∃ x' ∈ S, mk x' = mk x then h.choose else x₀) = x
    rw [dite_eq_left h]
    exact hone _ h.choose_spec.1 _ hx h.choose_spec.2
  refine ⟨him S le_rfl hS, r, fun B hB => ?_, hr⟩
  have e : r ⁻¹' B = mk '' (S ∩ B) ∪ ((mk '' S)ᶜ ∩ {_y | x₀ ∈ B}) := by
    ext y
    by_cases h : ∃ x ∈ S, mk x = y
    · obtain ⟨x, hx, rfl⟩ := h
      simp only [mem_preimage, hr x hx, mem_union, mem_inter_iff, mem_compl_iff]
      constructor
      · intro hb; exact Or.inl ⟨x, ⟨hx, hb⟩, rfl⟩
      · rintro (⟨x', ⟨h1, h2⟩, h3⟩ | ⟨h1, -⟩)
        · rwa [← hone _ h1 _ hx h3]
        · exact absurd ⟨x, hx, rfl⟩ h1
    · have h1 : r y = x₀ := dite_eq_right h
      have h2 : y ∉ mk '' S := h
      simp only [mem_preimage, h1, mem_union, mem_inter_iff, mem_compl_iff, h2, not_false_eq_true, true_and]
      constructor
      · intro hb; exact Or.inr hb
      · rintro (⟨x', ⟨h3, -⟩, h4⟩ | hb)
        · exact absurd ⟨x', h3, h4⟩ h2
        · exact hb
  rw [e]
  exact (him _ inter_subset_left (hS.inter hB)).union ((him S le_rfl hS).compl.inter (MeasurableSet.const _))

/-- Two random measures on a countably generated space which agree almost surely on each set. -/
theorem ae_eq_std {Ω Z : Type} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z] {μ ν : Ω → Measure Z}
    {B : ℕ → Set Z} (hB : ∀ n, MeasurableSet (B n)) (hU : ⋃ n, B n = univ) (hf : ∀ᵐ ω ∂P, ∀ n, μ ω (B n) < ⊤)
    (h : ∀ A, MeasurableSet A → ∀ᵐ ω ∂P, μ ω A = ν ω A) : ∀ᵐ ω ∂P, μ ω = ν ω := by
  set C := Aux122Disint.piClosure (MeasurableSpace.countableGeneratingSet Z) with hC
  have hCc : C.Countable := Aux122Disint.countable_piClosure MeasurableSpace.countable_countableGeneratingSet
  have hCg : MeasurableSpace.generateFrom C = ‹MeasurableSpace Z› := by
    rw [hC, Aux122Disint.generateFrom_piClosure, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hCm : ∀ A ∈ C, MeasurableSet A := fun A hA => by rw [← hCg]; exact MeasurableSpace.measurableSet_generateFrom hA
  have h1 : ∀ᵐ ω ∂P, ∀ n, ∀ A ∈ C, μ ω (A ∩ B n) = ν ω (A ∩ B n) := ae_all_iff.2 fun n => (ae_ball_iff hCc).2 fun A hA => h _ ((hCm A hA).inter (hB n))
  have h2 : ∀ᵐ ω ∂P, ∀ n, μ ω (B n) = ν ω (B n) := ae_all_iff.2 fun n => h _ (hB n)
  filter_upwards [hf, h1, h2] with ω a1 a2 a3
  refine (Measure.ext_iff_of_iUnion_eq_univ hU).2 fun n => ?_
  have : IsFiniteMeasure ((μ ω).restrict (B n)) := ⟨by rw [Measure.restrict_apply_univ]; exact a1 n⟩
  refine ext_of_generate_finite C hCg.symm (Aux122Disint.isPiSystem_piClosure _) (fun A hA => ?_) ?_
  · rw [Measure.restrict_apply (hCm A hA), Measure.restrict_apply (hCm A hA)]; exact a2 n A hA
  · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]; exact a3 n

/-- **Two random marked lists which agree almost surely on each set.** `r` reads the mark in a standard space, `mk` gives it back on `D`. -/
theorem ae_eq_of_section {Ω T 𝓓 H : Type} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace T] [MeasurableSpace.CountablyGenerated T]
    [MeasurableSpace 𝓓] [MeasurableSpace H] [MeasurableSpace.CountablyGenerated H] {mk : H → 𝓓} (hmk : Measurable mk) {r : 𝓓 → H} (hr : Measurable r)
    {D : Set 𝓓} (hD : MeasurableSet D) (hrD : ∀ d ∈ D, mk (r d) = d) {μ ν : Ω → Measure (T × 𝓓)}
    {B : ℕ → Set (T × H)} (hB : ∀ n, MeasurableSet (B n)) (hU : ⋃ n, B n = univ)
    (hf : ∀ᵐ ω ∂P, ∀ n, μ ω {q | (q.1, r q.2) ∈ B n} < ⊤)
    (h0 : ∀ᵐ ω ∂P, μ ω {q | q.2 ∉ D} = 0) (h : ∀ A, MeasurableSet A → ∀ᵐ ω ∂P, μ ω A = ν ω A) : ∀ᵐ ω ∂P, μ ω = ν ω := by
  have hR : Measurable fun q : T × 𝓓 => (q.1, r q.2) := measurable_fst.prodMk (hr.comp measurable_snd)
  have hM : Measurable fun q : T × H => (q.1, mk q.2) := measurable_fst.prodMk (hmk.comp measurable_snd)
  have key : ∀ᵐ ω ∂P, (μ ω).map (fun q => (q.1, r q.2)) = (ν ω).map fun q => (q.1, r q.2) := by
    refine ae_eq_std hB hU ?_ fun A hA => ?_
    · filter_upwards [hf] with ω hω n
      rw [Measure.map_apply hR (hB n)]
      exact hω n
    · filter_upwards [h _ (hR hA)] with ω hω
      rw [Measure.map_apply hR hA, Measure.map_apply hR hA, hω]
  have back : ∀ m : Measure (T × 𝓓), m {q | q.2 ∉ D} = 0 → (m.map fun q => (q.1, r q.2)).map (fun q => (q.1, mk q.2)) = m := fun m hm => by
    rw [Measure.map_map hM hR]
    refine (Measure.map_congr ?_).trans Measure.map_id
    have h1 : ∀ᵐ q ∂m, q.2 ∈ D := hm
    filter_upwards [h1] with q hq
    exact Prod.ext rfl (hrD _ hq)
  filter_upwards [key, h0, h _ (measurable_snd hD.compl)] with ω a1 a2 a3
  have a4 : ν ω {q | q.2 ∉ D} = 0 := a3.symm.trans a2
  rw [← back _ a2, a1, back _ a4]

/-- **Transfer to a second sample.** `N` is the code of `x`, read by `L` and decoded by `Ψ`. If `N'` has the law of `N`, then each numerical function of the
code of `Ψ N'` is almost surely that of `N'`. -/
theorem transfer {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] {P : Measure Ω} {N N' : Ω → Z}
    (hid : IdentDistrib N' N P P) {x : Ω → X} {Ψ : Z → X} (hΨ : Measurable Ψ) (hx : ∀ᵐ ω ∂P, Ψ (N ω) = x ω) {L : X → Z}
    (hL : AEMeasurable L (P.map fun ω => Ψ (N' ω))) (hN : ∀ ω, L (x ω) = N ω) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, f (L (Ψ (N' ω))) = f (N' ω) := by
  have h1 : (P.map N').map Ψ = P.map fun ω => Ψ (N' ω) := AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hid.aemeasurable_fst
  have h2 : AEMeasurable (fun n => L (Ψ n)) (P.map N') := (h1 ▸ hL).comp_measurable hΨ
  obtain ⟨g, hg, h3⟩ := h2
  have h3' : ∀ᵐ n ∂P.map N, L (Ψ n) = g n := by rw [← hid.map_eq]; exact h3
  have h4 : ∀ᵐ ω ∂P, L (Ψ (N' ω)) = g (N' ω) := ae_of_ae_map hid.aemeasurable_fst h3
  have h5 : ∀ᵐ ω ∂P, L (Ψ (N ω)) = g (N ω) := ae_of_ae_map hid.aemeasurable_snd h3'
  have hE : MeasurableSet {n | f (g n) = f n} := measurableSet_eq_fun (hf.comp hg) hf
  have h6 : ∀ᵐ n ∂P.map N, f (g n) = f n := by
    refine (ae_map_iff hid.aemeasurable_snd hE).2 ?_
    filter_upwards [h5, hx] with ω a b
    have c : g (N ω) = N ω := by rw [← a, b, hN]
    rw [c]
  have h7 : ∀ᵐ n ∂P.map N', f (g n) = f n := by rw [hid.map_eq]; exact h6
  filter_upwards [h4, ae_of_ae_map hid.aemeasurable_fst h7] with ω a b
  rw [a]; exact b

end MoT.S31B2A
