import MoT.S16RAJ

/-!
# Piece 27.G4b, part A: a function of the chain which is measurable on a sample is Borel on the collections

`read_borel`: general fact, no surface theory. `Ω` is a standard Borel space with a random collection `m` whose chain has the law of the decorated
wedge; `V` is a function of collections, almost surely the same for all presentations of a chain; `V ∘ m` is almost surely a measurable function of the
sample. Then `V` is almost surely a measurable function. Proof: given the chain `c`, the sample has a conditional law `κ c`; for almost every `c` the
value of `V` is constant under `κ c`, so the event `V ∈ S` is `κ c (V ∘ m ∈ S) = 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace MoT.S27GD

variable {γ W : ℝ} {n : ℕ}

theorem read_borel (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (μ : Measure (Fin n → Curve)) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : Ω → RawChain (Dec hWin n)}
    (hm : HasLawOn P (fun ω => beads γ (m ω)) ((rawDecorated γ W μ).map (beads γ))) {T : Type} [MeasurableSpace T] [Inhabited T]
    {F : Ω → T} (hF : AEMeasurable F P) {V : RawChain (Dec hWin n) → T} (hVF : ∀ᵐ ω ∂P, V (m ω) = F ω)
    (hV : ∀ᵐ r ∂rawDecorated γ W μ, ∀ r', beads γ r' = beads γ r → V r' = V r) :
    ∃ A : RawChain (Dec hWin n) → T, Measurable A ∧ ∀ᵐ r ∂rawDecorated γ W μ, A r = V r := by
  have := S16RA.std_rawDec n
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  obtain ⟨hm1, hm2⟩ := hm
  have hB : Measurable (hm1.mk _) := hm1.measurable_mk
  have he := hm1.ae_eq_mk
  have hl : P.map (hm1.mk _) = (rawDecorated γ W μ).map (beads γ) := by rw [← hm2]; exact (Measure.map_congr he).symm
  have h2 := ae_of_ae_map hB.aemeasurable (hl ▸ h1)
  have h3 := S16RA.ae_fibre (μ := P) hB hΨ (hVF.and (hF.ae_eq_mk.and (he.and h2)))
  rw [hl] at h3
  have hb := measurable_beads γ n
  set κ := condDistrib id (hm1.mk _) P
  -- for almost every collection the measurable version of `F` is `V r` under the conditional law
  have h4 : ∀ᵐ r ∂rawDecorated γ W μ, ∀ᵐ ω ∂κ (beads γ r), hF.mk F ω = V r := by
    filter_upwards [ae_of_ae_map hb.aemeasurable h1, ae_of_ae_map hb.aemeasurable h3, hV] with r hc hr hv
    refine hr.mono fun ω h => ?_
    obtain ⟨⟨h5, h6, h7, h8⟩, h9⟩ := h
    have e : beads γ (m ω) = beads γ r := by rw [h7, ← h8.1, h9, hc.1]
    rw [← h6, ← h5, hv _ e]
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h4)
  have hG : ∀ r ∉ N, ∀ᵐ ω ∂κ (beads γ r), hF.mk F ω = V r := fun r hr => not_not.1 fun h => hr (hN h)
  refine ⟨fun r => if r ∈ N then default else V r, fun S hS => ?_, ?_⟩
  · have hFS := hF.measurable_mk hS
    have e : (fun r => if r ∈ N then default else V r) ⁻¹' S =
        (N ∩ {r | (default : T) ∈ S}) ∪ (Nᶜ ∩ {r | κ (beads γ r) (hF.mk F ⁻¹' S) = 1}) := by
      ext r
      by_cases hr : r ∈ N
      · simp [hr]
      · have h5 := hG r hr
        simp only [mem_preimage, hr, ite_false, mem_union, mem_inter_iff, false_and, mem_compl_iff, not_false_eq_true, true_and, false_or, mem_ofPred_eq]
        constructor
        · intro h6
          have h8 : ∀ᵐ ω ∂κ (beads γ r), ω ∈ hF.mk F ⁻¹' S := h5.mono fun ω h7 => by show hF.mk F ω ∈ S; rw [h7]; exact h6
          exact (prob_compl_eq_zero_iff hFS).1 h8
        · intro h6
          have h7 : ∀ᵐ ω ∂κ (beads γ r), hF.mk F ω ∈ S := (prob_compl_eq_zero_iff hFS).2 h6
          obtain ⟨ω, h8, h9⟩ := (h7.and h5).exists
          exact h9 ▸ h8
    rw [e]
    refine (hNm.inter (MeasurableSet.const _)).union (hNm.compl.inter ?_)
    exact ((Kernel.measurable_coe κ hFS).comp hb) (measurableSet_singleton 1)
  · have h5 : ∀ᵐ r ∂rawDecorated γ W μ, r ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    exact h5.mono fun r h => ite_eq_right h

end MoT.S27GD
