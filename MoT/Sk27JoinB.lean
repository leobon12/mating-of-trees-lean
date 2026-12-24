import MoT.S16RAJ

/-!
# Section 27, the join, part B: transfer between samples and laws

* `raw_of_sample`: the converse of `S16RA.every_presentation`: what holds for the sample holds for a presentation of almost every chain of the wedge.
* `borel_on_chains`: a function of collections which is measurable and depends on the chain only is a measurable function of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk27

variable {γ : ℝ}

/-! ## From the sample to almost every collection, and back -/

section Transfer

variable {W : ℝ} {n : ℕ}

/-- **The converse of 28.J1.** If a random collection on a standard Borel space has the chain law of the decorated wedge, then almost every sample
of the wedge has the chain of a point of any given set of full measure. -/
theorem raw_of_sample (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (μ : Measure (Fin n → Curve)) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : Ω → RawChain (Dec hWin n)}
    (hm : HasLawOn P (fun ω => beads γ (m ω)) ((rawDecorated γ W μ).map (beads γ))) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ r ∂rawDecorated γ W μ, ∃ ω, p ω ∧ beads γ (m ω) = beads γ r := by
  have := S16RA.std_rawDec n
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  obtain ⟨hm1, hm2⟩ := hm
  have hB : Measurable (hm1.mk _) := hm1.measurable_mk
  have he := hm1.ae_eq_mk
  have hl : P.map (hm1.mk _) = (rawDecorated γ W μ).map (beads γ) := by rw [← hm2]; exact (Measure.map_congr he).symm
  have h2 := ae_of_ae_map hB.aemeasurable (hl ▸ h1)
  have h3 := S16RA.ae_fibre (μ := P) hB hΨ (hp.and (he.and h2))
  rw [hl] at h3
  have h4 : ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), ∃ ω, p ω ∧ beads γ (m ω) = c := by
    filter_upwards [h1, h3] with c hc hr
    obtain ⟨ω, ⟨h5, h6, h7⟩, h8⟩ := hr.exists
    exact ⟨ω, h5, by rw [h6, ← h7.1, h8, hc.1]⟩
  exact ae_of_ae_map (measurable_beads γ n).aemeasurable h4

/-- A measurable function `A` of collections which almost surely is a function `V` of the chain alone is a measurable function of the chain. -/
theorem borel_on_chains (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (μ : Measure (Fin n → Curve)) {T : Type} [MeasurableSpace T] [Inhabited T]
    {A V : RawChain (Dec hWin n) → T} (hA : Measurable A) (hAV : ∀ᵐ r ∂rawDecorated γ W μ, A r = V r)
    (hV : ∀ᵐ r ∂rawDecorated γ W μ, ∀ r', beads γ r' = beads γ r → V r' = V r) :
    ∃ G : Chain (DBead γ n) → T, Measurable G ∧ ∀ᵐ r ∂rawDecorated γ W μ, G (beads γ r) = V r := by
  have := S16RA.std_rawDec n
  have : Nonempty (RawChain (Dec hWin n)) := ⟨fun _ => none⟩
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  have hB := measurable_beads γ n
  have h2 := ae_of_ae_map hB.aemeasurable h1
  have h3 := S16RA.ae_fibre (μ := rawDecorated γ W μ) hB hΨ (hAV.and (hV.and h2))
  set κ := condDistrib id (beads γ) (rawDecorated γ W μ)
  have h4 : ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), beads γ (Ψ c) = c ∧ ∀ᵐ r ∂κ c, A r = V (Ψ c) := by
    filter_upwards [h1, h3] with c hc hr
    refine ⟨hc.1, hr.mono fun r h => ?_⟩
    have e : beads γ (Ψ c) = beads γ r := by rw [← h.1.2.2.1, h.2]
    rw [h.1.1, h.1.2.1 _ e]
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h4)
  have hG : ∀ c ∉ N, beads γ (Ψ c) = c ∧ ∀ᵐ r ∂κ c, A r = V (Ψ c) := fun c hc => not_not.1 fun h => hc (hN h)
  refine ⟨fun c => if c ∈ N then default else V (Ψ c), fun S hS => ?_, ?_⟩
  · have e : (fun c => if c ∈ N then default else V (Ψ c)) ⁻¹' S = (N ∩ {c | (default : T) ∈ S}) ∪ (Nᶜ ∩ {c | κ c (A ⁻¹' S) = 1}) := by
      ext c
      by_cases hc : c ∈ N
      · simp [hc]
      · have h5 := (hG c hc).2
        simp only [mem_preimage, hc, ite_false, mem_union, mem_inter_iff, false_and, mem_compl_iff, not_false_eq_true, true_and, false_or, mem_ofPred_eq]
        constructor
        · intro h6
          have h8 : ∀ᵐ r ∂κ c, r ∈ A ⁻¹' S := h5.mono fun r h7 => by show A r ∈ S; rw [h7]; exact h6
          exact (prob_compl_eq_zero_iff (hA hS)).1 h8
        · intro h6
          have h7 : ∀ᵐ r ∂κ c, A r ∈ S := (prob_compl_eq_zero_iff (hA hS)).2 h6
          obtain ⟨r, h8, h9⟩ := (h7.and h5).exists
          exact h9 ▸ h8
    rw [e]
    refine (hNm.inter (MeasurableSet.const _)).union (hNm.compl.inter ?_)
    exact (Kernel.measurable_coe κ (hA hS)) (measurableSet_singleton 1)
  · have h5 : ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), c ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [ae_of_ae_map hB.aemeasurable h5, hV] with r h6 h7
    rw [ite_eq_right h6]
    exact h7 _ (hG _ h6).1

end Transfer

end MoT.Sk27
