import MoT.S26J2A
import MoT.Pf.S27_G1
import MoT.S32LMC

/-!
# 26.Tr11, part G: the times of the tagged bead are measurable for the completed law
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk26

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {m : ℝ≥0 → Ω → ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ}

theorem aem_tagLab [IsProbabilityMeasure P] (hZ : Measurable fun p : Ω × ℝ≥0 => Z p.2 p.1) (hm : ∀ t, AEMeasurable (m t) P)
    (hc : ∀ᵐ x ∂P, IsClock (simMin (path Z x)) (path m x)) {μ : Measure (Exper Ω)} (hμ : μ.map (fun q => q.1.1) ≪ P)
    (hin : ∀ᵐ q ∂μ, q.2 * bankY Z q.1 ≤ bankY Z (q.1.1, tagClose m Z q)) :
    AEMeasurable (tagLab m Z) μ ∧ AEMeasurable (tagOpen m Z) μ ∧ AEMeasurable (tagClose m Z) μ := by
  have hf : Measurable fun q : Exper Ω => q.1.1 := measurable_fst.comp measurable_fst
  -- the values at rational labels
  have hR : ∀ s : ℝ≥0, AEMeasurable (fun x => invR (path m x) s) P := fun s => by
    have h1 : (P.map fun x => (x, s)).map Prod.fst ≪ P := by
      rw [Measure.map_map measurable_fst measurable_prodMk_right]
      show P.map id ≪ P
      rw [Measure.map_id]
    exact (S26J2.aem_invR hm hc h1).comp_measurable measurable_prodMk_right
  have hV : ∀ s : ℝ≥0, AEMeasurable (fun q : Exper Ω => bankY Z (q.1.1, invR (path m q.1.1) s)) μ := fun s => by
    have h1 : AEMeasurable (fun x => bankY Z (x, invR (path m x) s)) P :=
      ((measurable_snd.comp hZ).neg).comp_aemeasurable (aemeasurable_id.prodMk (hR s))
    exact (h1.mono_ac hμ).comp_measurable hf
  have hA : ∀ s : ℝ≥0, NullMeasurableSet {q : Exper Ω | q.2 * bankY Z q.1 ≤ bankY Z (q.1.1, invR (path m q.1.1) s)} μ := fun s =>
    nullMeasurableSet_le (measurable_snd.mul ((measurable_snd.comp hZ).neg.comp measurable_fst)).aemeasurable (hV s)
  set T : Exper Ω → ℝ≥0∞ := fun q => ⨅ s : ℚ≥0, ({q : Exper Ω | q.2 * bankY Z q.1 ≤ bankY Z (q.1.1, invR (path m q.1.1) (s : ℝ≥0))}ᶜ.indicator
    (fun _ => (⊤ : ℝ≥0∞)) q + ((s : ℝ≥0) : ℝ≥0∞)) with hT
  have hTm : AEMeasurable T μ := AEMeasurable.iInf fun s => ((aemeasurable_const).indicator₀ (hA s).compl).add aemeasurable_const
  have hL : AEMeasurable (tagLab m Z) μ := by
    refine hTm.ennreal_toNNReal.congr ?_
    filter_upwards [ae_of_ae_map hf.aemeasurable (hμ.ae_le hc), hin] with q h1 h2
    set S : Set ℝ≥0 := {s | q.2 * bankY Z q.1 ≤ bankY Z (q.1.1, invR (path m q.1.1) s)} with hS
    have hne : S.Nonempty := ⟨_, h2⟩
    have hup : ∀ s ∈ S, ∀ t, s ≤ t → t ∈ S := fun s hs t hst => by
      have h3 : invR (path m q.1.1) s ≤ invR (path m q.1.1) t := Pf.S27_G1.invR_mono h1 hst
      have h4 := (S32LM.invR_mem h1 t _ h3).2
      exact le_trans (show _ ≤ _ from hs) (neg_le_neg h4)
    have h5 : T q = ((sInf S : ℝ≥0) : ℝ≥0∞) := by
      refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun s => ?_)
      · obtain ⟨c', h6, h7⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
        obtain ⟨s, hs, hsc⟩ := (csInf_lt_iff (OrderBot.bddBelow S) hne).1 (ENNReal.coe_lt_coe.1 h6)
        obtain ⟨r, hr1, hr2⟩ := S26J2.rat_btwn hsc
        have hr : (r : ℝ≥0) ∈ S := hup s hs _ hr1.le
        refine lt_of_le_of_lt (iInf_le _ r) (lt_of_le_of_lt (le_of_eq ?_) ((ENNReal.coe_lt_coe.2 hr2).trans h7))
        rw [indicator_of_notMem (notMem_compl_iff.2 (show q ∈ {q : Exper Ω | q.2 * bankY Z q.1 ≤ bankY Z (q.1.1, invR (path m q.1.1) (r : ℝ≥0))} from hr)), zero_add]
      · by_cases hs : (s : ℝ≥0) ∈ S
        · exact (ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow S) hs)).trans le_add_self
        · rw [indicator_of_mem (show q ∈ _ from hs), top_add]; exact le_top
    show (T q).toNNReal = sInf S
    rw [h5, ENNReal.toNNReal_coe]
  have hp : AEMeasurable (fun q : Exper Ω => (q.1.1, tagLab m Z q)) μ := hf.aemeasurable.prodMk hL
  have hac : (μ.map fun q : Exper Ω => (q.1.1, tagLab m Z q)).map Prod.fst ≪ P := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hp]; exact hμ
  exact ⟨hL, (S26J2.aem_invL hm hc hac).comp_aemeasurable hp, (S26J2.aem_invR hm hc hac).comp_aemeasurable hp⟩

end MoT.S26TR11
