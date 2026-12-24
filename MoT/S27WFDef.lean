import MoT.S27ODI

/-! # Definitions and lemmas for `S27WF` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27WF

open MoT.For MoT.Lev

variable {γ : ℝ} {s : Side}

theorem proper_iff {G : Forest γ s} : Proper G ↔ S27OD.Fine G :=
  ⟨fun h => ⟨⟨h.path, fun v hv => ⟨hv, h.mass v hv, h.diffuse v hv⟩⟩, h.dense⟩,
    fun h => ⟨h.reg.path, h.dense, fun v hv => (h.reg.disk v hv).mass, fun v hv => (h.reg.disk v hv).diffuse⟩⟩

theorem chain_iff {r : RawChain HField} : ProperChain γ r ↔ S27OC.Good γ r := by
  constructor
  · intro h
    refine ⟨fun i hi => ⟨h.chart i hi, h.diffuse i hi, fun e x => lt_of_le_of_lt ?_ (h.finite e i hi x)⟩, h.labels, fun e i hi => ?_, fun e y => ?_⟩
    · unfold bankPos; exact le_add_self
    · rw [← S29N3B.pos_zero]; exact h.finite e i hi 0
    · obtain ⟨i, hi, x, hx⟩ := h.infinite e y
      exact ⟨i, hi, by rw [← S29N3B.pos_sup]; exact hx.trans_le (le_iSup (fun x => bankPos γ r e i x) x)⟩
  · intro h
    refine ⟨fun i hi => (h.bead i hi).len, fun i hi => (h.bead i hi).diffuse, h.labels, fun e i hi x => ?_, fun e y => ?_⟩
    · exact ENNReal.add_lt_top.2 ⟨h.start e i hi, (h.bead i hi).fin e x⟩
    · obtain ⟨i, hi, hx⟩ := h.top e y
      rw [← S29N3B.pos_sup] at hx
      exact ⟨i, hi, lt_iSup_iff.1 hx⟩

theorem wf_iff {R : Rec γ} : WellFormed R ↔ S27OD.Wf R :=
  ⟨fun h => ⟨fun e G hG => proper_iff.1 (h.forest e G hG), h.chain.imp id fun ⟨r, h1, h2⟩ => ⟨r, h1, chain_iff.1 h2⟩⟩,
    fun h => ⟨fun e G hG => proper_iff.2 (h.forest e G hG), h.chain.imp id fun ⟨r, h1, h2⟩ => ⟨r, h1, chain_iff.2 h2⟩⟩⟩

end MoT.S27WF
