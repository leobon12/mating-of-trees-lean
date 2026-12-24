import MoT.S33P4F

/-!
# Piece 33.J1: the disks of the chord and the records

`ae_nice`: almost surely the disks of the forests and the beads of the exteriors can be read in every chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem side_law (hγ : Range γ) (H : Setting γ P h c) (e : Side) :
    HasLawOn P (fun ω => (exterior γ e (one (h ω, c ω)), forestOf γ (h ω, c ω) e)) ((wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) := by
  have h1 := (thm31_1_sides hγ H).1
  cases e
  · exact HasLawOn.trans' h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · exact HasLawOn.trans' h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

/-- **The disks of the forests and the beads of the exteriors can be read in every chart.** -/
theorem ae_nice (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, NiceDisks γ (h ω, c ω) ∧
      ∀ e r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → ∀ i, (r i).isSome → S34J1.Full2 γ (fieldAt r i) := by
  have hγ' := range_mem hγ
  have hs : SFinite (diskSeed γ) := by have := MoT.GEN.isProb_diskSeed hγ'; infer_instance
  have hs' : SFinite (diskField γ 2) := by unfold diskField; infer_instance
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := S34J1.exists_full (μ := diskField γ 2 + diskSeed γ) hγ'
    (ae_add_measure_iff.2 ⟨S34J1.field_full2 hγ, S34J1.seed_full2 hγ⟩)
  obtain ⟨b1, b2⟩ := ae_add_measure_iff.1 a3
  have h1 : ∀ᵐ ω ∂P, ∀ e, (∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      ∀ v, S34J1.diskSet γ A a4 ((forestOf γ (h ω, c ω) e).disk v) ∨ (forestOf γ (h ω, c ω) e).disk v = default := by
    refine ae_all_iff.2 fun e => ?_
    refine HasLawOn.ae (side_law hγ H e) (p := fun q => (∀ r, plainBeads γ r = q.1 → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      ∀ v, S34J1.diskSet γ A a4 (q.2.disk v) ∨ q.2.disk v = default) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S34J1.wedge_ae hγ a1 a4 b1),
      Measure.quasiMeasurePreserving_snd.ae (S34J1.forest_ae hγ e a1 a4 a5 b2)] with q hq1 hq2
    exact ⟨hq1, hq2⟩
  filter_upwards [h1] with ω k1
  refine ⟨fun e v g hg hp => ?_, fun e r hr i hi => a2 _ ((k1 e).1 r hr i hi)⟩
  rcases (k1 e).2 v with h2 | h2
  · rw [← hg] at h2
    have h3 : g ∈ A := h2
    exact (a2 _ h3).nice hγ'
  · rw [← hg, S34J1.mk_default hγ'.1] at h2
    obtain ⟨c', rfl⟩ := h2
    unfold perim at hp
    rw [S34J1.rootLen_const hγ'.1] at hp
    simp at hp

/-- **33.J1, the disks of the chord and the records.** -/
theorem chord_match : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Range γ) (H : Setting γ P h c),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e, (∀ U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
          For.RDisk.mk γ (bubbleField γ x.1 b) = For.RDisk.mk γ (bubbleField γ x.1 b') ∧
          perim γ (bubbleField γ x.1 b) = perim γ (bubbleField γ x.1 b') ∧ (b.op = ⊥ ↔ b'.op = ⊥) ∧
          openLen γ e x.1 b = openLen γ e x.1 b') ∧
        (∀ U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U') ∧
        ∀ d, IsExtList γ x e d → Matches γ x e d.out (forestOf γ x e) := by
  intro γ Ω _ P h c hγ H
  have hg := range_mem hγ
  have hcr := crit_nonpos hγ
  obtain ⟨-, k2, -⟩ := MoT.S28C4.n28_C4 γ 0 0 hg hcr hcr
  have hf : ∀ᵐ ω ∂P, ∀ e, ∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → SideShape γ e r (forestOf γ (h ω, c ω) e) ∧ GoodExt γ e r :=
    ae_all_iff.2 fun e => S33P4.side_facts hγ H e
  filter_upwards [ae_chord hγ H, clock hγ H, ae_smp hγ H, ae_nice hγ H, HasLawOn.ae (one_law hγ H) k2, hf, S33P4.clock_iff hγ H, MoT.S29N3B.exterior_beads hγ H]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 _ e
  obtain ⟨d₀, φ, S⟩ := h3
  obtain ⟨hd, hd'⟩ := h5.2.2 e
  refine one_side_match hg S h4.1 h7.1 hd fun d hd => ?_
  have hr := (hd' d hd).symm
  obtain ⟨g1, g2⟩ := h6 e d.out hr
  exact ⟨⟨h1.2, h1.1, hd, g2, h4.2 e d.out hr, h8.1 e, fun U hU hO => h8.2 U hU e hO, h2.2.2.2⟩, g1⟩

end MoT.S33J1
