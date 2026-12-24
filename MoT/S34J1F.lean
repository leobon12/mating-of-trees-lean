import MoT.S33J1K
import MoT.S34J1FDef

/-!
# Pieces 34.J1 and 35.S3b, part F: every disk of the chord can be read in every chart

`chord_nice`: almost surely the length of every disk of the chord, in the chart of every sweep, is `Nice`. This is "3.A4, perimeters in all charts at
once" for the disks which the chord cuts out; it holds because these disks are the beads of the exterior wedge and the disks of the forest (33.J1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- The exterior chain and the forest of one side. -/
theorem side_law (hγ : Range γ) (H : Setting γ P h c) (e : Side) :
    HasLawOn P (fun ω => (For.exterior γ e (one (h ω, c ω)), forestOf γ (h ω, c ω) e)) ((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ e)) := by
  have h1 := (thm31_1_sides hγ H).1
  cases e
  · exact HasLawOn.trans' h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · exact HasLawOn.trans' h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

/-- **Every disk of the chord can be read in every chart.** -/
theorem chord_nice (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e U b, IsBubble (capOf (c ω)) e U b → Nice γ (bubbleField γ (h ω) b) := by
  have hγ' := Zrange hγ
  have := H.prob
  have hs : SFinite (diskSeed γ) := by have := MoT.GEN.isProb_diskSeed hγ'; infer_instance
  have hs' : SFinite (diskField γ 2) := by unfold diskField; infer_instance
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := exists_full (μ := diskField γ 2 + diskSeed γ) hγ' (ae_add_measure_iff.2 ⟨field_full2 hγ, seed_full2 hγ⟩)
  obtain ⟨b1, b2⟩ := ae_add_measure_iff.1 a3
  have h1 : ∀ᵐ ω ∂P, ∀ e, (∀ r, plainBeads γ r = For.exterior γ e (one (h ω, c ω)) → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      ∀ v, diskSet γ A a4 ((forestOf γ (h ω, c ω) e).disk v) ∨ (forestOf γ (h ω, c ω) e).disk v = default := by
    refine ae_all_iff.2 fun e => ?_
    refine HasLawOn.ae (side_law hγ H e) (p := fun q => (∀ r, plainBeads γ r = q.1 → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      ∀ v, diskSet γ A a4 (q.2.disk v) ∨ q.2.disk v = default) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (wedge_ae hγ a1 a4 b1), Measure.quasiMeasurePreserving_snd.ae (forest_ae hγ e a1 a4 a5 b2)]
      with q hq1 hq2
    exact ⟨hq1, hq2⟩
  have hD : ∀ g, diskSet γ A a4 (RDisk.mk γ g) ↔ g ∈ A := fun g => Iff.rfl
  filter_upwards [h1, ext_list hγ H, MoT.S33J1.chord_match hγ H] with ω k1 k2 k3 e U b hb
  suffices bubbleField γ (h ω) b ∈ A from (a2 _ this).nice hγ'
  obtain ⟨⟨d, hd⟩, hd'⟩ := k2 e
  obtain ⟨j1, j2, j3⟩ := k3 e
  have M := j3 d hd
  by_cases hop : b.op = ⊥
  · obtain ⟨v, hv, hc⟩ := (M.all U b hb).1 hop
    obtain ⟨U₀, b₀, hb₀, -, hc₀, hmk, hp⟩ := M.circle v hv
    obtain rfl := j2 U U₀ b b₀ hb hb₀ (hc.trans hc₀.symm)
    have e1 := (j1 U b b₀ hb hb₀).1
    have e2 := (j1 U b b₀ hb hb₀).2.1
    rcases (k1 e).2 v with h2 | h2
    · rw [← hmk, ← e1] at h2; exact (hD _).1 h2
    · rw [← hmk, mk_default hγ'.1] at h2
      obtain ⟨c', hc'⟩ := h2
      have h3 : perim γ (bubbleField γ (h ω) b₀) = 0 := by
        unfold perim; rw [← hc', rootLen_const hγ'.1]; simp
      have h4 : 0 < Lev.jump (forestOf γ (h ω, c ω) e).path v := hv
      rw [← hp] at h4
      exact absurd h3 h4.ne'
  · obtain ⟨i, hi, hc⟩ := (M.all U b hb).2 hop
    obtain ⟨U₀, b₀, hb₀, -, hc₀, hmk, -⟩ := M.bead i hi
    obtain rfl := j2 U U₀ b b₀ hb hb₀ (hc.trans hc₀.symm)
    have e1 := (j1 U b b₀ hb hb₀).1
    have h2 := (k1 e).1 d.out (hd' d hd) i hi
    rw [← hD, ← hmk, ← e1] at h2
    exact (hD _).1 h2

end MoT.S34J1
