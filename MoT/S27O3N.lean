import IGBlueprint.Lib.N79_1Dkr28
import MoT.S27O3K
import MoT.S27O3M
import MoT.S29N1L
import MoT.ForTest

/-!
# 27.O3, part N: the surface part of 27.5
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27O3

open MoT.Lev MoT.For MoT.S27F6

variable {γ : ℝ}

theorem dense_of {s : Side} {F : Forest γ s} (h : F.Good) (t : ℝ≥0) : t ∈ closure (jumps F.path) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨u, hu, hu'⟩ := exists_Ico_subset_of_mem_nhds hU ⟨t + 1, lt_add_one t⟩
  obtain ⟨v, hv, h1, h2⟩ := S29N1.exists_jump h.2 hu
  exact ⟨v, hu' ⟨h1, h2⟩, hv⟩

theorem measurable_lineSurf (s : Side) : Measurable (lineSurf : Forest γ s → FSurf γ) :=
  FSurf.measurable_mk.comp (measurable_const.prodMk (measurable_only s))

open scoped Real in
/-- **Lemma 27.5, surface part** (27.O3): the type of `For.lemma27_5`. -/
theorem lemma27_5 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    AEMeasurable lineSurf (forestLaw γ .right) ∧
      HasLawOn (forestLaw γ .left) lineSurf ((forestLaw γ .right).map lineSurf) := by
  intro γ hγ
  have hs : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have ho : StandardBorelSpace (Option (ℝ × ℝ × HField)) := IGBlueprint.Lib.N79_1Std.option_standard
  have hR : StandardBorelSpace RawForest := inferInstanceAs (StandardBorelSpace (ℕ → Option (ℝ × ℝ × HField)))
  refine ⟨(measurable_lineSurf _).aemeasurable, (measurable_lineSurf _).aemeasurable, ?_⟩
  obtain ⟨K, hK, D, -, hD, hdisk⟩ := MoT.S27FO.l1_hasMarks hγ
  have hp := index_range hγ
  have hX := (MoT.S27FO.l1_path hγ).2
  have hB := smp_ae hp hX hD
  have hT : ∀ s : Side, AEMeasurable (toForest γ s) (rawForest γ) := fun s => MoT.Pf.S27_L1.aemeasurable_toForest hγ
  let Gd (s : Side) (r : RawForest) : Prop := Reg (toForest γ s r) ∧ (toForest γ s r).Good ∧ Bands (rawPath (4 / γ ^ 2) r) ∧
    ∀ v ∈ jumps (rawPath (4 / γ ^ 2) r), (toForest γ s r).disk v = RDisk.mk γ (D v r)
  have hG : ∀ s, ∀ᵐ r ∂rawForest γ, Gd s r := fun s => by
    filter_upwards [ae_of_ae_map (hT s) (ae_reg (s := s) hγ), ae_of_ae_map (hT s) (ae_good (s := s) hγ), hB, hdisk] with r a b c d
    exact ⟨a, b, c.2, fun v hv => d v hv s⟩
  have key := law_of_code (stable0 hp hX hD).symm (S := fun r => lineSurf (toForest γ .left r)) (T := fun r => lineSurf (toForest γ .right r))
    ((measurable_lineSurf _).comp_aemeasurable (hT _)) ((measurable_lineSurf _).comp_aemeasurable (hT _)) (hG .left) (hG .right)
    fun r r' ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ he =>
      (twin_of (d := fun v => D v r) (d' := fun v => D v r') a1 b1 a3 b3 a4 b4 he).same a1 b1 (dense_of a2) (dense_of b2)
  rw [forestLaw, forestLaw, AEMeasurable.map_map_of_aemeasurable (measurable_lineSurf _).aemeasurable (hT _),
    AEMeasurable.map_map_of_aemeasurable (measurable_lineSurf _).aemeasurable (hT _)]
  exact key.map_eq

end MoT.S27O3
