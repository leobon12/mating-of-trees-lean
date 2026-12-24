import MoT.S33P3BN
import MoT.S33P3BP

/-!
# 33.P3b: the law of the list of one side

Text `47-orient.tex`, 243 to 297.

*Proof.* Put on each bead of the exterior the segment of the forest over its glued interval, read backwards. Given the exterior the segments are independent
(27.F3) and each has the law of a forward segment of `[0,a]` (33.M3); with 33.P2 the list by disconnection is a Borel function `vals` of the points
(label, perimeter, disk, segment) (parts H to L). By 33.P1 these points form a Poisson process with the intensity `Psi` (parts K, N). The excursions of `Y = -X`
above its infimum, read backwards, are a Poisson process with the same intensity (32.L6a, parts E and M), and `vals` of it is the list by first encounter
(32.L6b, parts O and P). A Poisson process is determined in law by its intensity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip MoT.Sk33 MoT.S33P1 MoT.Anc For

variable {γ : ℝ}

/-- **33.P3b.** The list by disconnection of one side has the law of the list by first encounter of a forest. -/
theorem side_law : ∀ {γ : ℝ} (hγ : Range γ) (e : Side),
    IdentDistrib (fun q : RawChain HField × For.Forest γ e => sideList γ e q.1 q.2) (fun F : For.Forest γ e => encList F)
      ((rawWedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ e)) (For.forestLaw γ e) := by
  intro γ hγ e
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hγ' := range_mem hγ
  obtain ⟨K, hK, D, H1, H2, H3⟩ := MoT.S27FO.l1_hasMarks hγ
  have H : Forest27 γ K D := ⟨H1, H2, H3⟩
  obtain ⟨Z, hZ, hZ'⟩ := exists_seg (index_range hγ) (MoT.S27FO.l1_path hγ).2 (MoT.S27FO.l1_path hγ).1 K H.marks (RDisk.measurable_mk γ)
  obtain ⟨κ, hκ, hint⟩ := chain_val hγ e H hZ
  obtain ⟨hm, hev⟩ := side_event hγ e H hκ hZ fun a ha => (hZ' a ha).mono fun _ h => h.1
  obtain ⟨N, M, hM, hN, hNm, hMi, hNe⟩ := enc_side hγ e H hZ'
  have hσ : SigmaFinite (diskField γ 2) := SRO3.sigmaFinite_beadMeasure hγ' (drift_pos hγ')
  have hthin : thinRaw γ (γ ^ 2 - 2) = poissonSeq (beads γ) := by rw [thinRaw_eq_disk, show γ ^ 2 - (γ ^ 2 - 2) = 2 by ring]
  -- the points of the exterior
  have hC := POIA.isPoisson_map (isPoisson_chain (Q := rawForest γ) (beads γ) (measurable_segZ (γ := γ) (e := e) hZ)) (measurable_toP γ κ)
  have hMM : (beads γ ⊗ₘ segK (rawForest γ) (measurable_segZ (γ := γ) (e := e) hZ)).map (toP γ κ) = M := by
    refine Measure.ext fun A hA => ?_
    have hA' : Measurable (A.indicator (1 : Pnt (RDisk γ) → ℝ≥0∞)) := measurable_one.indicator hA
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA, hint _ hA', hMi _ hA']
  rw [hMM] at hC
  have hCm := (Measure.measurable_map _ (measurable_toP γ κ)).comp (measurable_chainM (measurable_segZ (γ := γ) (e := e) hZ))
  have hid := (POIA.identDistrib hC hN hCm.aemeasurable hNm).comp measurable_vals
  have hE := aemeasurable_enc hγ e
  refine ⟨hm, hE, Measure.ext fun B hB => ?_⟩
  obtain ⟨B', hB', hBB⟩ := event_vals hB
  rw [Measure.map_apply_of_aemeasurable hm hB, Measure.map_apply_of_aemeasurable hE hB]
  have hf := MoT.Pf.S27_L1.aemeasurable_toForest (s := e) hγ
  have e1 : forestLaw γ e {F | encList F ∈ B} = rawForest γ {r | encList (toForest γ e r) ∈ B} := by
    rw [forestLaw]
    refine Measure.map_apply₀ hf ?_
    exact (show AEMeasurable (fun F : Forest γ e => encList F) ((rawForest γ).map (toForest γ e)) from hE).nullMeasurableSet_preimage hB
  refine (hev B B' hB hB' hBB).trans (Eq.trans ?_ e1.symm)
  rw [hthin]
  refine (hid.measure_mem_eq hB').trans (measure_congr ?_)
  filter_upwards [hNe] with r h
  refine propext ((Iff.of_eq (congrArg (· ∈ B') h)).trans (hBB _).symm)

end MoT.S33P3B
