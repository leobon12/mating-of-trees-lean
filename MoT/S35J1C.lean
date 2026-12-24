import MoT.S35J1A
import MoT.S35J1B

/-!
# 35.J1, part C: one side of the code is a Borel function of the lists

* `codeMap`: path and list of one side of the code, as a Borel function of the list of the chord and the lower forest;
* `measurable_shift`: the shift of a code is Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J1

open MoT.Sk35

variable {γ : ℝ}

/-- Path and list of one side of the code, from the list of the chord and path and list of the lower forest. -/
def codeMap (γ : ℝ) (q : Measure (ℝ≥0 × ℝ × For.RDisk γ) × (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × For.RDisk γ)) :
    (ℝ → ℝ) × Measure (ℝ × ℝ × For.RDisk γ) :=
  (fun t => if 0 ≤ t then Sk33.downPath γ q.1 t.toNNReal else seqLeft q.2.1 (-t).toNNReal, joinList q.1 q.2.2)

theorem measurable_codeMap (γ : ℝ) : Measurable (codeMap γ) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) ?_
  · by_cases ht : 0 ≤ t
    · simp only [ht, ite_true]
      exact (measurable_pi_apply _).comp ((measurable_downPath γ).comp measurable_fst)
    · simp only [ht, ite_false]
      exact (measurable_seqLeft _).comp (measurable_fst.comp measurable_snd)
  · unfold joinList
    have h1 : Measurable fun q : Measure (ℝ≥0 × ℝ × For.RDisk γ) × (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × For.RDisk γ) =>
        q.1.map fun q : ℝ≥0 × ℝ × For.RDisk γ => ((q.1 : ℝ), q.2) := (Measure.measurable_map _ meas_up).comp measurable_fst
    have h2 : Measurable fun q : Measure (ℝ≥0 × ℝ × For.RDisk γ) × (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × For.RDisk γ) =>
        q.2.2.map fun q : ℝ≥0 × ℝ × For.RDisk γ => (-(q.1 : ℝ), q.2) :=
      (Measure.measurable_map _ meas_down).comp (measurable_snd.comp measurable_snd)
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.add_apply]
    exact (Measure.measurable_coe hA |>.comp h1).add (Measure.measurable_coe hA |>.comp h2)

/-- On one sample the code is read by `codeMap`. -/
theorem codeMap_eq {x : HField × Curve} {e : Side} {F : For.Forest γ e.opp} (hF : IsCadlag F.path) (hY : IsCadlag (Zip.netPath γ x e))
    (h : Zip.netPath γ x e 0 = F.path 0)
    (hl : Zip.cutList γ x e = Lev.markMeasure {u | Lev.jump (Zip.netPath γ x e) u < 0}
      fun u => (-Lev.jump (Zip.netPath γ x e) u, Zip.markAt γ x e u)) :
    codeMap γ (Zip.cutList γ x e, F.path, Sk33.encList F) = ((Zip.sideCode γ x e F).path, (Zip.sideCode γ x e F).list) := by
  refine Prod.ext (funext fun t => ?_) ?_
  · show _ = twoPath (Zip.netPath γ x e) F.path t
    by_cases ht : 0 ≤ t
    · rw [two_nonneg _ _ ht]; exact ite_eq_left ht
    · rw [two_neg _ _ (not_le.1 ht)]
      exact (ite_eq_right ht).trans (seqLeft_eq hF (Real.toNNReal_pos.2 (by linarith [not_le.1 ht])))
  · show joinList _ _ = _
    rw [sideCode_list, sideCode_path, sideCode_mark, fallList_two hY hF h]
    congr 1

/-! ## The shift is Borel on codes -/

theorem measurable_shift (u : ℝ) : Measurable (Zip.SideCode.shift (γ := γ) u) := by
  refine measurable_comap_iff.2 ?_
  have hc : Measurable fun s : Zip.SideCode γ => (s.path, s.list) := comap_measurable _
  have hp : Measurable fun s : Zip.SideCode γ => s.path := measurable_fst.comp hc
  have hl : Measurable fun s : Zip.SideCode γ => s.list := measurable_snd.comp hc
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => ((measurable_pi_apply _).comp hp).sub ((measurable_pi_apply _).comp hp)) ?_
  have h2 : (fun s : Zip.SideCode γ => (s.shift u).list) = fun s => (s.list).map fun q => (q.1 - u, q.2) :=
    funext fun s => fallList_shift s.path s.mark u
  show Measurable fun s : Zip.SideCode γ => (s.shift u).list
  rw [h2]
  exact (Measure.measurable_map _ ((measurable_fst.sub_const u).prodMk measurable_snd)).comp hl

end MoT.S35J1
