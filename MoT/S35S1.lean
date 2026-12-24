import MoT.S35S1F
import MoT.S35S1G
import MoT.S35S1H

/-!
# 35.S1: the two-sided marked process, its stationarity and its independence

Text `49-slide.tex` 19-30, 276-290. The, word for word.

**The proof** is shorter than the reversal of the plan. The marked jumps of one side are a Poisson process with intensity
`dt ⊗ c_p z^{-1-p} dz ⊗ K_z` (27.F1(a), here for any space of marks: `marked_poisson`). The two lists together are therefore Poisson on
`ℝ × ℝ × 𝓓` (`poisson_both`), with an intensity which is invariant under translation of the time, and the path is one measurable function of
the list (`recover'`, from 27.F1(b)). So clause 3 is the uniqueness of the law of a Poisson process, and clause 4 is the independence of its
restrictions to disjoint sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S1

open MoT.Sk35

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **35.S1.** Let `-Y` and `X^-` be the stable process, with marks which are independent given the process, of the laws `K_l`; let the two marked
processes be independent, and `S_t = Y_t` for `t ≥ 0`, `S_t = X^-_{(-t)-}` for `t < 0`, with all marks. Then
1. `S` is right continuous with left limits, zero at zero, with stationary independent increments on `ℝ`;
2. at a fixed time there is no jump;
3. for each fixed `u ∈ ℝ` the process `S_{u+·} - S_u` with the translated marked jumps has the law of `S` with its marked jumps;
4. what comes after `u` and what comes before are independent, marks included. -/
theorem n35_S1 {𝓓 : Type} [MeasurableSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {p : ℝ} (hp : 1 < p ∧ p < 2) [IsProbabilityMeasure P]
    {Y Xm : ℝ≥0 → Ω → ℝ} (hY : Lev.IsPosStable p 1 (fun t ω => -Y t ω) P) (hX : Lev.IsPosStable p 1 Xm P) (D Dm : ℝ≥0 → Ω → 𝓓)
    (hD : Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path Y) MeasurableSpace.pi) (fun ω => {t | Lev.jump (Lev.path Y ω) t < 0}) D
      (fun t ω => K (-Lev.jump (Lev.path Y ω) t)))
    (hDm : Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path Xm) MeasurableSpace.pi) (fun ω => Lev.jumps (Lev.path Xm ω)) Dm
      (fun t ω => K (Lev.jump (Lev.path Xm ω) t)))
    (hDmeas : AEMeasurable (fun ω => Lev.markMeasure {t | Lev.jump (Lev.path Y ω) t < 0}
      fun t => (-Lev.jump (Lev.path Y ω) t, D t ω)) P)
    (hDmmeas : AEMeasurable (fun ω => Lev.markMeasure (Lev.jumps (Lev.path Xm ω)) fun t => (Lev.jump (Lev.path Xm ω) t, Dm t ω)) P)
    (hind : IndepFun
      (fun ω => (Lev.path Y ω, Lev.markMeasure {t | Lev.jump (Lev.path Y ω) t < 0} fun t => (-Lev.jump (Lev.path Y ω) t, D t ω)))
      (fun ω => (Lev.path Xm ω, Lev.markMeasure (Lev.jumps (Lev.path Xm ω)) fun t => (Lev.jump (Lev.path Xm ω) t, Dm t ω))) P) :
    let S := fun ω => twoPath (Lev.path Y ω) (Lev.path Xm ω)
    let M := fun ω => twoMark (Lev.path D ω) (Lev.path Dm ω)
    Lev.IsLevy (fun (t : ℝ) ω => S ω t) P ∧ (∀ t : ℝ, ∀ᵐ ω ∂P, Lev.jump (S ω) t = 0) ∧
    (∀ u : ℝ, IdentDistrib (fun ω => shifted u (S ω) (M ω)) (fun ω => (S ω, fallList (S ω) (M ω))) P P) ∧
    ∀ u : ℝ, IndepFun
      (fun ω => ((fun t : ℝ≥0 => S ω (u + t) - S ω u), (fallList (S ω) (M ω)).restrict {q | u < q.1}))
      (fun ω => ((fun t : ℝ≥0 => S ω (u - t) - S ω u), (fallList (S ω) (M ω)).restrict {q | q.1 ≤ u})) P := by
  intro S M
  have hS : TwoStable p S P := twoStable_twoPath hp hY hX (hind.comp measurable_fst measurable_fst)
  have h1 := marked_poisson_down hp hY hD hDmeas
  have h2 := marked_poisson hp hX hDm hDmmeas
  have h3 := poisson_both h1 h2 hDmeas hDmmeas (hind.comp measurable_snd measurable_snd)
  have he : (fun ω => (Lev.markMeasure {t | Lev.jump (Lev.path Y ω) t < 0} fun t => (-Lev.jump (Lev.path Y ω) t, D t ω)).map ip
      + (Lev.markMeasure (Lev.jumps (Lev.path Xm ω)) fun t => (Lev.jump (Lev.path Xm ω) t, Dm t ω)).map im)
      =ᵐ[P] fun ω => fallList (S ω) (M ω) := by
    filter_upwards [hY.cadlag, hX.cadlag, hY.zero, hX.zero] with ω c1 c2 z1 z2
    exact (fallList_twoPath (cadlag_of_neg c1) c2 ((neg_eq_zero.1 z1).trans z2.symm) (Lev.path D ω) (Lev.path Dm ω)).symm
  have hm := ((Measure.measurable_map _ measurable_ip).comp_aemeasurable hDmeas).add
    ((Measure.measurable_map _ measurable_im).comp_aemeasurable hDmmeas)
  have hN := MoT.POIA.of_identDistrib h3 (IdentDistrib.of_ae_eq hm he)
  have hNm : AEMeasurable (fun ω => fallList (S ω) (M ω)) P := hm.congr he
  exact ⟨hS.levy, hS.nojump, identDistrib_shifted hp hS map_tr hN hNm, indep_after_before hp hS map_tr hN hNm⟩

end MoT.S35S1
