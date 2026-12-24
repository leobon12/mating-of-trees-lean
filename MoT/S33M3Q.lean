import MoT.S33M3M
import MoT.S33M2S
import MoT.S32L6CG
import MoT.LevTests
import MoT.Pf.S27_F3g
import MoT.S33M2L

/-!
# 33.M3, part Q: the increments after the passage of `x` are again the stable process
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev

theorem shift_stable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p x : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (_hx : 0 ≤ x) :
    IsPosStable p 1 (fun u ω => sh (path X ω) (lineTime (path X ω) x) u) P := by
  obtain ⟨Y, hYm, hXY⟩ := Pf.S27_F1.exists_modification hX.meas hX.cadlag
  have hY : IsPosStable p 1 Y P := S32L6C.posStable_congr hX (hXY.mono fun ω h t => congrFun h t)
  have h𝓕 := isIncrFilt_augFilt hYm (S32L6C.indep_past hYm hY.zero hY.indep)
  obtain ⟨-, τ, hτ, he⟩ := MoT.Pf.S27_F3.f3_passage_stopping hp hY h𝓕 (fun _ => 0) (isStoppingTime_const _ _) (fun _ => -x) measurable_const
  have H := (MoT.Pf.S27_F3.f3_strong_markov_path hp hY h𝓕 τ hτ).1
  have hs : IsPosStable p 1 (fun u ω => Y (τ ω + u) ω - Y (τ ω) ω) P := by
    refine S33M2.posStable_of_law hY H (fun t => (measurable_pi_apply t).comp_aemeasurable H.aemeasurable_fst) ?_
    filter_upwards [hY.cadlag] with ω h
    have h1 := S33M2.aft_cadlag h (τ ω)
    rwa [show S33M2.aft (path Y ω) (τ ω) = path (fun u ω => Y (τ ω + u) ω - Y (τ ω) ω) ω from funext fun u => S33M2.aft_eq h _ u] at h1
  refine S32L6C.posStable_congr hs ?_
  filter_upwards [hXY, he] with ω h1 h2 t
  have h3 : τ ω = lineTime (path X ω) x := by
    rw [h2, h1]
    show sInf _ = sInf _
    congr 1
    ext t
    exact ⟨fun h => h.2, fun h => ⟨zero_le, h⟩⟩
  rw [sh, ← h3, h1]
  rfl

end MoT.S33M3
