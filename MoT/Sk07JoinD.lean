import MoT.Sk07Join
import MoT.S07I

/-!
# The join of Section 7, last step: the numbered statement 7.2
-/

set_option autoImplicit false

namespace MoT.Sk07

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **Lemma 7.2**, exactly as in `Anc_7_2.lean`. -/
theorem anc_7_2 : ∀ {γ w : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hw : 0 < w) {Ω : Type} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {a : Ω → IGBlueprint.PlaneRay} {h : Ω → IGBlueprint.PlaneField} (E : MoT.Anc7.InwardPair γ w P a h) (t : ℝ),
    Anc6.FreeGiven ((MoT.Anc7.drivenBy t).comap a) P IGBlueprint.dWin S03F1.kerD
      (fun ω => Anc6.Frame.disk.mean γ (w + 2) (MoT.Anc7.rayTip (a ω) t) (MoT.Anc7.rayForce (a ω) t))
      (fun ω => MoT.Anc7.fieldInDisk γ (a ω) (h ω) t) := by
  intro γ w hγ hw Ω _ P a h E t
  exact n7_9 hγ.1 hw E t (S07I.tendsto_mean_var hγ.1 hw t)

end MoT.Sk07
