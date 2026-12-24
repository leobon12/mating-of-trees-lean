import MoT.Anc_7_1
import MoT.Anc_8_2
import MoT.SrfGroup
import IGBlueprint.Lib.PlaneFieldChart
import QuantumZipper.Proofs.Thm12.CharFun

/-!
# Tests of the anchors 7.1 and 8.2 (all proved)

* `pinIn` does what it says: in the chart `f` the average against `ρ` is zero;
* 7.1 at `σ = T`: the reverse map is the identity and the conclusion is the hypothesis.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc8

theorem chg_shift {γ : ℝ} {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) (c : ℝ) :
    chg γ V f (shift h c) = shift (chg γ V f h) c := by
  have := Lib.PlaneTurn.pullAdd_shift hf.diff hf.inj hf.maps
    (g := corr γ f) (g' := corr γ f) (hf.corr_cont γ) c 0 (fun z _ => by simp) h
  simpa [chg] using this

/-- After pinning, the field in the chart `f` has average zero against `ρ`. -/
theorem pinIn_spec {γ : ℝ} {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (ρ : Test V)
    (hρ : ∫ z, ρ z = 1) (h : Fld U) : chg γ V f (pinIn γ f ρ h) ρ = 0 := by
  unfold pinIn
  rw [chg_shift hf, Lib.N25_2Pin.shift_apply]
  have : IGBlueprint.mass ρ = 1 := hρ
  rw [this]; ring

/-- The pinned field does not depend on the constant of the field. -/
theorem pinIn_shift {γ : ℝ} {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (ρ : Test V)
    (hρ : ∫ z, ρ z = 1) (h : Fld U) (c : ℝ) : pinIn γ f ρ (shift h c) = pinIn γ f ρ h := by
  unfold pinIn
  have hm : IGBlueprint.mass ρ = 1 := hρ
  refine Lib.N25_2Pin.fld_ext fun φ => ?_
  rw [chg_shift hf]
  simp only [Lib.N25_2Pin.shift_apply, hm]
  ring

end MoT.Anc8

namespace MoT.Anc7

theorem FRev_self {U : ℝ → ℝ} (hU : Continuous U) (s : ℝ) {z : ℂ} (hz : z ∈ points hWin) :
    S07A.FRev U s s z = z := by
  unfold S07A.FRev
  rw [sub_self]
  exact QuantumZipper.CharFun.revMap_zero_eq (by fun_prop) (by simp) hz

/-- At `σ = T` nothing happens to the field. -/
theorem chg_FRev_self {γ : ℝ} {U : ℝ → ℝ} (hU : Continuous U) (s : ℝ) (K : HField) :
    chg γ hWin (S07A.FRev U s s) K = K := by
  have h : EqOn (S07A.FRev U s s) id (points hWin) := fun z hz => FRev_self hU s hz
  rw [← chg_id γ K]
  conv_rhs => rw [← chg_id γ K]
  unfold chg
  refine Lib.N21_2Fin.pullAdd_congr_window _ h fun z hz => ?_
  simp only [corr, h.deriv hWin.isOpen hz]

end MoT.Anc7
