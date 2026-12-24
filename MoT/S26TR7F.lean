import IGBlueprint.Lib.N11_4SriLan
import IGBlueprint.Lib.N72_7FinAcs
import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import MoT.S08KB
import MoT.S26BA

/-!
# 26.Tr7, part F: the field of the disk of a gap is a Borel function of its area

`Rcv Rec`: in its median chart the field is given back by `Rec` from its area. By 24.N11 (`field_of_area`) this is an event of full measure for all local free
fields, so it holds in the charts of all gaps (`charts_in`). The field of the timed disk is the field in the median chart. Result: `exists_rec`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR7

open MoT.Lev IGBlueprint.Lib
open MoT.Pf.S24_N10 (chart medIm medRe IsHalfArea IsBalanced)

variable {γ : ℝ} {h : PlaneField} {η : Contour} {ψ : SphereMap} {κ : ℝ → Sph}

/-- The scale of the median chart, positive for every measure. -/
def scl (m : Measure ℂ) : ℝ := Real.exp (Real.log (medIm m))

theorem scl_pos (m : Measure ℂ) : 0 < scl m := Real.exp_pos _

/-- The field in its median chart. -/
def cen (γ : ℝ) (k : HField) : HField := chg γ hWin (chart (scl (qArea γ k)) (medRe (qArea γ k))) k

theorem measurable_cen (γ : ℝ) : Measurable (cen γ) := by
  obtain ⟨h1, h2⟩ := Pf.S24_N10.measurable_chart
  have hQ := S08K.area_meas γ hWin
  have h3 := S05M6.measurable_chg_family γ (U := hWin) (V := hWin) (F := fun p : ℝ × ℝ => chart (Real.exp p.1) p.2)
    (fun p => S26B.conf_chart p.2 (Real.exp_pos _)) fun z _ => by unfold chart; fun_prop
  have h4 : Measurable fun k : HField => (Real.log (medIm (qArea γ k)), medRe (qArea γ k)) :=
    (Real.measurable_log.comp (h2.comp hQ)).prodMk (h1.comp hQ)
  have h5 : Measurable fun k : HField => (k, (Real.log (medIm (qArea γ k)), medRe (qArea γ k))) := measurable_id.prodMk h4
  have h6 := h3.comp h5
  have e : cen γ = (fun q : HField × (ℝ × ℝ) => chg γ hWin (chart (Real.exp q.2.1) q.2.2) q.1) ∘
      fun k : HField => (k, (Real.log (medIm (qArea γ k)), medRe (qArea γ k))) := by
    funext k; simp only [cen, scl, Function.comp_apply]
  rw [e]; exact h6

/-- In the median chart `Rec` gives back the field from its area. -/
def Rcv (γ : ℝ) (Rec : Measure ℂ → HField) : Set HField := {k | Rec (qArea γ (cen γ k)) = cen γ k}

end MoT.S26TR7
