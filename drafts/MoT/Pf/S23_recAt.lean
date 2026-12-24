/- The records with relative labels are Borel functions of the curve and of the start together. -/
import MoT.Sec23RecAt
import MoT.Pf.S23_T1

set_option autoImplicit false

open MeasureTheory MoT.Sec23

namespace MoT.Pf.S23_recAt

/-- The record with relative labels is a Borel function of the curve and the start. -/
theorem measurable_recAt {Ω : Type*} [MeasurableSpace Ω] (d : ℝ) (η : Ω → ℝ → ℂ)
    (hm : ∀ t, Measurable fun ω => η ω t) (hc : ∀ ω, Continuous (η ω)) :
    Measurable fun p : Ω × ℝ => recAt p.2 d (η p.1) := by
  simp only [recAt_eq_intervalRec_shift]
  refine MoT.Pf.S23_T1.t23_1_rec (Ω := Ω × ℝ) (fun r : ℚ => (r : ℝ)) 0 d
    (fun p u => η p.1 (p.2 + u)) (fun u => ?_)
    fun p => (hc p.1).comp (continuous_const.add continuous_id)
  have h : Measurable (Function.uncurry fun (s : ℝ) (ω : Ω) => η ω s) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (s : ℝ) (ω : Ω) => η ω s) hc hm
  exact h.comp ((measurable_snd.add_const u).prodMk measurable_fst)

/-- The increments after the start are a Borel function of the pair and the start. -/
theorem measurable_incrAt (d : ℝ) : Measurable fun p : C(ℝ, ℝ × ℝ) × ℝ => incrAt p.2 d p.1 := by
  have h : Continuous fun p : C(ℝ, ℝ × ℝ) × ℝ => incrAt p.2 d p.1 := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : (C(ℝ, ℝ × ℝ) × ℝ) × ℝ => incrAt q.1.2 d q.1.1 q.2
    simp only [incrAt_apply]
    fun_prop
  exact h.measurable

end MoT.Pf.S23_recAt
