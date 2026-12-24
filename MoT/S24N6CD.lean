import MoT.S24N6CC

/-!
# 24.N6b1, part D: the value of the tag data is Borel
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24

section Val

variable (γ : ℝ) (n : ℕ)

attribute [local irreducible] quant part entry tot beg bankLen lab

theorem meas_r : Measurable fun x : (Lst × ℝ≥0) × ℝ => x.1.1 := measurable_fst.fst
theorem meas_s : Measurable fun x : (Lst × ℝ≥0) × ℝ => (x.1.2 : ℝ) := measurable_fst.snd.coe_nnreal_real
theorem meas_l : Measurable fun x : (Lst × ℝ≥0) × ℝ => lab x.1.1 n := (measurable_lab n).comp meas_r
theorem meas_e : Measurable fun x : (Lst × ℝ≥0) × ℝ => entry x.1.1 n := (measurable_entry n).comp meas_r
theorem meas_f : Measurable fun x : (Lst × ℝ≥0) × ℝ => (entry x.1.1 n).1 := measurable_fst.comp (meas_e n)

theorem meas_y : Measurable fun x : (Lst × ℝ≥0) × ℝ => x.2 * (tot γ .right x.1.1 x.1.2).toReal - (beg γ x.1.1 n).toReal := by
  have hb : Measurable fun x : (Lst × ℝ≥0) × ℝ => (beg γ x.1.1 n).toReal := ((measurable_beg γ n).comp meas_r).ennreal_toReal
  exact (measurable_snd.mul (measurable_Y γ .right)).sub hb

theorem meas_q : Measurable fun x : (Lst × ℝ≥0) × ℝ =>
    quant (bankLen γ (entry x.1.1 n).1 .right) (x.2 * (tot γ .right x.1.1 x.1.2).toReal - (beg γ x.1.1 n).toReal) := by
  have h := (meas_f n).prodMk (meas_y γ n)
  exact Measurable.comp (g := fun q : HField × ℝ => quant (bankLen γ q.1 .right) q.2) (measurable_quant γ) h

theorem meas_pre : Measurable fun x : (Lst × ℝ≥0) × ℝ => part x.1.1 0 (lab x.1.1 n) := by
  have h : Measurable fun x : (Lst × ℝ≥0) × ℝ => (x.1.1, (0 : ℝ), lab x.1.1 n) := meas_r.prodMk (measurable_const.prodMk (meas_l n))
  exact measurable_part.comp h

theorem meas_post : Measurable fun x : (Lst × ℝ≥0) × ℝ => part x.1.1 (lab x.1.1 n) x.1.2 := by
  have h : Measurable fun x : (Lst × ℝ≥0) × ℝ => (x.1.1, lab x.1.1 n, (x.1.2 : ℝ)) := meas_r.prodMk ((meas_l n).prodMk meas_s)
  exact measurable_part.comp h

theorem measurable_val : Measurable (val γ n) := by
  unfold val
  exact ((meas_e n).prodMk (meas_q γ n)).prodMk ((meas_pre n).prodMk (meas_post n))

end Val

end MoT.S24N6C
