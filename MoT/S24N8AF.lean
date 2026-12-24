import MoT.S24N8AE
import MoT.S24N8AD

/-!
# 24.N8, part F: the right side for different `v`

`right_eq`: the right side of 24.N8, without its factor, is `e^{b(a-b)v}` times a quantity which does not depend on `v`: seen from `e^v` the
insertion turns the slope `a` into `a - b` up to `b v - b|·|`, and for the slope `a - b` the lifted law is invariant under shifts (part D).
So neither "almost every `v`" nor continuity in `v` is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24N8A

open MoT.Anc MoT.S04B2 MoT.Pf.S24_N7 MoT.Sec24N8

variable {γ : ℝ}

/-- The path plus `b v - b|·|`. -/
def tw (b v : ℝ) (X : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun x => X x + (b * v - b * |x|), by fun_prop⟩

theorem measurable_tw (b v : ℝ) : Measurable (tw b v) :=
  ContinuousMap.measurable_iff_eval.2 fun x => (continuous_eval_const x).measurable.add_const _

/-- The path on the line from the sample. -/
def ln (b : TwoSided) : C(ℝ, ℝ) := gc (prj b)

theorem mp_ln : MeasurePreserving ln twoSided muW := ⟨meas_gc.comp mp_prj.measurable, muW_eq.symm⟩

theorem ae_ln : ∀ᵐ b ∂twoSided, ∀ x, twoBM 2 b x = √2 * ln b x := by
  filter_upwards [mp_prj.quasiMeasurePreserving.ae W2_eq] with b hb x
  unfold ln
  rw [gc_apply hb]; rfl

/-- The field `h_v`, with the path on the line. -/
theorem rooted_ln (γ a v u : ℝ) {p : TwoSided × HField} (h : ∀ x, twoBM 2 p.1 x = √2 * ln p.1 x) :
    rooted γ a v u p = fl γ (chi (tri a) (u, ln p.1), p.2) + regular hWin (insert γ v) := by
  unfold rooted fl
  congr 2
  funext x
  show twoBM 2 p.1 x - a * |x| + u = u + √2 * ln p.1 x + -(a * |x|)
  rw [h x]; ring

/-- `h_v` seen from `e^v`: the insertion at `1`, and the slope `a - b` up to `b v - b|·|`. -/
theorem seen_rooted (γ a v u : ℝ) (w : C(ℝ, ℝ)) (Y : HField) :
    seen γ (Real.exp v) (fl γ (chi (tri a) (u, w), Y) + regular hWin (insert γ v)) =
      fl γ (tw (γ / 2) v (shiftC v (chi (tri (a - γ / 2)) (u, w))), lat v Y) + regular hWin (insert γ 0) := by
  have c1 := cont_rad γ (chi (tri a) (u, w))
  have c2 := cont_rad γ (tw (γ / 2) v (shiftC v (chi (tri (a - γ / 2)) (u, w))))
  have e : fl γ (chi (tri a) (u, w), Y) + regular hWin (insert γ v) = Y + regular hWin _ :=
    (add_assoc _ _ _).trans (congrArg (Y + ·) (S03S2.reg_add (S03S2.loc_cont c1) (S03S2.loc_cont (cont_insert γ v))).symm)
  have e' : fl γ (tw (γ / 2) v (shiftC v (chi (tri (a - γ / 2)) (u, w))), lat v Y) + regular hWin (insert γ 0) = lat v Y + regular hWin _ :=
    (add_assoc _ _ _).trans (congrArg (lat v Y + ·) (S03S2.reg_add (S03S2.loc_cont c2) (S03S2.loc_cont (cont_insert γ 0))).symm)
  have c3 : ContinuousOn (fun z : ℂ => chi (tri a) (u, w) (Real.log ‖z‖) - Q γ * Real.log ‖z‖ + insert γ v z) (points hWin) :=
    c1.add (cont_insert γ v)
  rw [e, e', seen_add γ v Y c3]
  congr 1
  refine S03S2.reg_congr fun z hz => ?_
  rw [insert_dil γ v hz, log_dil v hz]
  show Q γ * v + (u + √2 * w (Real.log ‖z‖ + v) + -(a * |Real.log ‖z‖ + v|) - Q γ * (Real.log ‖z‖ + v) + _) =
    u + √2 * w (Real.log ‖z‖ + v) + -((a - γ / 2) * |Real.log ‖z‖ + v|) + (γ / 2 * v - γ / 2 * |Real.log ‖z‖|) - Q γ * Real.log ‖z‖ + _
  ring

/-- The right side of 24.N8 without its factor. -/
def right (γ a v : ℝ) (F : HField → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) * ∫⁻ p, F (seen γ (Real.exp v) (rooted γ a v u p)) ∂fieldSample hWin latH

/-- The mean over the lateral field, with the insertion at `1`. -/
def psi (γ : ℝ) (F : HField → ℝ≥0∞) (X : C(ℝ, ℝ)) : ℝ≥0∞ := ∫⁻ Y, F (fl γ (X, Y) + regular hWin (insert γ 0)) ∂Lt

theorem measurable_add_ins {F : HField → ℝ≥0∞} (hF : Measurable F) (γ : ℝ) (k : HField) :
    Measurable fun p : C(ℝ, ℝ) × HField => F (fl γ p + k) := hF.comp ((Lib.N25_2.measurable_add_fld _).comp (measurable_fl γ))

theorem measurable_psi {F : HField → ℝ≥0∞} (hF : Measurable F) (γ : ℝ) : Measurable (psi γ F) := (measurable_add_ins hF γ _).lintegral_prod_right'

/-- The path of `h_v` seen from `e^v`. -/
def pv (γ a v u : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) := tw (γ / 2) v (shiftC v (chi (tri (a - γ / 2)) (u, w)))

theorem measurable_pv (γ a v u : ℝ) : Measurable (pv γ a v u) :=
  (measurable_tw _ _).comp ((meas_shiftC v).comp ((meas_chi _).comp measurable_prodMk_left))

/-- The mean over the sample. -/
theorem mean_eq (γ a v u : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (seen γ (Real.exp v) (rooted γ a v u p)) ∂fieldSample hWin latH = ∫⁻ w, psi γ F (pv γ a v u w) ∂muW := by
  let K : C(ℝ, ℝ) × HField → ℝ≥0∞ := fun p => F (fl γ p + regular hWin (insert γ 0))
  have mK : Measurable K := measurable_add_ins hF γ _
  let S : TwoSided × HField → C(ℝ, ℝ) × HField := Prod.map (fun b => pv γ a v u (ln b)) (lat v)
  have e : ∀ᵐ p ∂fieldSample hWin latH, F (seen γ (Real.exp v) (rooted γ a v u p)) = K (S p) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_ln] with p h
    rw [rooted_ln γ a v u h]
    exact congrArg F (seen_rooted γ a v u (ln p.1) p.2)
  have m1 : Measurable fun b => pv γ a v u (ln b) := (measurable_pv γ a v u).comp mp_ln.measurable
  have hS : MeasurePreserving S (fieldSample hWin latH) ((muW.map (pv γ a v u)).prod Lt) := by
    have h1 : MeasurePreserving (fun b => pv γ a v u (ln b)) twoSided (muW.map (pv γ a v u)) :=
      (⟨measurable_pv γ a v u, rfl⟩ : MeasurePreserving (pv γ a v u) muW _).comp mp_ln
    exact h1.prod (mp_lat v)
  rw [lintegral_congr_ae e, hS.lintegral_comp mK, lintegral_prod _ mK.aemeasurable]
  exact lintegral_map (measurable_psi hF γ) (measurable_pv γ a v u)

/-- **The right side does not depend on `v`**, up to the factor of the statement. -/
theorem right_eq (γ a v : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    right γ a v F = ENNReal.ofReal (Real.exp (γ / 2 * (a - γ / 2) * v)) * ∫⁻ X, psi γ F (tw (γ / 2) 0 X) ∂lam (a - γ / 2) := by
  have hψ := measurable_psi hF γ
  set α := a - γ / 2 with hα
  have m1 : Measurable fun X => psi γ F (tw (γ / 2) v X) := hψ.comp (measurable_tw _ _)
  have m1' : Measurable fun X => psi γ F (tw (γ / 2) v (shiftC v X)) := m1.comp (meas_shiftC v)
  have m0 : Measurable fun X => psi γ F (tw (γ / 2) 0 X) := hψ.comp (measurable_tw _ _)
  have mu : Measurable fun u => ∫⁻ w, psi γ F (tw (γ / 2) v (shiftC v (chi (tri α) (u, w)))) ∂muW := (m1'.comp (meas_chi _)).lintegral_prod_right'
  have mp1 : Measurable fun p => psi γ F (tw (γ / 2) v (shiftC v (chi (tri α) p))) := m1'.comp (meas_chi _)
  have h1 : right γ a v F = ∫⁻ X, psi γ F (tw (γ / 2) v (shiftC v X)) ∂lam α := by
    unfold right lam
    simp only [mean_eq γ a v _ hF]
    rw [lintegral_map m1' (meas_chi _), lintegral_prod _ mp1.aemeasurable, lint_eL α mu]
    refine lintegral_congr fun u => ?_
    congr 3; rw [hα]; ring
  rw [h1, lam_shift α v m1, lint_lam α m1, lint_lam α m0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  have m2 : Measurable fun u => psi γ F (tw (γ / 2) 0 (chi (tri α) (u, w))) := m0.comp ((meas_chi _).comp measurable_prodMk_right)
  have h2 := eL_add α (γ / 2 * v) m2
  rw [show α * (γ / 2 * v) = γ / 2 * α * v by ring] at h2
  rw [← h2]
  refine lintegral_congr fun u => congrArg (psi γ F) ?_
  ext x
  show u + √2 * w x + -(α * |x|) + (γ / 2 * v - γ / 2 * |x|) = u + γ / 2 * v + √2 * w x + -(α * |x|) + (γ / 2 * 0 - γ / 2 * |x|)
  ring

end MoT.S24N8A
