import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.S02C9F

/-!
# 2.C10, 2.C11, 2.coneExc: the words

Used from the finished piece 2.C9: `S02C9.Mk` (marks: path piece, lifetime), `S02C9.endp` (end point `J = e(ζ)`), `S02C9.Ax b` (the marks
which end on the open axis `b`), `Sec2.scaleMark c` (Brownian scaling `S_c`), `Pf.S02_C0.cr b` (coordinate; `true` = first).
`axPt b l`: the point `l e_b` of the axis `b`. `shapeLaw μ w`: the law `(S_l)_* μ_b` at `w = l e_b`. `IsShape`: the gap measure is
`Σ_b ∫ c c_p l^{-1-p} dl (S_l)_* μ_b`. `swapMark`: exchange of the two coordinates of a mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9
open scoped NNReal ENNReal

namespace MoT.Sk02x

/-- The point at distance `l` on the axis `b`: `(l,0)` for `b = true`, `(0,l)` for `b = false`. -/
def axPt (b : Bool) (l : ℝ) : ℝ × ℝ := bif b then (l, 0) else (0, l)

/-- The law `(S_l)_* μ_b` at the point `w = l e_b` of an axis, where `μ_b` is the law of the marks with end point `e_b`.
Off the axes the value has no meaning (it is a probability measure as soon as the `μ b` are). -/
def shapeLaw (μ : Bool → Measure Mk) (w : ℝ × ℝ) : Measure Mk :=
  if 0 < w.1 then (μ true).map (scaleMark w.1.toNNReal) else (μ false).map (scaleMark w.2.toNNReal)

/-- `μ_b` are the laws of the marks of `n` normalized to the end point `e_b`, and `n` is recovered from them and from the measure
`c c_p l^{-1-p} dl` of the size of the end point, the same on both axes: `n = Σ_b ∫ c c_p l^{-1-p} (S_l)_* μ_b dl`, `p = expo ρ`. -/
structure IsShape (ρ c : ℝ) (n : Measure Mk) (μ : Bool → Measure Mk) : Prop where
  prob : ∀ b, IsProbabilityMeasure (μ b)
  endpt : ∀ b, ∀ᵐ q ∂μ b, endp q = axPt b 1
  decomp : ∀ f : Mk → ℝ≥0∞, Measurable f → ∫⁻ q, f q ∂n =
    ∑ b, ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * l ^ (-1 - expo ρ)) * ∫⁻ q, f q ∂shapeLaw μ (axPt b l)

/-- Exchange of the two coordinates of the path. -/
def swapMark (q : Mk) : Mk := (toC fun u => (q.1 u).swap, q.2)

lemma axPt_mem (b : Bool) {l : ℝ} (hl : 0 < l) : axPt b l ∈ axes := by
  cases b
  · exact Or.inr ⟨rfl, hl⟩
  · exact Or.inl ⟨hl, rfl⟩

lemma exists_axPt {w : ℝ × ℝ} (hw : w ∈ axes) : ∃ (b : Bool) (l : ℝ), 0 < l ∧ w = axPt b l := by
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨true, w.1, h1, Prod.ext rfl h2⟩
  · exact ⟨false, w.2, h2, Prod.ext h1 rfl⟩

lemma shapeLaw_axPt (μ : Bool → Measure Mk) (b : Bool) {l : ℝ} (hl : 0 < l) :
    shapeLaw μ (axPt b l) = (μ b).map (scaleMark l.toNNReal) := by
  cases b
  · exact ite_eq_right (lt_irrefl (0 : ℝ))
  · exact ite_eq_left hl

/-- Joint measurability of the scaling. -/
lemma measurable_scaleMark₂ : Measurable fun x : ℝ≥0 × Mk => scaleMark x.1 x.2 := by
  have h2 : Measurable fun x : ℝ≥0 × Mk => x.1 ^ 2 * x.2.2 := by fun_prop
  refine Measurable.prodMk (ContinuousMap.measurable_iff_eval.2 fun t => ?_) h2
  have e : (fun x : ℝ≥0 × Mk => (scaleMark x.1 x.2).1 t) = fun x => (x.1 : ℝ) • x.2.1 (t / x.1 ^ 2) := by
    funext x
    rw [scaleMark_eq]
    rfl
  have h1 : Measurable fun x : ℝ≥0 × Mk => x.2.1 (t / x.1 ^ 2) :=
    (show Continuous fun y : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => y.1 y.2 by fun_prop).measurable.comp
      ((measurable_fst.comp measurable_snd).prodMk (measurable_const.div (measurable_fst.pow_const 2)))
  exact e ▸ (measurable_fst.coe_nnreal_real).smul h1

lemma measurable_map_scale (ν : Measure Mk) [SFinite ν] : Measurable fun c : ℝ≥0 => ν.map (scaleMark c) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [Measure.map_apply (measurable_scaleMark _) hA]
  exact measurable_measure_prodMk_left (measurable_scaleMark₂ hA)

/-- `w ↦ shapeLaw μ w` is a kernel. -/
lemma measurable_shapeLaw (μ : Bool → Measure Mk) [∀ b, SFinite (μ b)] : Measurable (shapeLaw μ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((measurable_map_scale (μ true)).comp measurable_fst.real_toNNReal)
    ((measurable_map_scale (μ false)).comp measurable_snd.real_toNNReal)

lemma isProbabilityMeasure_shapeLaw (μ : Bool → Measure Mk) (h : ∀ b, IsProbabilityMeasure (μ b)) (w : ℝ × ℝ) :
    IsProbabilityMeasure (shapeLaw μ w) := by
  have := h true
  have := h false
  unfold shapeLaw
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_scaleMark _).aemeasurable).2 inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_scaleMark _).aemeasurable).2 inferInstance

end MoT.Sk02x
