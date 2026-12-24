import MoT.Sk02xDef

/-!
# 2.C10a, part B: scaling of the marks and the normalized laws `shp n b`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0 MoT.Pf.S27_F1 MoT.Sk02x
open scoped NNReal ENNReal

namespace MoT.S02C10A

/-! ## The scaling of the marks -/

/-- The scaling with a real parameter. -/
def T (l : ℝ) (q : Mk) : Mk := scaleMark l.toNNReal q

lemma measurable_T : Measurable fun x : ℝ × Mk => T x.1 x.2 :=
  measurable_scaleMark₂.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

lemma T_apply (l : ℝ) (q : Mk) (t : ℝ≥0) : (T l q).1 t = (l.toNNReal : ℝ) • q.1 (t / l.toNNReal ^ 2) := by
  rw [T, scaleMark_eq]; rfl

lemma T_T (l m : ℝ) (hl : 0 < l) (_ : 0 < m) (q : Mk) : T l (T m q) = T (l * m) q := by
  refine Prod.ext (ContinuousMap.ext fun t => ?_) ?_
  · rw [T_apply, T_apply, T_apply, Real.toNNReal_mul hl.le, smul_smul, NNReal.coe_mul, div_div, mul_pow]
  · change l.toNNReal ^ 2 * (m.toNNReal ^ 2 * q.2) = (l * m).toNNReal ^ 2 * q.2
    rw [Real.toNNReal_mul hl.le, mul_pow, mul_assoc]

lemma endp_T {l : ℝ} (hl : 0 < l) (q : Mk) : endp (T l q) = l • endp q := by
  have h : l.toNNReal ^ 2 ≠ 0 := pow_ne_zero 2 (Real.toNNReal_pos.2 hl).ne'
  change (T l q).1 (l.toNNReal ^ 2 * q.2) = _
  rw [T_apply, mul_div_cancel_left₀ _ h, Real.coe_toNNReal l hl.le]
  rfl

lemma T_mem_Ax {l : ℝ} (hl : 0 < l) (b : Bool) (q : Mk) : T l q ∈ Ax b ↔ q ∈ Ax b := by
  simp only [Ax, mem_ofPred_eq, endp_T hl, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left hl, mul_eq_zero, hl.ne', false_or]

lemma eq_axPt {w : ℝ × ℝ} (b : Bool) (h : cr (!b) w = 0) : w = axPt b (cr b w) := by
  cases b <;> exact Prod.ext (by first | rfl | exact h) (by first | rfl | exact h)

lemma smul_axPt (b : Bool) (l x : ℝ) : l • axPt b x = axPt b (l * x) := by
  cases b <;> simp [axPt]

/-! ## The normalized laws -/

/-- The size of the end point on the axis `b`. -/
def sz (b : Bool) (q : Mk) : ℝ := cr b (endp q)

lemma measurable_sz (b : Bool) : Measurable (sz b) := (cr b).measurable.comp measurable_endp

/-- The normalized mark. -/
def nrm (b : Bool) (q : Mk) : Mk := T (sz b q)⁻¹ q

lemma measurable_nrm (b : Bool) : Measurable (nrm b) := measurable_T.comp ((measurable_sz b).inv.prodMk measurable_id)

/-- `μ_b`: the image under `S_{1/|J|}` of `n( · | J on the axis b, |J| > 1)`. -/
def shp (n : Measure Mk) (b : Bool) : Measure Mk :=
  (n (Ax b ∩ {q | 1 < sz b q}))⁻¹ • ((n.restrict (Ax b)).restrict {q | 1 < sz b q}).map (nrm b)

variable {σ ρ c : ℝ} {n : Measure Mk}

lemma scale_Ax (h : IsGapMeasure σ ρ n) (b : Bool) {l : ℝ} (hl : 0 < l) :
    (n.restrict (Ax b)).map (T l) = ENNReal.ofReal (l ^ expo ρ) • n.restrict (Ax b) := by
  have h1 : T l ⁻¹' Ax b = Ax b := ext fun q => T_mem_Ax hl b q
  have h2 := h.scale l.toNNReal (Real.toNNReal_pos.2 hl)
  rw [Real.coe_toNNReal l hl.le] at h2
  have h3 := Measure.restrict_map (μ := n) (measurable_scaleMark l.toNNReal) (measurableSet_Ax b)
  rw [h2, Measure.restrict_smul] at h3
  rw [h3]
  change _ = (n.restrict (T l ⁻¹' Ax b)).map (T l)
  rw [h1]

lemma mass (hc : 0 < c) (hp : 1 < expo ρ ∧ expo ρ < 2) (b : Bool)
    (he : (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) :
    n (Ax b ∩ {q | 1 < sz b q}) = ENNReal.ofReal (c * cStable (expo ρ) / expo ρ) := by
  have h := tail_pow hc hp one_pos 0 (by push_cast; linarith [hp.1])
  simp only [pow_zero, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.one_rpow, mul_one,
    Nat.cast_zero, sub_zero] at h
  rw [← h, ← he]
  refine Eq.trans ?_ (Measure.map_apply (measurable_sz b) measurableSet_Ioi).symm
  rw [Measure.restrict_apply (measurable_sz b measurableSet_Ioi), inter_comm]
  rfl

end MoT.S02C10A
