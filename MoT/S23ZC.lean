import MoT.S04L4
import QuantumZipper.LQG.WedgeProcess

/-!
# The radial path of the library wedge is the last-zero chart

The path `x ↦ A(-x)` of the zipper library, built from two independent Brownian motions, has the law of the last-zero chart
`Anc.lastZero 2 (Q - α)` (`wedge_path_law`). Both are one measurable gluing of a Brownian motion and the motion after its last zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (wedgePath)
open scoped NNReal ENNReal Real

namespace MoT.S23Z

open MoT.S04L1 (shiftPath)

/-- A Brownian motion with drift on the left and a path from zero on the right. -/
def glue (d : ℝ) (p : HalfPath × HalfPath) : C(ℝ, ℝ) :=
  ⟨fun x => √2 * (p.1 (-x).toNNReal - p.1 0) + d * min x 0 + (p.2 x.toNNReal - p.2 0),
    ((continuous_const.mul ((p.1.continuous.comp (continuous_real_toNNReal.comp continuous_neg)).sub continuous_const)).add
      (continuous_const.mul (continuous_id.min continuous_const))).add
      ((p.2.continuous.comp continuous_real_toNNReal).sub continuous_const)⟩

theorem glue_apply (d : ℝ) (p : HalfPath × HalfPath) (x : ℝ) :
    glue d p x = √2 * (p.1 (-x).toNNReal - p.1 0) + d * min x 0 + (p.2 x.toNNReal - p.2 0) := rfl

theorem measurable_glue (d : ℝ) : Measurable (glue d) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  have h1 : ∀ t : ℝ≥0, Measurable fun p : HalfPath × HalfPath => p.1 t := fun t => (S04L1.measurable_eval t).comp measurable_fst
  have h2 : ∀ t : ℝ≥0, Measurable fun p : HalfPath × HalfPath => p.2 t := fun t => (S04L1.measurable_eval t).comp measurable_snd
  exact ((((h1 _).sub (h1 0)).const_mul _).add_const _).add ((h2 _).sub (h2 0))

/-- `√2 w + d t`. -/
def dr (d : ℝ) (w : HalfPath) : HalfPath := Lev.toC fun t => 0 + √2 * w t + d * t

theorem dr_apply (d : ℝ) (w : HalfPath) (t : ℝ≥0) : dr d w t = √2 * w t + d * t := by
  unfold dr; rw [S04L1.toC_apply (by fun_prop)]; ring

theorem measurable_dr (d : ℝ) : Measurable (dr d) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun w : HalfPath => dr d w t) = fun w => √2 * w t + d * t := funext fun w => dr_apply d w t
  rw [e]
  exact ((S04L1.measurable_eval t).const_mul _).add_const _

/-- The path after its last zero. -/
def after (w : HalfPath) : HalfPath := shiftPath (Lev.lastVisit w 0) w

theorem after_apply (w : HalfPath) (t : ℝ≥0) : after w t = w (Lev.lastVisit w 0 + t) := rfl

theorem measurable_after : Measurable after := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h : Measurable fun w : HalfPath => Lev.lastVisit w 0 := by
    have h := QuantumZipper.Williams.measurable_lastPass (f := fun (w : HalfPath) t => w t)
      (fun w => w.continuous) (fun t => S04L1.measurable_eval t)
    simpa only [QuantumZipper.Williams.lastPass, Lev.lastVisit] using h
  exact measurable_eval_path.comp (measurable_id.prodMk (h.add_const t))

theorem at_lastVisit {w : HalfPath} (h : w 0 = 0) : w (Lev.lastVisit w 0) = 0 := by
  unfold Lev.lastVisit
  by_cases hb : BddAbove {t : ℝ≥0 | w t = 0}
  · have hc : IsClosed {t : ℝ≥0 | w t = 0} := isClosed_eq w.continuous continuous_const
    exact hc.csSup_mem ⟨0, h⟩ hb
  · rw [NNReal.sSup_of_not_bddAbove hb]; exact h

/-- The real last zero of the library is the last visit. -/
theorem lastZero_eq (d : ℝ) (w : HalfPath) {f : ℝ → ℝ} (hf : ∀ t : ℝ≥0, f t = dr d w t) :
    QuantumZipper.lastZero f = (Lev.lastVisit (dr d w) 0 : ℝ) := by
  unfold QuantumZipper.lastZero Lev.lastVisit
  rw [NNReal.coe_sSup]
  congr 1
  ext s
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨⟨s, h0⟩, ?_, rfl⟩
    exact (hf ⟨s, h0⟩).symm.trans h1
  · rintro ⟨t, h1, rfl⟩
    exact ⟨t.2, (hf t).trans h1⟩

/-- The library path, read backwards. -/
theorem wedge_glue (α Q : ℝ) {u w : HalfPath} (hu : u 0 = 0) (hw : w 0 = 0) (x : ℝ) :
    wedgePath α Q u w (-x) = glue (Q - α) (u, after (dr (Q - α) w)) x := by
  rw [glue_apply]
  have hf : ∀ t : ℝ≥0, √2 * w ((t : ℝ)).toNNReal - (α - Q) * (t : ℝ) = dr (Q - α) w t := fun t => by
    rw [dr_apply, Real.toNNReal_coe]; ring
  have h0 : dr (Q - α) w 0 = 0 := by rw [dr_apply, hw]; simp
  have hs := at_lastVisit h0
  have hz := lastZero_eq (Q - α) w (f := fun s => √2 * w s.toNNReal - (α - Q) * s) hf
  by_cases hx : 0 ≤ -x
  · have h1 : x.toNNReal = 0 := Real.toNNReal_of_nonpos (by linarith)
    have h2 : min x 0 = x := min_eq_left (by linarith)
    have e : wedgePath α Q u w (-x) = √2 * u (-x).toNNReal + (α - Q) * -x := if_pos hx
    rw [e, h1, h2]
    show _ = √2 * (u (-x).toNNReal - u 0) + (Q - α) * x + (after _ 0 - after _ 0)
    rw [hu]; ring
  · have hx' : 0 < x := by linarith [not_le.1 hx]
    have h1 : (-x).toNNReal = 0 := Real.toNNReal_of_nonpos (by linarith)
    have h2 : min x 0 = 0 := min_eq_right hx'.le
    have e : wedgePath α Q u w (-x) = (fun s : ℝ => √2 * w s.toNNReal - (α - Q) * s)
        (- -x + QuantumZipper.lastZero fun s : ℝ => √2 * w s.toNNReal - (α - Q) * s) := if_neg hx
    obtain ⟨s, hsd⟩ : ∃ s, s = Lev.lastVisit (dr (Q - α) w) 0 := ⟨_, rfl⟩
    rw [e, hz, h1, h2]
    show √2 * w (- -x + _).toNNReal - (α - Q) * (- -x + _) = √2 * (u 0 - u 0) + (Q - α) * 0 +
      (dr (Q - α) w (_ + x.toNNReal) - dr (Q - α) w (_ + 0))
    rw [add_zero (Lev.lastVisit _ _), hs, ← hsd]
    have h3 : - -x + (s : ℝ) = ((s + x.toNNReal : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, Real.coe_toNNReal x hx'.le]; ring
    rw [h3, hf]; ring

theorem after_law {d : ℝ} (hd : 0 < d) : wiener.map (fun w => after (dr d w)) = Lev.condPosLaw 2 d := by
  rw [← S04L1.map_after_lastZero two_pos hd, S04L1.wiener_eq]
  unfold Lev.driftLaw
  exact (Measure.map_map measurable_after (measurable_dr d)).symm

/-- `condPos` as a path. -/
def cpp (d : ℝ) (b : Fin 3 → HalfPath) : HalfPath := ⟨condPos 2 d b, continuous_condPos 2 d b⟩

theorem measurable_cpp (d : ℝ) : Measurable (cpp d) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (measurable_condPos 2 d).comp measurable_prodMk_right

theorem lastZero_glue (d : ℝ) {b : TwoSided} (h1 : b.1 0 = 0) (h2 : cpp d b.2.1 0 = 0) (x : ℝ) :
    Anc.lastZero 2 d b x = glue d (b.1, cpp d b.2.1) x := by
  rw [glue_apply]
  by_cases hx : 0 ≤ x
  · have h3 : (-x).toNNReal = 0 := Real.toNNReal_of_nonpos (by linarith)
    have e : Anc.lastZero 2 d b x = cpp d b.2.1 x.toNNReal := if_pos hx
    rw [e, h3, min_eq_right hx, h2]; ring
  · have hx' : x < 0 := not_le.1 hx
    have h3 : x.toNNReal = 0 := Real.toNNReal_of_nonpos hx'.le
    have e : Anc.lastZero 2 d b x = √2 * b.1 (-x).toNNReal + d * x := if_neg hx
    rw [e, h3, min_eq_left hx'.le]
    show _ = √2 * (b.1 (-x).toNNReal - b.1 0) + d * x + (cpp d b.2.1 0 - cpp d b.2.1 0)
    rw [h1]; ring

theorem wiener_zero : ∀ᵐ w ∂wiener, (w : HalfPath) 0 = 0 := by rw [S04L1.wiener_eq]; exact S04L1.ae_wiener_zero

theorem pi_zero : ∀ᵐ b ∂Measure.pi fun _ : Fin 3 => wiener, ∀ i, (b i : HalfPath) 0 = 0 := by
  refine ae_all_iff.2 fun i => ?_
  exact (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae wiener_zero

/-- Almost surely the last-zero chart is glued from its two halves. -/
theorem ae_lastZero (d : ℝ) : ∀ᵐ b ∂twoSided, ∀ x, Anc.lastZero 2 d b x = glue d (b.1, cpp d b.2.1) x := by
  unfold twoSided
  have h1 : ∀ᵐ b ∂wiener.prod ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)), b.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae wiener_zero
  have h2 : ∀ᵐ b ∂wiener.prod ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)), ∀ i, b.2.1 i 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae pi_zero)
  filter_upwards [h1, h2] with b a c
  refine lastZero_glue d a ?_
  show √((√2 * b.2.1 0 0 + d * ((0 : ℝ≥0) : ℝ)) ^ 2 + 2 * b.2.1 1 0 ^ 2 + 2 * b.2.1 2 0 ^ 2) = 0
  rw [c, c, c]; simp

theorem halves_law (d : ℝ) : twoSided.map (fun b : TwoSided => (b.1, cpp d b.2.1)) = wiener.prod (Lev.condPosLaw 2 d) := by
  have h1 : ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)).map (fun b => cpp d b.1) =
      Lev.condPosLaw 2 d := by
    have h2 := Measure.map_map (μ := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener))
      (measurable_cpp d) measurable_fst
    rw [Measure.map_fst_prod, measure_univ, one_smul] at h2
    exact h2.symm.trans (S04L1.map_condPos 2 d)
  have h3 := Measure.map_prod_map wiener ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener))
    measurable_id ((measurable_cpp d).comp measurable_fst)
  rw [Measure.map_id] at h3
  rw [← h1]
  exact h3.symm

/-- Almost surely the library path, read backwards, is glued in the same way. -/
theorem ae_wedge (α Q : ℝ) : ∀ᵐ p ∂wiener.prod wiener, ∀ x,
    wedgePath α Q p.1 p.2 (-x) = glue (Q - α) (p.1, after (dr (Q - α) p.2)) x := by
  have h1 : ∀ᵐ p ∂wiener.prod wiener, p.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae wiener_zero
  have h2 : ∀ᵐ p ∂wiener.prod wiener, p.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae wiener_zero
  filter_upwards [h1, h2] with p a b using wedge_glue α Q a b

/-- **The radial path of the library wedge has the law of the last-zero chart.** -/
theorem wedge_path_law {α Q : ℝ} (h : α < Q) :
    (wiener.prod wiener).map (fun p => glue (Q - α) (p.1, after (dr (Q - α) p.2))) =
      twoSided.map fun b => Anc.toR (Anc.lastZero 2 (Q - α) b) := by
  have hd : 0 < Q - α := sub_pos.2 h
  have e1 : (fun b => Anc.toR (Anc.lastZero 2 (Q - α) b)) =ᵐ[twoSided] fun b => glue (Q - α) (b.1, cpp (Q - α) b.2.1) := by
    filter_upwards [ae_lastZero (Q - α)] with b hb
    rw [funext hb]; exact S04L4.toR_coe _
  have m1 : Measurable fun b : TwoSided => (b.1, cpp (Q - α) b.2.1) :=
    measurable_fst.prodMk ((measurable_cpp _).comp measurable_snd.fst)
  have m2 : Measurable fun w => after (dr (Q - α) w) := measurable_after.comp (measurable_dr _)
  have m3 : Measurable fun p : HalfPath × HalfPath => (p.1, after (dr (Q - α) p.2)) :=
    measurable_fst.prodMk (m2.comp measurable_snd)
  have h3 := Measure.map_prod_map wiener wiener measurable_id m2
  rw [Measure.map_id, after_law hd] at h3
  have h4 : (wiener.prod wiener).map (fun p : HalfPath × HalfPath => (p.1, after (dr (Q - α) p.2))) =
      wiener.prod (Lev.condPosLaw 2 (Q - α)) := h3.symm
  have h5 := Measure.map_map (μ := wiener.prod wiener) (measurable_glue (Q - α)) m3
  have h6 := Measure.map_map (μ := twoSided) (measurable_glue (Q - α)) m1
  rw [Measure.map_congr e1]
  refine h5.symm.trans (Eq.trans ?_ h6)
  rw [h4, halves_law]

end MoT.S23Z
