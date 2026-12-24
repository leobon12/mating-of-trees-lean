import MoT.Pf.S02_C8bc
import MoT.S24N5AA

/-!
# 2.coneLim, part A: the Markov property of the killed motion and of the motion run to its exit

* `lint_past`: past up to `a` and increments after `a`; `killedInt_first`: the killed motion seen from age `a` on.
* `shiftRun a`: a run seen from age `a` on, the dead mark `(0,0)` if it ends before; `run_shift`: the run seen from age `a` is the run from
  its position at age `a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

/-- Paths in the plane with a lifetime. -/
abbrev Run : Type := C(ℝ≥0, ℂ) × ℝ≥0

variable {θ : ℝ}

lemma stp_stopC (a : ℝ≥0) (y : ℂ) (w : PathC) : stp a (y, stopC a w) = stp a (y, w) := by
  ext u
  change y + w (min (min u a) a) = y + w (min u a)
  rw [min_assoc, min_self]

lemma measurable_stp (t : ℝ≥0) : Measurable (stp t) := (continuous_stp t).measurable

/-- **Markov property at a fixed age**: the killed past and the increments. -/
theorem lint_past (hθ : θ ∈ Ioo 0 π) (y : ℂ) (a : ℝ≥0) {F : PathC × PathC → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, (alive θ a).indicator 1 (stp a (y, w)) * F (stp a (y, w), incrC a w) ∂wienerC =
      killedInt θ a y fun x => ∫⁻ w', F (x, w') ∂wienerC := by
  have m1 : Measurable fun q : PathC × PathC => stp a (y, q.1) := (measurable_stp a).comp (measurable_const.prodMk measurable_fst)
  have h := lint_stop_incr a (F := fun q => (alive θ a).indicator 1 (stp a (y, q.1)) * F (stp a (y, q.1), q.2))
    (((measurable_one.indicator (measurableSet_alive hθ a)).comp m1).mul (hF.comp (m1.prodMk measurable_snd)))
  simp only [stp_stopC] at h
  rw [h, killedInt_eq]
  refine lintegral_congr fun w => ?_
  by_cases hw : stp a (y, w) ∈ alive θ a
  · simp only [indicator_of_mem hw, Pi.one_apply, one_mul]
  · simp only [indicator_of_notMem hw, zero_mul, lintegral_zero]

lemma stp_eval (a : ℝ≥0) (y : ℂ) (w : PathC) {u : ℝ≥0} (hu : u ≤ a) : stp a (y, w) u = y + w u := by
  change y + w (min u a) = _
  rw [min_eq_left hu]

lemma incr_eval (a : ℝ≥0) (y : ℂ) (w : PathC) (u : ℝ≥0) : stp a (y, w) a + incrC a w u = y + w (a + u) := by
  rw [stp_eval a y w le_rfl]
  change y + w a + (w (a + u) - w a) = _
  ring

lemma alive_iff (a : ℝ≥0) (y : ℂ) (w : PathC) : stp a (y, w) ∈ alive θ a ↔ ∀ u ≤ a, y + w u ∈ Lev.sector θ :=
  ⟨fun h u hu => stp_eval a y w hu ▸ h ⟨zero_le, hu⟩, fun h u hu => (stp_eval a y w hu.2).symm ▸ h u hu.2⟩

lemma alive_add (a b : ℝ≥0) (y : ℂ) (w : PathC) : stp (a + b) (y, w) ∈ alive θ (a + b) ↔
    stp a (y, w) ∈ alive θ a ∧ stp b (stp a (y, w) a, incrC a w) ∈ alive θ b := by
  simp only [alive_iff, incr_eval]
  refine ⟨fun h => ⟨fun _ hu => h _ (hu.trans le_self_add), fun u hu => h _ (add_le_add le_rfl hu)⟩, fun ⟨h1, h2⟩ u hu => ?_⟩
  rcases le_total u a with h | h
  · exact h1 u h
  · have := h2 (u - a) (tsub_le_iff_left.2 hu)
    rwa [add_tsub_cancel_of_le h] at this

lemma window_stp (a b : ℝ≥0) (y : ℂ) (w : PathC) :
    window (fun u => stp (a + b) (y, w) u) a b = stp b (stp a (y, w) a, incrC a w) := by
  ext u
  rw [S02CE.window_apply (ContinuousMap.continuous _), stp_eval _ _ _ (add_le_add le_rfl (min_le_right _ _))]
  exact (incr_eval a y w (min u b)).symm

lemma measurable_killedInt (hθ : θ ∈ Ioo 0 π) (b : ℝ≥0) {G : PathC → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun z => killedInt θ b z G := by
  simp only [killedInt_eq]
  exact ((hG.indicator (measurableSet_alive hθ b)).comp (measurable_stp b)).lintegral_prod_right'

/-- **The killed motion seen from age `a > 0` on** is the killed motion from its position at age `a`. -/
theorem killedInt_first (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ Lev.sector θ) {a : ℝ≥0} (ha : 0 < a) (b : ℝ≥0) {G : PathC → ℝ≥0∞}
    (hG : Measurable G) : killedInt θ (a + b) y (fun x => G (window (fun u => x u) a b)) =
      ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ a y z) * killedInt θ b z G := by
  rw [← killedInt_one hθ hy ha (measurable_killedInt hθ b hG), killedInt_eq]
  simp only [killedInt_eq (θ := θ) b]
  have hF : Measurable fun q : PathC × PathC => (alive θ b).indicator G (stp b (q.1 a, q.2)) :=
    (hG.indicator (measurableSet_alive hθ b)).comp ((measurable_stp b).comp (((measurable_evalC a).comp measurable_fst).prodMk measurable_snd))
  rw [← lint_past hθ y a hF]
  refine lintegral_congr fun w => ?_
  by_cases h1 : stp a (y, w) ∈ alive θ a
  · by_cases h2 : stp b (stp a (y, w) a, incrC a w) ∈ alive θ b
    · rw [indicator_of_mem ((alive_add a b y w).2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2, window_stp, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (fun h => h2 ((alive_add a b y w).1 h).2), indicator_of_notMem h2, mul_zero]
  · rw [indicator_of_notMem (fun h => h1 ((alive_add a b y w).1 h).1), indicator_of_notMem h1, zero_mul]

/-! ## Runs -/

/-- The end point of a run. -/
def fin (q : Run) : ℂ := q.1 q.2

lemma measurable_fin : Measurable fin := measurable_eval₂

/-- The dead mark. -/
def dead : Run := (0, 0)

/-- A run seen from age `a` on. -/
def shiftRun (a : ℝ≥0) (q : Run) : Run := if a < q.2 then (toC fun s => q.1 (a + s), q.2 - a) else dead

lemma measurable_shiftRun (a : ℝ≥0) : Measurable (shiftRun a) :=
  Measurable.ite (measurableSet_long a) (measurable_shift a) measurable_const

lemma shiftRun_dead (a : ℝ≥0) : shiftRun a dead = dead := ite_eq_right (not_lt.2 (zero_le (a := a)))

lemma fin_shiftRun {a : ℝ≥0} {q : Run} (h : a < q.2) : fin (shiftRun a q) = fin q := by
  rw [shiftRun, ite_eq_left h]
  change (toC fun s => q.1 (a + s)) (q.2 - a) = q.1 q.2
  rw [shift_apply, add_tsub_cancel_of_le h.le]

lemma exitTime_add {D : Set ℂ} {γ : ℝ≥0 → ℂ} {a : ℝ≥0} (h : ∀ u ≤ a, γ u ∈ D) :
    exitTime D γ = a + exitTime D fun u => γ (a + u) := by
  refine le_antisymm ?_ ?_
  · unfold exitTime
    rw [ENNReal.add_iInf]
    refine le_iInf fun u => ?_
    by_cases hu : γ (a + u) ∈ D
    · simp [hu]
    · simp only [hu, not_false_eq_true, iInf_pos]
      exact (iInf₂_le (f := fun (s : ℝ≥0) (_ : γ s ∉ D) => (s : ℝ≥0∞)) (a + u) hu).trans (by push_cast; exact le_rfl)
  · refine le_iInf₂ fun s hs => ?_
    have has : a < s := not_le.1 fun hc => hs (h s hc)
    have e : a + (s - a) = s := add_tsub_cancel_of_le has.le
    refine (add_le_add le_rfl (iInf₂_le (f := fun (s : ℝ≥0) (_ : γ (a + s) ∉ D) => (s : ℝ≥0∞)) (s - a) (by rwa [e]))).trans ?_
    rw [← ENNReal.coe_add, e]

/-- The motion from `y` leaves the sector. -/
def Exits (θ : ℝ) (y : ℂ) (w : PathC) : Prop := exitTime (Lev.sector θ) (fun u => y + w u) ≠ ⊤

lemma ae_exits (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ Lev.sector θ) : ∀ᵐ w ∂wienerC, Exits θ y w :=
  (Pf.S02_C8b2.ae_exit_wiener hθ hy).mono fun _ h => h.ne

lemma coe_exitAge {y : ℂ} {w : PathC} (h : Exits θ y w) :
    ((exitAge θ y w : ℝ≥0) : ℝ≥0∞) = exitTime (Lev.sector θ) fun u => y + w u := ENNReal.coe_toNNReal h

lemma lt_exitAge_iff (hθ : θ ∈ Ioo 0 π) {y : ℂ} {w : PathC} (h : Exits θ y w) (a : ℝ≥0) :
    a < (exitRun θ y w).2 ↔ stp a (y, w) ∈ alive θ a := by
  rw [alive_iff, ← lt_exit_iff (isOpen_sec hθ) (by fun_prop) a, ← coe_exitAge h, ENNReal.coe_lt_coe]
  rfl

/-- **The run seen from age `a`** is the run from the position at age `a`. -/
lemma run_shift (hθ : θ ∈ Ioo 0 π) {y : ℂ} {w : PathC} (h : Exits θ y w) {a : ℝ≥0} (ha : stp a (y, w) ∈ alive θ a) :
    Exits θ (stp a (y, w) a) (incrC a w) ∧ shiftRun a (exitRun θ y w) = exitRun θ (stp a (y, w) a) (incrC a w) := by
  have e := exitTime_add ((alive_iff a y w).1 ha)
  have e' : (fun u => stp a (y, w) a + incrC a w u) = fun u => y + w (a + u) := funext (incr_eval a y w)
  have h2 : Exits θ (stp a (y, w) a) (incrC a w) := by
    unfold Exits
    rw [e']
    intro ht
    rw [ht, add_top] at e
    exact h e
  have e3 : exitAge θ y w = a + exitAge θ (stp a (y, w) a) (incrC a w) := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, coe_exitAge h, coe_exitAge h2, e', e]
  refine ⟨h2, ?_⟩
  have hlt := (lt_exitAge_iff hθ h a).2 ha
  rw [shiftRun, ite_eq_left hlt]
  refine Prod.ext (ContinuousMap.ext fun s => ?_) ?_
  · change (toC fun s => (exitRun θ y w).1 (a + s)) s = _
    rw [shift_apply, exitRun_fst, exitRun_fst, incr_eval, e3, min_add_add_left]
  · change exitAge θ y w - a = exitAge θ (stp a (y, w) a) (incrC a w)
    rw [e3, add_tsub_cancel_left]

end MoT.S02CL
