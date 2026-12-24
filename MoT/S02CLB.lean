import MoT.S02CLA
import MoT.S02CEC

/-!
# 2.coneLim, part B: the exit law on the ray of angle `θ`

`exit_ray`: the law of the end of a run on the ray. `run_past`: the same together with the path up to an age.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

variable {θ : ℝ}

/-- The point at distance `r` on the ray of angle `θ`. -/
def ry (θ r : ℝ) : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)

lemma measurable_ry (θ : ℝ) : Measurable (ry θ) := Complex.measurable_ofReal.mul_const _

lemma arg_ry (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) : (ry θ r).arg = θ := Pf.S02_C8a.arg_ray hθ hr

lemma norm_ry {r : ℝ} (hr : 0 < r) : ‖ry θ r‖ = r := Pf.S02_C8a.norm_ray hr θ

lemma ry_ne {r : ℝ} (hr : 0 < r) : ry θ r ≠ 0 := norm_pos_iff.1 (by rw [norm_ry hr]; exact hr)

lemma harm_ry (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) : harm (π / θ) (ry θ r) = 0 := by
  rw [harm, arg_ry hθ hr, div_mul_cancel₀ π hθ.1.ne', Real.sin_pi, mul_zero]

lemma slit_ry (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) : ry θ r ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff_arg.2 ⟨by rw [arg_ry hθ hr]; exact hθ.2.ne, ry_ne hr⟩

/-- The points of the ray of angle `θ` at a distance in `A`. -/
def onRay (θ : ℝ) (A : Set ℝ) : Set ℂ := {z | z.arg = θ ∧ ‖z‖ ∈ A}

lemma measurableSet_onRay (θ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (onRay θ A) :=
  (measurableSet_eq_fun Complex.measurable_arg measurable_const).inter (measurable_norm hA)

/-- The end of a run is on the ray at a distance in `A`. -/
def endsIn (θ : ℝ) (A : Set ℝ) : Set Run := fin ⁻¹' onRay θ A

lemma measurableSet_endsIn (θ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (endsIn θ A) :=
  measurable_fin (measurableSet_onRay θ hA)

lemma fin_exitRun (y : ℂ) (w : PathC) : fin (exitRun θ y w) = exitPoint (Lev.sector θ) fun u => y + w u := by
  rw [fin, exitRun_fst]
  change y + w (min (exitAge θ y w) (exitAge θ y w)) = _
  rw [min_self]
  rfl

lemma measurable_run (hθ : θ ∈ Ioo 0 π) (y : ℂ) : Measurable fun w : PathC => exitRun θ y w :=
  (measurable_exitRun hθ).comp measurable_prodMk_left

/-- The density of the exit point on the ray of angle `θ`. -/
def dens (θ r : ℝ) (y : ℂ) : ℝ≥0∞ := ENNReal.ofReal (exitDens (π / θ) (ry θ r) y)

lemma measurable_dens₂ (θ : ℝ) : Measurable fun q : ℝ × ℂ => dens θ q.1 q.2 := by
  have h : Measurable fun q : ℝ × ℂ => (ry θ q.1, q.2) := ((measurable_ry θ).comp measurable_fst).prodMk measurable_snd
  exact ((measurable_exitDens₂ (π / θ)).comp h).ennreal_ofReal

lemma dens_eq (θ r : ℝ) (y : ℂ) : dens θ r y = ENNReal.ofReal (exitDens (π / θ) (ry θ r) y) := rfl

attribute [irreducible] dens

lemma measurable_dens (θ r : ℝ) : Measurable (dens θ r) := (measurable_dens₂ θ).comp measurable_prodMk_left

lemma measurable_dens_left (θ : ℝ) (y : ℂ) : Measurable fun r => dens θ r y := (measurable_dens₂ θ).comp measurable_prodMk_right

lemma measurable_dens_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => dens θ (f a) (g a) := (measurable_dens₂ θ).comp (hf.prodMk hg)

lemma mem_endsIn {A : Set ℝ} {q : Run} : q ∈ endsIn θ A ↔ fin q ∈ onRay θ A := Iff.rfl

lemma ofReal_onRay (hθ : θ ∈ Ioo 0 π) (A : Set ℝ) : (fun r : ℝ => (r : ℂ)) ⁻¹' onRay θ A ∩ Ioi 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun r ⟨h1, h2⟩ => ?_
  have h3 : (r : ℂ).arg = θ := h1.1
  rw [Complex.arg_ofReal_of_nonneg (le_of_lt h2)] at h3
  exact hθ.1.ne h3

lemma ry_onRay (hθ : θ ∈ Ioo 0 π) {A : Set ℝ} (hA0 : A ⊆ Ioi 0) : ry θ ⁻¹' onRay θ A ∩ Ioi 0 = A := by
  ext r
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ‖ry θ r‖ ∈ A := h1.2
    rwa [norm_ry h2] at h3
  · intro h
    have h0 : 0 < r := hA0 h
    exact ⟨⟨arg_ry hθ h0, show ‖ry θ r‖ ∈ A by rwa [norm_ry h0]⟩, h0⟩

lemma onSides_onRay (hθ : θ ∈ Ioo 0 π) (g : ℂ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) :
    onSides θ g (onRay θ A) = ∫⁻ r in A, ENNReal.ofReal (g (ry θ r)) := by
  have hR := measurableSet_onRay θ hA
  have e1 : ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (g r)).map (fun r : ℝ => (r : ℂ)) (onRay θ A) = 0 := by
    rw [Measure.map_apply Complex.measurable_ofReal hR, withDensity_apply _ (Complex.measurable_ofReal hR),
      Measure.restrict_restrict (Complex.measurable_ofReal hR), ofReal_onRay hθ, Measure.restrict_empty, lintegral_zero_measure]
  have e2 : ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (g (ry θ r))).map (ry θ) (onRay θ A) =
      ∫⁻ r in A, ENNReal.ofReal (g (ry θ r)) := by
    rw [Measure.map_apply (measurable_ry θ) hR, withDensity_apply _ (measurable_ry θ hR),
      Measure.restrict_restrict (measurable_ry θ hR), ry_onRay hθ hA0]
  exact (congrArg₂ (· + ·) e1 e2).trans (zero_add _)

theorem exit_ray (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ Lev.sector θ) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) :
    wienerC {w | exitRun θ y w ∈ endsIn θ A} = ∫⁻ r in A, dens θ r y := by
  have e1 : {w | exitRun θ y w ∈ endsIn θ A} = (fun w : PathC => exitPoint (Lev.sector θ) fun u => y + w u) ⁻¹' onRay θ A := by
    ext w
    rw [mem_ofPred_eq, mem_endsIn, fin_exitRun]
    rfl
  rw [e1, ← Measure.map_apply (Pf.S02_C8b2.measurable_exitPoint_right (isOpen_sec hθ) y) (measurableSet_onRay θ hA),
    Pf.S02_C8b2.exit_wiener hθ hy]
  simp only [dens_eq]
  exact onSides_onRay hθ _ hA hA0

/-- What is tested in `run_past`: the past, and whether the run ends in `A`. -/
def pastEnd (θ : ℝ) (t : ℝ≥0) (A : Set ℝ) (Φ : PathC → ℝ≥0∞) (q : PathC × PathC) : ℝ≥0∞ :=
  Φ q.1 * (endsIn θ A).indicator 1 (exitRun θ (q.1 t) q.2)

lemma measurable_pastEnd (hθ : θ ∈ Ioo 0 π) (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (pastEnd θ t A Φ) :=
  (hΦ.comp measurable_fst).mul ((measurable_one.indicator (measurableSet_endsIn θ hA)).comp
    ((measurable_exitRun hθ).comp (((measurable_evalC t).comp measurable_fst).prodMk measurable_snd)))

lemma window_run {y : ℂ} {w : PathC} {t : ℝ≥0} (h : t < (exitRun θ y w).2) : window (fun u => (exitRun θ y w).1 u) 0 t = stp t (y, w) := by
  ext u
  rw [Pf.S02_C8bc.window_apply, exitRun_fst, min_eq_left ((min_le_right u t).trans (show t ≤ exitAge θ y w from h.le))]
  rfl

lemma run_split (hθ : θ ∈ Ioo 0 π) {y : ℂ} {w : PathC} (hw : Exits θ y w) (t : ℝ≥0) (A : Set ℝ) (Φ : PathC → ℝ≥0∞) :
    {q : Run | t < q.2 ∧ q ∈ endsIn θ A}.indicator (fun q => Φ (window (fun u => q.1 u) 0 t)) (exitRun θ y w) =
      (alive θ t).indicator 1 (stp t (y, w)) * pastEnd θ t A Φ (stp t (y, w), incrC t w) := by
  by_cases h1 : stp t (y, w) ∈ alive θ t
  · have hlt := (lt_exitAge_iff hθ hw t).2 h1
    have e2 : exitRun θ y w ∈ endsIn θ A ↔ exitRun θ (stp t (y, w) t) (incrC t w) ∈ endsIn θ A := by
      rw [← (run_shift hθ hw h1).2, mem_endsIn, mem_endsIn, fin_shiftRun hlt]
    rw [indicator_of_mem h1, Pi.one_apply, one_mul, pastEnd]
    by_cases h2 : exitRun θ y w ∈ endsIn θ A
    · rw [indicator_of_mem (show exitRun θ y w ∈ {q : Run | t < q.2 ∧ q ∈ endsIn θ A} from ⟨hlt, h2⟩), indicator_of_mem (e2.1 h2),
        Pi.one_apply, mul_one, window_run hlt]
    · rw [indicator_of_notMem (show exitRun θ y w ∉ {q : Run | t < q.2 ∧ q ∈ endsIn θ A} from fun h => h2 h.2),
        indicator_of_notMem fun h => h2 (e2.2 h), mul_zero]
  · rw [indicator_of_notMem h1, zero_mul,
      indicator_of_notMem (show exitRun θ y w ∉ {q : Run | t < q.2 ∧ q ∈ endsIn θ A} from fun h => h1 ((lt_exitAge_iff hθ hw t).1 h.1))]

lemma pastEnd_lint (hθ : θ ∈ Ioo 0 π) (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) (Φ : PathC → ℝ≥0∞) {x : PathC}
    (hx : x t ∈ Lev.sector θ) : ∫⁻ w', pastEnd θ t A Φ (x, w') ∂wienerC = ∫⁻ r in A, Φ x * dens θ r (x t) := by
  have m2 : MeasurableSet {w' | exitRun θ (x t) w' ∈ endsIn θ A} := measurable_run hθ (x t) (measurableSet_endsIn θ hA)
  have e : ∀ w', pastEnd θ t A Φ (x, w') = Φ x * {w' | exitRun θ (x t) w' ∈ endsIn θ A}.indicator 1 w' := fun w' => rfl
  simp only [e]
  rw [lintegral_const_mul _ (measurable_one.indicator m2), lintegral_indicator_one m2, exit_ray hθ hx hA hA0,
    ← lintegral_const_mul _ (measurable_dens_left θ (x t))]

lemma measurable_kill₂ (hθ : θ ∈ Ioo 0 π) (y : ℂ) (t : ℝ≥0) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun q : PathC × ℝ => (alive θ t).indicator (fun x => Φ x * dens θ q.2 (x t)) (stp t (y, q.1)) := by
  have m1 : Measurable fun q : PathC × ℝ => stp t (y, q.1) := (measurable_stp t).comp (measurable_const.prodMk measurable_fst)
  have e : (fun q : PathC × ℝ => (alive θ t).indicator (fun x => Φ x * dens θ q.2 (x t)) (stp t (y, q.1))) =
      fun q => (alive θ t).indicator Φ (stp t (y, q.1)) * dens θ q.2 (stp t (y, q.1) t) := by
    funext q
    by_cases h : stp t (y, q.1) ∈ alive θ t
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  rw [e]
  exact ((hΦ.indicator (measurableSet_alive hθ t)).comp m1).mul
    (measurable_dens_comp measurable_snd ((measurable_evalC t).comp m1))

lemma killedInt_swap (hθ : θ ∈ Ioo 0 π) (y : ℂ) (t : ℝ≥0) (A : Set ℝ) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    killedInt θ t y (fun x => ∫⁻ r in A, Φ x * dens θ r (x t)) = ∫⁻ r in A, killedInt θ t y fun x => Φ x * dens θ r (x t) := by
  simp only [killedInt_eq]
  rw [← lintegral_lintegral_swap (measurable_kill₂ hθ y t hΦ).aemeasurable]
  refine lintegral_congr fun w => ?_
  by_cases h : stp t (y, w) ∈ alive θ t
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, lintegral_zero]

/-- **Path up to age `t` and exit point**: the exit density is integrated against the killed motion. -/
theorem run_past (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ Lev.sector θ) (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0)
    {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, {q : Run | t < q.2 ∧ q ∈ endsIn θ A}.indicator (fun q => Φ (window (fun u => q.1 u) 0 t)) (exitRun θ y w) ∂wienerC =
      ∫⁻ r in A, killedInt θ t y fun x => Φ x * dens θ r (x t) := by
  rw [lintegral_congr_ae ((ae_exits hθ hy).mono fun w hw => run_split hθ hw t A Φ), lint_past hθ y t (measurable_pastEnd hθ t hA hΦ),
    S02CE.killedInt_congr t y fun x hx => pastEnd_lint hθ t hA hA0 Φ hx, killedInt_swap hθ y t A hΦ]

end MoT.S02CL
