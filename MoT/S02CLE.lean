import MoT.S26TR16A
import MoT.S02CLB
import MoT.S24J
import MoT.S24N5AG

/-!
# 2.coneLim, part E: runs started from the entrance density

`freeM θ s`: the position at age `s` has the entrance density `f_s`, then the motion runs to its exit. `free_shift`: seen from age `d` on, this is
`freeM θ (s+d)`. `free_window`: path on an age interval and exit point. `nuS θ s`: the runs which end on the ray at a distance in `(1,2)`,
completed by the dead mark to a probability measure; these laws are consistent (`nuS_shift`), and the dead mark disappears for `s → 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

variable {θ : ℝ}

/-- The entrance density as a function with values in `[0,∞]`. -/
abbrev fe (θ : ℝ) (s : ℝ≥0) (y : ℂ) : ℝ≥0∞ := ENNReal.ofReal (entrance (π / θ) s y)

lemma measurable_fe (θ : ℝ) (s : ℝ≥0) : Measurable (fe θ s) := measurable_ent _ _

/-- The runs started at age `s` with the entrance density. -/
def freeM (θ : ℝ) (s : ℝ≥0) : Measure Run :=
  (((volume.restrict (Lev.sector θ)).withDensity (fe θ s)).prod wienerC).map fun q => exitRun θ q.1 q.2

lemma isFinite_free (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) : IsFiniteMeasure (freeM θ s) := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_entrance hθ (NNReal.coe_pos.2 hs)).2
  unfold freeM
  infer_instance

lemma lint_free (hθ : θ ∈ Ioo 0 π) (s : ℝ≥0) {F : Run → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂freeM θ s = ∫⁻ y in Lev.sector θ, fe θ s y * ∫⁻ w, F (exitRun θ y w) ∂wienerC := by
  have h := hF.comp (measurable_exitRun hθ)
  rw [freeM, lintegral_map hF (measurable_exitRun hθ)]
  refine (lintegral_prod _ h.aemeasurable).trans ?_
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_fe θ s) h.lintegral_prod_right'

/-- A property of all runs which leave the sector. -/
lemma ae_free (hθ : θ ∈ Ioo 0 π) (s : ℝ≥0) {p : Run → Prop} (hp : MeasurableSet {q | p q})
    (h : ∀ y ∈ Lev.sector θ, ∀ w, Exits θ y w → p (exitRun θ y w)) : ∀ᵐ q ∂freeM θ s, p q := by
  have h0 : freeM θ s {q | p q}ᶜ = 0 := by
    rw [← lintegral_indicator_one hp.compl, lint_free hθ s (measurable_one.indicator hp.compl)]
    refine (setLIntegral_congr_fun (isOpen_sec hθ).measurableSet fun y hy => ?_).trans lintegral_zero
    have : ∫⁻ w, ({q | p q}ᶜ).indicator (1 : Run → ℝ≥0∞) (exitRun θ y w) ∂wienerC = 0 := by
      refine (lintegral_congr_ae ((ae_exits hθ hy).mono fun w hw => ?_)).trans lintegral_zero
      exact indicator_of_notMem (notMem_compl_iff.2 (h y hy w hw)) _
    simp only [this, mul_zero]
  exact h0

/-- **Seen from age `d` on**, the runs from age `s` are those from age `s + d`. -/
theorem free_shift (hθ : θ ∈ Ioo 0 π) {s d : ℝ≥0} (hs : 0 < s) (hd : 0 < d) {F : Run → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, {q : Run | d < q.2}.indicator (fun q => F (shiftRun d q)) q ∂freeM θ s = ∫⁻ q, F q ∂freeM θ (s + d) := by
  have hg : Measurable fun z => ∫⁻ w', F (exitRun θ z w') ∂wienerC := (hF.comp (measurable_exitRun hθ)).lintegral_prod_right'
  have hG : Measurable fun q : PathC × PathC => F (exitRun θ (q.1 d) q.2) :=
    hF.comp ((measurable_exitRun hθ).comp (((measurable_evalC d).comp measurable_fst).prodMk measurable_snd))
  refine (lint_free hθ s ((hF.comp (measurable_shiftRun d)).indicator (measurableSet_long d))).trans ?_
  rw [lint_free hθ (s + d) hF, ← end_dens hθ hs hd hg]
  refine setLIntegral_congr_fun (isOpen_sec hθ).measurableSet fun y hy => congrArg _ ?_
  change _ = killedInt θ d y fun x => ∫⁻ w', (fun q : PathC × PathC => F (exitRun θ (q.1 d) q.2)) (x, w') ∂wienerC
  rw [← lint_past hθ y d hG]
  refine lintegral_congr_ae ((ae_exits hθ hy).mono fun w hw => ?_)
  by_cases h : stp d (y, w) ∈ alive θ d
  · have h1 : exitRun θ y w ∈ {q : Run | d < q.2} := (lt_exitAge_iff hθ hw d).2 h
    simp only [indicator_of_mem h1, indicator_of_mem h, Pi.one_apply, one_mul, Function.comp_apply, (run_shift hθ hw h).2]
  · have h1 : exitRun θ y w ∉ {q : Run | d < q.2} := fun h1 => h ((lt_exitAge_iff hθ hw d).1 h1)
    simp only [indicator_of_notMem h1, indicator_of_notMem h, zero_mul]

/-- The right side of the Markov clause for the end point at distance `r`, without the factor `1/j`. -/
def cl (θ : ℝ) (s t : ℝ≥0) (Φ : PathC → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Lev.sector θ, fe θ s y * killedInt θ t y fun x => Φ x * dens θ r (x t)

/-- Path on an age interval and exit point. -/
theorem free_window (hθ : θ ∈ Ioo 0 π) (s t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) {Φ : PathC → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ q, {q : Run | t < q.2 ∧ q ∈ endsIn θ A}.indicator (fun q => Φ (window (fun u => q.1 u) 0 t)) q ∂freeM θ s =
      ∫⁻ r in A, cl θ s t Φ r := by
  have hm : MeasurableSet {q : Run | t < q.2 ∧ q ∈ endsIn θ A} := (measurableSet_long t).inter (measurableSet_endsIn θ hA)
  refine (lint_free hθ s ((hΦ.comp (measurable_window t)).indicator hm)).trans ?_
  have hk : Measurable fun q : ℂ × ℝ => killedInt θ t q.1 fun x => Φ x * dens θ q.2 (x t) := by
    simp only [killedInt_eq]
    have m1 : Measurable fun q : (ℂ × ℝ) × PathC => stp t (q.1.1, q.2) := (measurable_stp t).comp (measurable_fst.fst.prodMk measurable_snd)
    have e : (fun q : (ℂ × ℝ) × PathC => (alive θ t).indicator (fun x => Φ x * dens θ q.1.2 (x t)) (stp t (q.1.1, q.2))) =
        fun q => (alive θ t).indicator Φ (stp t (q.1.1, q.2)) * dens θ q.1.2 (stp t (q.1.1, q.2) t) := by
      funext q
      by_cases h : stp t (q.1.1, q.2) ∈ alive θ t
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    have m2 : Measurable fun q : (ℂ × ℝ) × PathC => (alive θ t).indicator (fun x => Φ x * dens θ q.1.2 (x t)) (stp t (q.1.1, q.2)) := by
      rw [e]
      exact ((hΦ.indicator (measurableSet_alive hθ t)).comp m1).mul (measurable_dens_comp measurable_fst.snd ((measurable_evalC t).comp m1))
    exact m2.lintegral_prod_right'
  have e1 : ∀ y ∈ Lev.sector θ, fe θ s y * ∫⁻ w, {q : Run | t < q.2 ∧ q ∈ endsIn θ A}.indicator
      (fun q => Φ (window (fun u => q.1 u) 0 t)) (exitRun θ y w) ∂wienerC =
        ∫⁻ r in A, fe θ s y * killedInt θ t y fun x => Φ x * dens θ r (x t) := fun y hy => by
    rw [run_past hθ hy t hA hA0 hΦ]
    exact (lintegral_const_mul _ (hk.comp measurable_prodMk_left)).symm
  refine (setLIntegral_congr_fun (isOpen_sec hθ).measurableSet e1).trans ?_
  exact lintegral_lintegral_swap (((measurable_fe θ s).comp measurable_fst).mul hk).aemeasurable

/-! ## Masses -/

/-- `j(r)`. -/
def jv (θ r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exitVertex (π / θ) r)

lemma jv_pos (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) : 0 < exitVertex (π / θ) r := by
  have := Pf.S02_C1.expo_pos hθ
  unfold exitVertex
  positivity

lemma measurable_jv (θ : ℝ) : Measurable (jv θ) := by unfold jv exitVertex; fun_prop

/-- The probability to live longer than `s`. -/
def tail (θ : ℝ) (s : ℝ≥0) (r : ℝ) : ℝ≥0∞ := ∫⁻ u in Ioi (s : ℝ), ENNReal.ofReal (Sk24.lifeDens (π / θ) r u)

lemma lint_ent_dens (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Lev.sector θ, fe θ s y * dens θ r y = jv θ r * tail θ s r := by
  have hj := jv_pos hθ hr
  have h := S24J.sector_integral hθ hr (NNReal.coe_pos.2 hs)
  rw [tail, ← h, jv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hj.le, mul_div_cancel₀ _ hj.ne', dens_eq]
  rfl

lemma cl_one (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) {r : ℝ} (hr : 0 < r) : cl θ s 0 (fun _ => 1) r = jv θ r * tail θ s r := by
  rw [← lint_ent_dens hθ hs hr, cl]
  refine setLIntegral_congr_fun (isOpen_sec hθ).measurableSet fun y hy => ?_
  simp only [one_mul]
  rw [S24J.killedInt_zero hy (dens θ r)]

lemma tail_zero (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) : tail θ 0 r = 1 := by
  have hp := Pf.S02_C1.expo_pos hθ
  have h := S26TR16.life_mass hp hr
  have hi : IntegrableOn (fun t => Sk24.lifeDens (π / θ) r t) (Ioi 0) := Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero)
  rw [tail, NNReal.coe_zero, ← ofReal_integral_eq_lintegral_ofReal hi, h, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using S26TR16.dens_nonneg hp hr ht

lemma tail_le (hθ : θ ∈ Ioo 0 π) (s : ℝ≥0) {r : ℝ} (hr : 0 < r) : tail θ s r ≤ 1 := by
  rw [← tail_zero hθ hr]
  exact lintegral_mono_set (Ioi_subset_Ioi s.2)

/-- The distances of the end points which are used. -/
abbrev II : Set ℝ := Ioo 1 2

lemma II_pos : II ⊆ Ioi 0 := fun _ hr => one_pos.trans hr.1

/-- The mass `∫ j(r) dr` of the end points in `(1,2)`. -/
def mass (θ : ℝ) : ℝ≥0∞ := ∫⁻ r in II, jv θ r

lemma mass_pos (hθ : θ ∈ Ioo 0 π) : mass θ ≠ 0 := by
  intro h
  rw [mass, lintegral_eq_zero_iff (measurable_jv θ)] at h
  have h1 : ∀ᵐ r ∂volume.restrict II, False := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with r hr hrI
    exact (ENNReal.ofReal_pos.2 (jv_pos hθ (II_pos hrI))).ne' hr
  have h2 : volume II = 0 := by simpa using ae_iff.1 h1
  rw [Real.volume_Ioo] at h2
  norm_num at h2

lemma mass_ne_top (hθ : θ ∈ Ioo 0 π) : mass θ ≠ ⊤ := by
  have hp := Pf.S02_C1.expo_pos hθ
  have h1 : ∀ r ∈ II, jv θ r ≤ ENNReal.ofReal (π / θ / π) := fun r hr => by
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos hr.1.le (by linarith)
  refine ((setLIntegral_mono' measurableSet_Ioo h1).trans_lt ?_).ne
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The runs which end on the ray at a distance in `A`. -/
def good (θ : ℝ) (A : Set ℝ) : Set Run := {q | 0 < q.2 ∧ q ∈ endsIn θ A}

lemma measurableSet_good (θ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (good θ A) :=
  (measurableSet_long 0).inter (measurableSet_endsIn θ hA)

lemma free_good (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) :
    freeM θ s (good θ A) = ∫⁻ r in A, jv θ r * tail θ s r := by
  rw [← lintegral_indicator_one (measurableSet_good θ hA)]
  refine (free_window hθ s 0 hA hA0 (Φ := fun _ => 1) measurable_const).trans ?_
  exact setLIntegral_congr_fun hA fun r hr => cl_one hθ hs (hA0 hr)

lemma dead_notMem (θ : ℝ) (A : Set ℝ) : dead ∉ good θ A := fun h => lt_irrefl _ h.1

lemma shift_good (d : ℝ≥0) (A : Set ℝ) (q : Run) : shiftRun d q ∈ good θ A ↔ d < q.2 ∧ q ∈ endsIn θ A := by
  by_cases h : d < q.2
  · have h1 := fin_shiftRun h
    have h2 : (shiftRun d q).2 = q.2 - d := by simp only [shiftRun, ite_eq_left h]
    simp only [good, endsIn, mem_ofPred_eq, mem_preimage, h1, h2, h, true_and, tsub_pos_of_lt h]
  · have h1 : shiftRun d q = dead := by simp only [shiftRun, ite_eq_right h]
    rw [h1]
    exact iff_of_false (dead_notMem θ A) fun hc => h hc.1

/-- The law of the runs from age `s`, completed by the dead mark. -/
def nuS (θ : ℝ) (s : ℝ≥0) : Measure Run :=
  (mass θ)⁻¹ • ((freeM θ s).restrict (good θ II) + (mass θ - freeM θ s (good θ II)) • Measure.dirac dead)

lemma free_le (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) : freeM θ s (good θ II) ≤ mass θ := by
  rw [free_good hθ hs measurableSet_Ioo II_pos, mass]
  exact setLIntegral_mono' measurableSet_Ioo fun r hr => mul_le_of_le_one_right' (tail_le hθ s (II_pos hr))

lemma prob_nuS (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) : IsProbabilityMeasure (nuS θ s) := by
  constructor
  rw [nuS, Measure.smul_apply, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply_univ, measure_univ, smul_eq_mul, smul_eq_mul,
    mul_one, add_tsub_cancel_of_le (free_le hθ hs), ENNReal.inv_mul_cancel (mass_pos hθ) (mass_ne_top hθ)]

/-- Integrals of functions which vanish at the dead mark. -/
lemma lint_nuS (θ : ℝ) (s : ℝ≥0) {F : Run → ℝ≥0∞} (hF : Measurable F) (h0 : F dead = 0) :
    ∫⁻ q, F q ∂nuS θ s = (mass θ)⁻¹ * ∫⁻ q in good θ II, F q ∂freeM θ s := by
  rw [nuS, lintegral_smul_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hF, h0, smul_zero, add_zero]
  rfl

/-- **Consistency.** -/
theorem nuS_shift (hθ : θ ∈ Ioo 0 π) {s d : ℝ≥0} (hs : 0 < s) (hd : 0 < d) : (nuS θ s).map (shiftRun d) = nuS θ (s + d) := by
  have p1 := prob_nuS hθ hs
  have p2 := prob_nuS hθ (hs.trans_le (le_add_right le_rfl) : 0 < s + d)
  have hS := measurable_shiftRun d
  have p3 : IsProbabilityMeasure ((nuS θ s).map (shiftRun d)) := ⟨by rw [Measure.map_apply hS MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have key : ∀ B : Set Run, MeasurableSet B → dead ∉ B → (nuS θ s).map (shiftRun d) B = nuS θ (s + d) B := fun B hB hd0 => by
    have hG := measurableSet_good θ (measurableSet_Ioo : MeasurableSet II)
    have m1 : Measurable (B.indicator (1 : Run → ℝ≥0∞)) := measurable_one.indicator hB
    rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB, lintegral_map m1 hS,
      lint_nuS θ s (F := fun q => B.indicator 1 (shiftRun d q)) (m1.comp hS) (by rw [shiftRun_dead, indicator_of_notMem hd0]),
      lint_nuS θ (s + d) m1 (indicator_of_notMem hd0 _), ← lintegral_indicator hG, ← lintegral_indicator hG,
      ← free_shift hθ hs hd (m1.indicator hG)]
    refine congrArg _ (lintegral_congr fun q => ?_)
    by_cases h : d < q.2
    · by_cases h1 : q ∈ endsIn θ II
      · have g1 : q ∈ good θ II := ⟨zero_le.trans_lt h, h1⟩
        rw [indicator_of_mem g1, indicator_of_mem (show q ∈ {q : Run | d < q.2} from h),
          indicator_of_mem ((shift_good d II q).2 ⟨h, h1⟩)]
      · rw [indicator_of_notMem (fun g => h1 g.2), indicator_of_mem (show q ∈ {q : Run | d < q.2} from h),
          indicator_of_notMem fun g => h1 ((shift_good d II q).1 g).2]
    · rw [indicator_of_notMem (show q ∉ {q : Run | d < q.2} from h)]
      by_cases h1 : q ∈ good θ II
      · rw [indicator_of_mem h1, shiftRun, ite_eq_right h, indicator_of_notMem hd0]
      · rw [indicator_of_notMem h1]
  ext B hB
  by_cases hd0 : dead ∈ B
  · have h1 := key Bᶜ hB.compl fun h => h hd0
    rw [prob_compl_eq_one_sub hB, prob_compl_eq_one_sub hB] at h1
    have := congrArg (fun x => 1 - x) h1
    simpa only [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] using this
  · exact key B hB hd0

end MoT.S02CL
