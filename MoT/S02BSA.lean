import MoT.S02C10BA
import MoT.Pf.S02_C8b2b

/-!
# 2.C8b (e), part A: a window of the path and the exit point, in the sector

For a measure `n` on marks of the sector with the Markov property (`GapMarkov`) and the entrance densities `H f_t(y) dy`:
`window_exit`, the joint law of the window on the ages `[s,s+t]` and of the end point. The Markov property is used twice: at age `s + t`
it gives the exit law from the last position, at age `s` the killed motion on the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.Pf.S02_C8b2
open scoped NNReal ENNReal Real

namespace MoT.S02BS

open MoT.S02C10B (stp alive stp_eq killedInt_eq continuous_stp)

/-- The window as a composition. -/
def shf (s t : ℝ≥0) (x : C(ℝ≥0, ℂ)) : C(ℝ≥0, ℂ) := x.comp ⟨fun u => s + min u t, by fun_prop⟩

lemma window_eq_shf (s t : ℝ≥0) (x : C(ℝ≥0, ℂ)) : window (fun u => x u) s t = shf s t x := by
  have h : Continuous fun u : ℝ≥0 => x (s + min u t) := by fun_prop
  simp only [window, toC, dite_eq_left h]
  rfl

lemma measurable_shf (s t : ℝ≥0) : Measurable (shf s t) := (ContinuousMap.continuous_precomp _).measurable

lemma shf_apply (s t : ℝ≥0) (x : C(ℝ≥0, ℂ)) (u : ℝ≥0) : shf s t x u = x (s + min u t) := rfl

/-- To survive age `t` is to be in the sector at all ages up to `t`. -/
lemma lt_exitAge_iff {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} {w : C(ℝ≥0, ℂ)} (hw : exitTime (Lev.sector θ) (fun u => y + w u) < ⊤) (t : ℝ≥0) :
    t < exitAge θ y w ↔ stp t (y, w) ∈ alive θ t := by
  have hc : Continuous fun u => y + w u := by fun_prop
  have hv : ∀ u ≤ t, stp t (y, w) u = y + w u := fun u hu => by
    change y + w (min u t) = _
    rw [min_eq_left hu]
  constructor
  · intro h u hu
    rw [hv u hu.2]
    refine mem_of_lt_exitTime (γ := fun u => y + w u) ?_
    rw [← ENNReal.coe_toNNReal hw.ne]
    exact ENNReal.coe_lt_coe.2 (hu.2.trans_lt h)
  · intro h
    by_contra hle
    have h1 := h ⟨zero_le, not_lt.1 hle⟩
    rw [hv _ (not_lt.1 hle)] at h1
    exact exitPoint_not_mem (MoT.Pf.S02_C1.isOpen_sector hθ) hc hw.ne h1

/-- The path run to its exit, up to an age before the exit. -/
lemma shf_exitRun {θ : ℝ} {y : ℂ} {w : C(ℝ≥0, ℂ)} {t : ℝ≥0} (h : t < exitAge θ y w) : shf 0 t (exitRun θ y w).1 = stp t (y, w) := by
  ext u
  rw [shf_apply, exitRun_fst_apply, zero_add, min_eq_left ((min_le_right _ _).trans h.le)]
  rfl

variable {θ H : ℝ} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

/-- The mass which the exit law from `y` gives to `E`. -/
def exitTo (θ : ℝ) (E : Set ℂ) (y : ℂ) : ℝ≥0∞ := onSides θ (fun ξ => exitDens (π / θ) ξ y) E

lemma measurable_exitTo {E : Set ℂ} (hE : MeasurableSet E) : Measurable (exitTo θ E) := by
  have h := measurable_lintegral_exit (β := ℂ) (θ := θ) (p := π / θ) (Φ := fun q => E.indicator 1 q.2)
    ((measurable_one.indicator hE).comp measurable_snd) measurable_id
  have e : (fun v => ∫⁻ ξ, E.indicator 1 ξ ∂onSides θ (fun ξ => exitDens (π / θ) ξ v)) = exitTo θ E :=
    funext fun v => lintegral_indicator_one hE
  exact e ▸ h

lemma measurable_killedInt (hθ : θ ∈ Ioo 0 π) (t : ℝ≥0) {F : C(ℝ≥0, ℂ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun y => killedInt θ t y F := by
  simp only [killedInt_eq]
  exact ((hF.indicator (MoT.S02C10B.measurableSet_alive hθ t)).comp (continuous_stp t).measurable).lintegral_prod_right'

/-- The Markov property at age `s + t`: the end point given the window. -/
lemma exit_step (hθ : θ ∈ Ioo 0 π) (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ Lev.sector θ) (hmk : GapMarkov θ n) {s t : ℝ≥0}
    (hs : 0 < s) {Φ : C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) {E : Set ℂ} (hE : MeasurableSet E) :
    ∫⁻ q in {q | s + t < q.2}, Φ (shf s t q.1) * E.indicator 1 (q.1 q.2) ∂n =
      ∫⁻ q in {q | s + t < q.2}, Φ (shf s t q.1) * exitTo θ E (q.1 (s + t)) ∂n := by
  have hu : 0 < s + t := add_pos_of_pos_of_nonneg hs zero_le
  have h1E : Measurable (E.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hE
  have hw : ∀ q : C(ℝ≥0, ℂ) × ℝ≥0, shf s t (window (fun r => q.1 r) 0 (s + t)) = shf s t q.1 := fun q => by
    ext r
    rw [shf_apply, window_apply q.1 (add_le_add_right (min_le_right _ _) _)]; rfl
  have hm := hmk (s + t) hu (fun a => Φ (shf s t a.1) * E.indicator 1 (a.2.1 a.2.2))
    ((hΦ.comp ((measurable_shf s t).comp measurable_fst)).mul (h1E.comp (measurable_eval₂.comp measurable_snd)))
  simp only [hw, toC_shift_apply] at hm
  refine Eq.trans (setLIntegral_congr_fun (measurableSet_alive _) fun q hq => ?_) (hm.trans ?_)
  · rw [add_tsub_cancel_of_le (le_of_lt hq)]
  refine lintegral_congr_ae ((ae_restrict_iff' (measurableSet_alive _)).2 (hpath.mono fun q hq hqu => ?_))
  have hy : q.1 (s + t) ∈ Lev.sector θ := hq.2 _ ⟨hu, hqu⟩
  simp only [exitRun_end]
  have hme := measurable_exitPoint_right (MoT.Pf.S02_C1.isOpen_sector hθ) (q.1 (s + t))
  refine (lintegral_const_mul _ (h1E.comp hme)).trans (congrArg _ ?_)
  rw [exitTo, ← exit_wiener hθ hy, ← lintegral_indicator_one hE, lintegral_map h1E hme]
  rfl

/-- The Markov property at age `s`: the window is the killed motion from the position at age `s`. -/
lemma window_step (hθ : θ ∈ Ioo 0 π) (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ Lev.sector θ) (hmk : GapMarkov θ n)
    {s t : ℝ≥0} (hs : 0 < s) {F : C(ℝ≥0, ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q in {q | s + t < q.2}, F (shf s t q.1) ∂n = ∫⁻ y, killedInt θ t y F ∂ageMeas n s := by
  have hS : MeasurableSet {a : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) | t < a.2.2} :=
    measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)
  have hm := hmk s hs ({a : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) | t < a.2.2}.indicator fun a => F (shf 0 t a.2.1))
    ((hF.comp ((measurable_shf 0 t).comp (measurable_fst.comp measurable_snd))).indicator hS)
  have hsub : {q : C(ℝ≥0, ℂ) × ℝ≥0 | s + t < q.2} ⊆ {q | s < q.2} := fun q hq =>
    lt_of_le_of_lt (le_self_add : s ≤ s + t) hq
  have e1 : ∀ q : C(ℝ≥0, ℂ) × ℝ≥0, shf 0 t (toC fun r => q.1 (s + r)) = shf s t q.1 := fun q => by
    ext r
    rw [shf_apply, toC_shift_apply, zero_add]; rfl
  have e2 : (fun q : C(ℝ≥0, ℂ) × ℝ≥0 => {a : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) | t < a.2.2}.indicator (fun a => F (shf 0 t a.2.1))
      (window (fun r => q.1 r) 0 s, (toC fun r => q.1 (s + r), q.2 - s))) =
      {q | s + t < q.2}.indicator fun q => F (shf s t q.1) := by
    funext q
    simp only [indicator_apply, mem_ofPred_eq, lt_tsub_iff_left, e1]
  rw [e2, setLIntegral_indicator (measurableSet_alive _), inter_eq_self_of_subset_left hsub] at hm
  rw [hm, ageMeas, lintegral_map (measurable_killedInt hθ t hF) (measurable_eval_fst s)]
  refine lintegral_congr_ae ((ae_restrict_iff' (measurableSet_alive _)).2 (hpath.mono fun q hq hqu => ?_))
  have hy : q.1 s ∈ Lev.sector θ := hq.2 _ ⟨hs, hqu⟩
  dsimp only
  rw [killedInt_eq]
  refine lintegral_congr_ae ((ae_exit_wiener hθ hy).mono fun w hw => ?_)
  have hi := lt_exitAge_iff hθ hw t
  dsimp only
  by_cases h : t < exitAge θ (q.1 s) w
  · refine (indicator_of_mem (by exact h) _).trans (Eq.trans ?_ (indicator_of_mem (hi.1 h) F).symm)
    exact congrArg F (shf_exitRun h)
  · exact (indicator_of_notMem (by exact h) _).trans (indicator_of_notMem (fun h' => h (hi.2 h')) F).symm

/-- **Window and end point.** -/
theorem window_exit (hθ : θ ∈ Ioo 0 π) (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ Lev.sector θ) (hmk : GapMarkov θ n) (hH : 0 ≤ H)
    {s t : ℝ≥0} (hs : 0 < s)
    (hent : ageMeas n s = (volume.restrict (Lev.sector θ)).withDensity fun y => ENNReal.ofReal (H * entrance (π / θ) s y))
    {Φ : C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) {E : Set ℂ} (hE : MeasurableSet E) :
    ∫⁻ q in {q | s + t < q.2}, Φ (shf s t q.1) * E.indicator 1 (q.1 q.2) ∂n =
      ENNReal.ofReal H * ∫⁻ z, Φ z * exitTo θ E (z t) ∂MoT.S02C10B.pathM θ s t := by
  have hF : Measurable fun z : C(ℝ≥0, ℂ) => Φ z * exitTo θ E (z t) :=
    hΦ.mul ((measurable_exitTo hE).comp (MoT.S02C10B.measurable_eval t))
  have h1 := window_step hθ hpath hmk (t := t) hs hF
  simp only [shf_apply, min_self] at h1
  have hd : Measurable fun y => ENNReal.ofReal (H * entrance (π / θ) s y) :=
    ((MoT.Pf.S02_C3.measurable_entrance _ _).const_mul H).ennreal_ofReal
  have hk := measurable_killedInt hθ t hF
  rw [exit_step hθ hpath hmk hs hΦ hE, h1, hent, lintegral_withDensity_eq_lintegral_mul _ hd hk, ← MoT.S02C10B.lintegral_pathM hθ s t hF,
    ← lintegral_const_mul _ (by exact (MoT.S02C10B.measurable_ent _ _).mul hk)]
  refine lintegral_congr fun y => ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul hH, mul_assoc]

end MoT.S02BS
