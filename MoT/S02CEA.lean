import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.S02C9F

/-!
# 2.coneExc, part A: uniqueness of the cone excursion law

Text 04-cone 298-300. The events `{s + t < ζ, window on [s,s+t] ∈ B}`, `0 < s`, are stable under intersection (two windows are parts of
one longer window), the density clause gives them the same mass, and the path until `ζ` and `ζ` itself are measurable for the σ-algebra
which they generate, because `whiten` is injective. With `start` and `stop` this is the whole mark, up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.S02CE

lemma toC_apply {E : Type*} [TopologicalSpace E] [Zero E] {f : ℝ≥0 → E} (h : Continuous f) (t : ℝ≥0) : toC f t = f t := by
  rw [toC, dite_eq_left h]; rfl

lemma window_apply {E : Type*} [TopologicalSpace E] [Zero E] {x : ℝ≥0 → E} (h : Continuous x) (s t u : ℝ≥0) :
    window x s t u = x (s + min u t) := toC_apply (f := fun u => x (s + min u t)) (by fun_prop) u

/-- The window of the whitened path of a mark. -/
def win (σ ρ : ℝ) (s t : ℝ≥0) (q : Mk) : C(ℝ≥0, ℂ) := window (fun u => whiten σ ρ (q.1 u)) s t

lemma win_apply (σ ρ : ℝ) (s t : ℝ≥0) (q : Mk) (u : ℝ≥0) : win σ ρ s t q u = whiten σ ρ (q.1 (s + min u t)) :=
  window_apply (x := fun u => whiten σ ρ (q.1 u)) ((continuous_whiten σ ρ).comp q.1.continuous) s t u

lemma measurable_win (σ ρ : ℝ) (s t : ℝ≥0) : Measurable (win σ ρ s t) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  simp only [win_apply]
  exact ((continuous_whiten σ ρ).comp (show Continuous fun q : Mk => q.1 (s + min u t) by fun_prop)).measurable

lemma measurable_window (s t : ℝ≥0) : Measurable fun x : C(ℝ≥0, ℂ) => window x s t := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  simp only [window_apply (ContinuousMap.continuous _)]
  exact ContinuousMap.measurable_eval _

/-- A window is a part of a longer window. -/
lemma win_sub (σ ρ : ℝ) {a T s t : ℝ≥0} (h1 : a ≤ s) (h2 : s + t ≤ a + T) (q : Mk) :
    window (win σ ρ a T q) (s - a) t = win σ ρ s t q := by
  ext u
  rw [window_apply (ContinuousMap.continuous _), win_apply, win_apply]
  have h3 : s - a + min u t ≤ T := by
    rw [← add_le_add_iff_left a, ← add_assoc, add_tsub_cancel_of_le h1]
    exact (add_le_add le_rfl (min_le_right _ _)).trans h2
  rw [min_eq_left h3, ← add_assoc, add_tsub_cancel_of_le h1]

/-- The test events. -/
def Ev (σ ρ : ℝ) (s t : ℝ≥0) (B : Set C(ℝ≥0, ℂ)) : Set Mk := {q | s + t < q.2 ∧ win σ ρ s t q ∈ B}

lemma measurableSet_Ev (σ ρ : ℝ) (s t : ℝ≥0) {B : Set C(ℝ≥0, ℂ)} (hB : MeasurableSet B) : MeasurableSet (Ev σ ρ s t B) :=
  (measurableSet_lt measurable_const measurable_snd).inter (measurable_win σ ρ s t hB)

/-- The class of the test events. -/
def Tests (σ ρ : ℝ) : Set (Set Mk) := {A | ∃ (s t : ℝ≥0) (B : Set C(ℝ≥0, ℂ)), 0 < s ∧ MeasurableSet B ∧ A = Ev σ ρ s t B}

lemma isPiSystem_tests (σ ρ : ℝ) : IsPiSystem (Tests σ ρ) := by
  rintro _ ⟨s, t, B, hs, hB, rfl⟩ _ ⟨s', t', B', hs', hB', rfl⟩ -
  set a := min s s' with ha
  set b := max (s + t) (s' + t') with hb
  have hab : a + (b - a) = b := add_tsub_cancel_of_le ((min_le_left _ _).trans (le_self_add.trans (le_max_left _ _)))
  refine ⟨a, b - a, (fun x => window x (s - a) t) ⁻¹' B ∩ (fun x => window x (s' - a) t') ⁻¹' B', lt_min hs hs',
    (measurable_window _ _ hB).inter (measurable_window _ _ hB'), ?_⟩
  ext q
  have e1 := win_sub σ ρ (min_le_left s s') (hab.symm ▸ le_max_left _ _ : s + t ≤ a + (b - a)) q
  have e2 := win_sub σ ρ (min_le_right s s') (hab.symm ▸ le_max_right _ _ : s' + t' ≤ a + (b - a)) q
  have e3 : a + (b - a) < q.2 ↔ s + t < q.2 ∧ s' + t' < q.2 := by rw [hab, hb, max_lt_iff]
  show (s + t < q.2 ∧ win σ ρ s t q ∈ B) ∧ s' + t' < q.2 ∧ win σ ρ s' t' q ∈ B' ↔
    a + (b - a) < q.2 ∧ window (win σ ρ a (b - a) q) (s - a) t ∈ B ∧ window (win σ ρ a (b - a) q) (s' - a) t' ∈ B'
  rw [e1, e2, e3]
  tauto

lemma measure_Ev {σ ρ : ℝ} {w : ℝ × ℝ} {μ ν : Measure Mk} (hμ : IsConeExc σ ρ w μ) (hν : IsConeExc σ ρ w ν) {A : Set Mk}
    (hA : A ∈ Tests σ ρ) : μ A = ν A := by
  obtain ⟨s, t, B, hs, hB, rfl⟩ := hA
  have key : ∀ κ : Measure Mk, κ (Ev σ ρ s t B) = ∫⁻ q, {q : Mk | s + t < q.2}.indicator
      (fun q => (B.indicator 1 : C(ℝ≥0, ℂ) → ℝ≥0∞) (window (fun u => whiten σ ρ (q.1 u)) s t)) q ∂κ := fun κ => by
    rw [← lintegral_indicator_one (measurableSet_Ev σ ρ s t hB)]
    refine lintegral_congr fun q => ?_
    by_cases h1 : s + t < q.2 <;> by_cases h2 : window (fun u => whiten σ ρ (q.1 u)) s t ∈ B <;>
      simp [indicator, Ev, win, h1, h2]
  rw [key, key, hμ.markov s t hs _ (measurable_one.indicator hB), hν.markov s t hs _ (measurable_one.indicator hB)]

/-- The path until the lifetime, with the known values before and after, is measurable for every σ-algebra which contains the tests. -/
lemma measurable_rebuild {X : Type*} [MeasurableSpace X] (x : X → ℝ≥0 → ℝ × ℝ) (z : X → ℝ≥0) (w : ℝ × ℝ)
    (h1 : ∀ a, 0 < a → MeasurableSet {q | a < z q})
    (h2 : ∀ u, 0 < u → ∀ B : Set (ℝ × ℝ), MeasurableSet B → MeasurableSet {q | u < z q ∧ x q u ∈ B}) :
    Measurable fun q => ((fun u => if u = 0 then 0 else if u < z q then x q u else w : ℝ≥0 → ℝ × ℝ), z q) := by
  refine (measurable_pi_iff.2 fun u => ?_).prodMk (measurable_of_Ioi fun a => ?_)
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hu0 := pos_iff_ne_zero.2 hu
      simp only [hu, ite_false]
      intro B hB
      have e : (fun q => if u < z q then x q u else w) ⁻¹' B = {q | u < z q ∧ x q u ∈ B} ∪ ({q | u < z q}ᶜ ∩ {_q | w ∈ B}) := by
        ext q
        by_cases h : u < z q <;> simp [h]
      rw [e]
      exact (h2 u hu0 B hB).union ((h1 u hu0).compl.inter (MeasurableSet.const _))
  · rcases eq_or_ne a 0 with rfl | ha
    · have e : z ⁻¹' Ioi 0 = ⋃ n : ℕ, {q | (1 / ((n : ℝ≥0) + 1)) < z q} := by
        ext q
        simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
        exact ⟨fun h => exists_nat_one_div_lt h, fun ⟨n, h⟩ => (zero_le (a := (1 / ((n : ℝ≥0) + 1)))).trans_lt h⟩
      rw [e]
      exact .iUnion fun n => h1 _ (by positivity)
    · exact h1 a (pos_iff_ne_zero.2 ha)

/-- The σ-algebra of the continuous paths is generated by the values. -/
lemma measurableSpace_paths (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [RegularSpace E] : (inferInstance : MeasurableSpace C(ℝ≥0, E)) =
      MeasurableSpace.comap (fun (x : C(ℝ≥0, E)) (t : ℝ≥0) => x t) MeasurableSpace.pi := by
  have h := ContinuousMap.borel_eq_iSup_comap_eval (X := ℝ≥0) (Y := E)
  rw [← BorelSpace.measurable_eq (α := E)] at h
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact h

/-- Every event of the marks is an event of the values of the path and of the lifetime. -/
lemma exists_values {A : Set Mk} (hA : MeasurableSet A) :
    ∃ D : Set ((ℝ≥0 → ℝ × ℝ) × ℝ≥0), MeasurableSet D ∧ (fun q : Mk => ((fun u => q.1 u), q.2)) ⁻¹' D = A := by
  have hι : (Prod.instMeasurableSpace : MeasurableSpace Mk) =
      MeasurableSpace.comap (fun q : Mk => ((fun u => q.1 u : ℝ≥0 → ℝ × ℝ), q.2)) Prod.instMeasurableSpace := by
    have h := measurableSpace_paths (ℝ × ℝ)
    unfold Prod.instMeasurableSpace MeasurableSpace.prod
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    refine congrArg₂ _ ?_ rfl
    exact (congrArg (MeasurableSpace.comap Prod.fst) h).trans MeasurableSpace.comap_comp
  rw [hι] at hA
  exact hA

/-- The σ-algebra of the tests. -/
@[reducible] def gen (σ ρ : ℝ) : MeasurableSpace Mk := MeasurableSpace.generateFrom (Tests σ ρ)

lemma gen_le (σ ρ : ℝ) : gen σ ρ ≤ Prod.instMeasurableSpace :=
  MeasurableSpace.generateFrom_le fun _ ⟨s, t, _, _, hB, e⟩ => e ▸ measurableSet_Ev σ ρ s t hB

lemma eq_on_gen {σ ρ : ℝ} {w : ℝ × ℝ} {μ ν : Measure Mk} (hμ : IsConeExc σ ρ w μ) (hν : IsConeExc σ ρ w ν) {A : Set Mk}
    (hA : MeasurableSet[gen σ ρ] A) : μ A = ν A := by
  have := hμ.prob
  have := hν.prob
  have hle := gen_le σ ρ
  have h : μ.trim hle = ν.trim hle := by
    refine @ext_of_generate_finite Mk (gen σ ρ) _ _ (Tests σ ρ) rfl (isPiSystem_tests σ ρ) (isFiniteMeasure_trim hle) (fun A hA => ?_) ?_
    · rw [trim_measurableSet_eq hle (MeasurableSpace.measurableSet_generateFrom hA),
        trim_measurableSet_eq hle (MeasurableSpace.measurableSet_generateFrom hA)]
      exact measure_Ev hμ hν hA
    · rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (gen σ ρ)), trim_measurableSet_eq hle (@MeasurableSet.univ _ (gen σ ρ)),
        measure_univ, measure_univ]
  rw [← trim_measurableSet_eq hle hA, ← trim_measurableSet_eq hle hA, h]

/-- **2.coneExc, uniqueness** (`S02CE.coneExc`): there is at most one cone excursion law to a given point. -/
theorem coneExc_unique {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} {μ ν : Measure Mk}
    (hμ : IsConeExc σ ρ w μ) (hν : IsConeExc σ ρ w ν) : μ = ν := by
  have hT : ∀ A, A ∈ Tests σ ρ → MeasurableSet[gen σ ρ] A := fun A hA => MeasurableSpace.measurableSet_generateFrom hA
  let T : Mk → (ℝ≥0 → ℝ × ℝ) × ℝ≥0 := fun q => ((fun u => if u = 0 then 0 else if u < q.2 then q.1 u else w), q.2)
  have hTm : Measurable[gen σ ρ] T := by
    refine @measurable_rebuild Mk (gen σ ρ) (fun q u => q.1 u) (fun q => q.2) w (fun a ha => hT _ ?_) fun u hu B hB => hT _ ?_
    · refine ⟨a / 2, a / 2, univ, half_pos ha, .univ, ?_⟩
      ext q
      simp [Ev, add_halves]
    · refine ⟨u, 0, (fun x => unwhiten σ ρ (x 0)) ⁻¹' B, hu,
        ((measurable_unwhiten σ ρ).comp (ContinuousMap.measurable_eval 0)) hB, ?_⟩
      ext q
      simp [Ev, win_apply, unwhiten_whiten hσ hρ]
  have h1 : ∀ {κ : Measure Mk}, IsConeExc σ ρ w κ → ∀ D : Set ((ℝ≥0 → ℝ × ℝ) × ℝ≥0),
      κ ((fun q : Mk => ((fun u => q.1 u), q.2)) ⁻¹' D) = κ (T ⁻¹' D) := fun h D => by
    refine measure_congr ?_
    filter_upwards [h.start, h.stop] with q h0 h1
    have e : ((fun u => q.1 u), q.2) = T q := by
      refine Prod.ext (funext fun u => ?_) rfl
      show q.1 u = if u = 0 then 0 else if u < q.2 then q.1 u else w
      split_ifs with h2 h3
      · rw [h2, h0]
      · rfl
      · exact h1 u (not_lt.1 h3)
    exact congrArg D.Mem e
  refine Measure.ext fun A hA => ?_
  obtain ⟨D, hD, rfl⟩ := exists_values hA
  rw [h1 hμ, h1 hν]
  exact eq_on_gen hμ hν (hTm hD)

end MoT.S02CE
