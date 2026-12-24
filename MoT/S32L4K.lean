import MoT.Pf.S27_F3j
import MoT.S32L1A
import MoT.S32L4E

/-!
# 32.L4, part K: from `Y` to a process all of whose paths are good

On a null set, which belongs to every `𝓕 t`, the path is replaced by `t ↦ t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

theorem good_id : Good fun t : ℝ≥0 => (t : ℝ) where
  cad := NNReal.continuous_coe.isCadlag
  nice := ⟨fun _ => NNReal.continuous_coe.continuousWithinAt, NNReal.continuous_coe.lowerSemicontinuous⟩
  zero := rfl
  unb c := ⟨c.toNNReal + 1, by push_cast; linarith [Real.le_coe_toNNReal c]⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

theorem ae_good (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) : ∀ᵐ ω ∂P, Good (path Y ω) := by
  filter_upwards [ae_nice hp hY, hY.cadlag, hY.zero, MoT.Pf.S27_F3.f3_unbounded hp hY] with ω h1 h2 h3 h4
  refine ⟨?_, h1, neg_eq_zero.1 h3, fun c => ?_⟩
  · have h5 := h2.continuous_comp continuous_neg
    rwa [show Neg.neg ∘ path (fun t ω => -Y t ω) ω = path Y ω from funext fun t => neg_neg _] at h5
  · obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_bddBelow_iff.1 h4.2 (-c)
    exact ⟨t, neg_lt_neg_iff.1 ht⟩

theorem aux_ite' {α : Type*} [MeasurableSpace α] {N : Set α} {f : α → ℝ} (hN : MeasurableSet N) (c : ℝ) (hf : Measurable f) :
    Measurable fun ω => if ω ∈ N then c else f ω := Measurable.ite hN measurable_const hf

/-- The good version. -/
theorem exists_good (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) :
    ∃ Y' : ℝ≥0 → Ω → ℝ, (∀ ω, Good (path Y' ω)) ∧ (∀ t, Measurable[𝓕 t] (Y' t)) ∧ ∀ᵐ ω ∂P, path Y ω = path Y' ω := by
  set N := toMeasurable P {ω | ¬ Good (path Y ω)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := (measure_toMeasurable _).trans (ae_iff.1 (ae_good hp hY))
  have hNg : ∀ ω, ω ∉ N → Good (path Y ω) := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  refine ⟨fun t ω => if ω ∈ N then (t : ℝ) else Y t ω, fun ω => ?_, fun t => ?_, ?_⟩
  · by_cases hω : ω ∈ N
    · rw [show path (fun (t : ℝ≥0) ω => if ω ∈ N then (t : ℝ) else Y t ω) ω = fun t : ℝ≥0 => (t : ℝ) from
        funext fun t => ite_eq_left hω]
      exact good_id
    · rw [show path (fun (t : ℝ≥0) ω => if ω ∈ N then (t : ℝ) else Y t ω) ω = path Y ω from funext fun t => ite_eq_right hω]
      exact hNg ω hω
  · have h1 : MeasurableSet[𝓕 t] N := 𝓕.mono zero_le _ (h𝓕.null N hNm hN0)
    exact @aux_ite' _ (𝓕 t) N _ h1 (t : ℝ) (h𝓕.adapted t)
  · filter_upwards [compl_mem_ae_iff.2 hN0] with ω hω
    exact funext fun t => (ite_eq_right hω).symm

omit [IsProbabilityMeasure P] in
/-- Independence does not see null sets. -/
theorem indep_congr {𝓖 : MeasurableSpace Ω} {W W' : Ω → ℝ≥0 → ℝ} (hW : W =ᵐ[P] W')
    (h : Indep 𝓖 (MeasurableSpace.comap W MeasurableSpace.pi) P) : Indep 𝓖 (MeasurableSpace.comap W' MeasurableSpace.pi) P := by
  refine (Indep_iff _ _ P).2 ?_
  rintro A _ hA ⟨B, hB, rfl⟩
  have h1 : (W ⁻¹' B : Set Ω) =ᵐ[P] W' ⁻¹' B := by
    filter_upwards [hW] with ω hω
    exact propext (by show W ω ∈ B ↔ W' ω ∈ B; rw [hω])
  have h2 : (A ∩ W ⁻¹' B : Set Ω) =ᵐ[P] (A ∩ W' ⁻¹' B : Set Ω) := by
    filter_upwards [hW] with ω hω
    exact propext (and_congr_right fun _ => by show W ω ∈ B ↔ W' ω ∈ B; rw [hω])
  rw [← measure_congr h1, ← measure_congr h2]
  exact (Indep_iff _ _ P).1 h A _ hA ⟨B, hB, rfl⟩

/-- The strong Markov property of `Y`, read for the good version. -/
theorem strong_markov (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P)
    {Y' : ℝ≥0 → Ω → ℝ} (hYY : ∀ᵐ ω ∂P, path Y ω = path Y' ω) (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω (u : ℝ≥0) => Y' (S ω + u) ω - Y' (S ω) ω) (path Y') P P ∧ Indep hS.measurableSpace
      (MeasurableSpace.comap (fun ω (u : ℝ≥0) => Y' (S ω + u) ω - Y' (S ω) ω) MeasurableSpace.pi) P := by
  obtain ⟨hid, hind⟩ := MoT.Pf.S27_F3.f3_strong_markov_path hp hY (isIncrFilt_neg h𝓕) S hS
  have hneg : Measurable fun (x : ℝ≥0 → ℝ) t => -x t := by fun_prop
  set V : Ω → ℝ≥0 → ℝ := fun ω u => -Y (S ω + u) ω - -Y (S ω) ω with hV
  have hVe : ((fun (x : ℝ≥0 → ℝ) t => -x t) ∘ V) =ᵐ[P] fun ω (u : ℝ≥0) => Y' (S ω + u) ω - Y' (S ω) ω := by
    filter_upwards [hYY] with ω hω
    funext u
    have h1 : ∀ t, Y t ω = Y' t ω := fun t => congrFun hω t
    simp only [hV, Function.comp, h1]
    ring
  refine ⟨ident_congr (hid.comp hneg) hVe ?_, indep_congr hVe (indep_of_indep_of_le_right hind ?_)⟩
  · filter_upwards [hYY] with ω hω
    rw [← hω]
    exact funext fun t => neg_neg _
  · rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hneg.comap_le

/-- The good version is a process as in part E, for every rate. -/
theorem proc (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P)
    {Y' : ℝ≥0 → Ω → ℝ} (hg : ∀ ω, Good (path Y' ω)) (ha : ∀ t, Measurable[𝓕 t] (Y' t)) (hYY : ∀ᵐ ω ∂P, path Y ω = path Y' ω)
    {q : ℝ} (hq : 0 < q) : Proc 𝓕 Y' P q (q ^ (1 / p)) where
  good := hg
  adapted := ha
  indep t := by
    refine indep_congr ?_ (h𝓕.indep t)
    filter_upwards [hYY] with ω hω
    exact funext fun u => congrArg₂ (· - ·) (congrFun hω (t + u)) (congrFun hω t)
  law t := (strong_markov hp hY h𝓕 hYY (fun _ => t) (isStoppingTime_const 𝓕 t)).1
  q_pos := hq
  l_pos := Real.rpow_pos_of_pos hq _
  laplace x hx := by
    have h1 := (MoT.Pf.S27_F3.f3_lineTime_subordinator hp hY).laplace ⟨x, hx⟩ q hq.le
    have hi := Integrable.of_integral_ne_zero (h1.trans_ne (Real.exp_pos _).ne')
    calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * (lineTime (path (fun t ω => -Y t ω) ω) x : ℝ≥0))) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hYY] with ω hω
          rw [disc, ← hω]
          exact rho_passage (hω ▸ hg ω) hq x
      _ = ENNReal.ofReal (Real.exp (-(x * q ^ (1 / p)))) := by
          refine (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => (Real.exp_pos _).le)).symm.trans ?_
          refine congrArg ENNReal.ofReal (h1.trans ?_)
          rw [one_mul]
          rfl

/-- For almost every level `untilZero (a - Y)` is `cut Y a`. -/
theorem ae_untilZero {Y' : ℝ≥0 → Ω → ℝ} (hg : ∀ ω, Good (path Y' ω)) (hm : ∀ t, Measurable (Y' t)) :
    ∀ᵐ a ∂(volume : Measure ℝ).restrict (Ioi 0), ∀ᵐ ω ∂P, (untilZero fun t => a - path Y' ω t) = cut (path Y' ω) a := by
  have key : ∀ r : ℚ≥0, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioi 0)).prod P, supOn (path Y' x.2) (r : ℝ≥0) ≠ x.1 := by
    intro r
    have hms : MeasurableSet {x : ℝ × Ω | supOn (path Y' x.2) (r : ℝ≥0) = x.1} :=
      measurableSet_eq_fun (meas_supOn (Z := fun x : ℝ × Ω => path Y' x.2) (fun u => (hm u).comp measurable_snd)
        (fun x => (hg x.2).cad) measurable_const) measurable_fst
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [Measure.prod_apply_symm hms, lintegral_eq_zero_iff (measurable_measure_prodMk_right hms)]
    refine .of_forall fun ω => ?_
    have : (fun a : ℝ => (a, ω)) ⁻¹' {x : ℝ × Ω | supOn (path Y' x.2) (r : ℝ≥0) = x.1} = {supOn (path Y' ω) (r : ℝ≥0)} := by
      ext a
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, eq_comm]
    show ((volume : Measure ℝ).restrict (Ioi 0)) _ = 0
    rw [this]
    exact measure_singleton _
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_all_iff.2 key)] with a h
  filter_upwards [h] with ω hω
  exact untilZero_eq (hg ω) hω

end MoT.S32L4
