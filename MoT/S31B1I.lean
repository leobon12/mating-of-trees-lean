import MoT.S31B1B
import MoT.Sk02xJoin

/-!
# Piece 31.B1, part I: the restart of the pair of lengths at the time `T` of the local time `s`

`exists_restart`: the path seen from `T`, and the paths seen from the dyadic times `T_n` just after `T`, all have the law of the whole path; the second
ones converge to the first one, locally uniformly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.Lev MoT.Pf.S02_C0 MoT.Pf.S02_C5

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {σ ρ : ℝ}

/-- The first dyadic number of the level `n` which is larger than `t`. -/
def dy (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊2 ^ n * t⌋₊ + 1) / 2 ^ n

theorem lt_dy (n : ℕ) (t : ℝ≥0) : t < dy n t := by
  rw [dy, lt_div_iff₀ (by positivity), mul_comm]
  exact Nat.lt_floor_add_one _

theorem dy_le (n : ℕ) (t : ℝ≥0) : dy n t ≤ t + 1 / 2 ^ n := by
  rw [dy, add_div, add_le_add_iff_right, div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le zero_le

theorem dy_le_iff (n : ℕ) (t q : ℝ≥0) : dy n t ≤ q ↔ t < ⌊2 ^ n * q⌋₊ / 2 ^ n := by
  rw [dy, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity), mul_comm t, mul_comm q]
  have h1 : (2 ^ n * t < (⌊2 ^ n * q⌋₊ : ℝ≥0)) ↔ ⌊2 ^ n * t⌋₊ < ⌊2 ^ n * q⌋₊ := (Nat.floor_lt zero_le).symm
  have h2 : ((⌊2 ^ n * t⌋₊ : ℝ≥0) + 1 ≤ 2 ^ n * q) ↔ ⌊2 ^ n * t⌋₊ + 1 ≤ ⌊2 ^ n * q⌋₊ := by
    rw [Nat.le_floor_iff zero_le]; push_cast; rfl
  rw [h1, h2, Nat.add_one_le_iff]

theorem dy_lim (t : ℝ≥0) : Tendsto (fun n => dy n t) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => t + 1 / 2 ^ n) atTop (𝓝 (t + 0)) := by
    refine tendsto_const_nhds.add ?_
    simp only [one_div, ← inv_pow]
    exact NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => (lt_dy n t).le) fun n => dy_le n t

/-- The path seen from the time `a`, as a point of the path space. -/
def afterC (a : ℝ≥0) (z : C(ℝ≥0, ℝ × ℝ)) : C(ℝ≥0, ℝ × ℝ) := ⟨after z a, by unfold after; fun_prop⟩

theorem afterC_cont : Continuous fun q : ℝ≥0 × C(ℝ≥0, ℝ × ℝ) => afterC q.1 q.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ≥0 × C(ℝ≥0, ℝ × ℝ)) × ℝ≥0 => p.1.2 (p.1.1 + p.2) - p.1.2 p.1.1
  fun_prop

theorem invR_lt_iff {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (s q : ℝ≥0) : invR ℓ s < q ↔ s < ℓ q := by
  constructor
  · intro h1
    obtain ⟨t, ht, h2⟩ := exists_lt_of_csInf_lt (h.top.eventually_gt_atTop s).exists h1
    exact lt_of_lt_of_le ht (h.mono h2.le)
  · intro h1
    have h2 : {t | s < ℓ t} ∈ 𝓝 q := (isOpen_lt continuous_const h.cont).mem_nhds h1
    have hq : 0 < q := pos_iff_ne_zero.2 fun e => by rw [e, h.zero] at h1; exact not_lt_zero h1
    obtain ⟨l, hl, h3⟩ := exists_Ioc_subset_of_mem_nhds h2 ⟨0, hq⟩
    obtain ⟨m, h4, h5⟩ := exists_between hl
    exact (csInf_le (OrderBot.bddBelow _) (h3 ⟨h4, h5.le⟩)).trans_lt h5

theorem expo_half (hρ : 0 < ρ ∧ ρ < 1) : expo ρ < 2 := by
  have h1 : Real.pi / 2 < angle ρ := by unfold angle; rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by linarith) (by linarith) (by norm_num)
  have := Real.pi_pos
  rw [expo, div_lt_iff₀ (by linarith)]; linarith

/-- **The restart.** -/
theorem exists_restart (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) (s : ℝ≥0) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ (X : Ω → C(ℝ≥0, ℝ × ℝ)) (ℓ : Ω → ℝ≥0 → ℝ≥0) (T : Ω → ℝ≥0), Measurable X ∧ Measurable T ∧
      (∀ᵐ ω ∂P, ∀ t, X ω t = Z t ω) ∧
      (∀ᵐ ω ∂P, IsClock (ancFree (X ω)) (ℓ ω) ∧ GapClock β (ancFree (X ω)) (ℓ ω) ∧ T ω = invR (ℓ ω) s) ∧
      P.map (fun ω => afterC (T ω) (X ω)) = P.map X ∧ ∀ n, P.map (fun ω => afterC (dy n (T ω)) (X ω)) = P.map X := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have : IsProbabilityMeasure P := hZ.gauss.isProbabilityMeasure
  obtain ⟨Z', 𝓕, hZ', h𝓕, hae'⟩ := exists_isIncrFilt hσ hρ' hZ
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := exists_good_version hZ' h𝓕
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨β, h0β, hβ1, ℓ, L⟩ := MoT.Pf.S02_B6.lemma_2_1 (MoT.Pf.S02_C5.lemma_2_3 hσ hρ' hW hW𝓕)
  have hβ : β < 1 := by
    rw [(MoT.Sk02x.join2_4 hσ hρ hW hW𝓕 ⟨h0β, hβ1⟩ L).1]; linarith [expo_half hρ]
  -- a good event which is known at time zero
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 L.clock)
  have hG : MeasurableSet[𝓕 0] N := hW𝓕.null N hNm hN0
  have hclk : ∀ ω ∉ N, IsClock (ancFree (path W ω)) (path ℓ ω) := fun ω h => not_not.1 fun h' => h (hN h')
  let T : Ω → ℝ≥0 := fun ω => if ω ∈ N then 0 else invR (path ℓ ω) s
  have hlt : ∀ q : ℝ≥0, 0 < q → MeasurableSet[𝓕 q] {ω | T ω < q} := fun q hq => by
    have e : {ω | T ω < q} = N ∪ (Nᶜ ∩ {ω | s < ℓ q ω}) := by
      ext ω
      by_cases h : ω ∈ N
      · simp [T, h, hq]
      · simp only [T, h, ite_false, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, not_false_eq_true, true_and, false_or]
        exact invR_lt_iff (hclk ω h) s q
    rw [e]
    have hN' : MeasurableSet[𝓕 q] N := 𝓕.mono zero_le _ hG
    exact hN'.union (hN'.compl.inter ((L.adapted q) measurableSet_Ioi))
  have hTm : Measurable T := measurable_of_Iio fun q => by
    rcases eq_or_ne q 0 with rfl | hq
    · convert MeasurableSet.empty; ext ω; simp
    · exact 𝓕.le q _ (hlt q (pos_iff_ne_zero.2 hq))
  have hst : ∀ n, IsStoppingTime 𝓕 fun ω => ((dy n (T ω) : ℝ≥0) : WithTop ℝ≥0) := fun n q => by
    have e : {ω | ((dy n (T ω) : ℝ≥0) : WithTop ℝ≥0) ≤ q} = {ω | T ω < ⌊2 ^ n * q⌋₊ / 2 ^ n} := by
      ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe]; exact dy_le_iff n _ _
    rw [e]
    rcases eq_or_ne ((⌊2 ^ n * q⌋₊ : ℝ≥0) / 2 ^ n) 0 with h | h
    · rw [h]; convert MeasurableSet.empty; ext ω; simp
    · refine 𝓕.mono ?_ _ (hlt _ (pos_iff_ne_zero.2 h))
      rw [div_le_iff₀ (by positivity), mul_comm q]; exact Nat.floor_le zero_le
  let X : Ω → C(ℝ≥0, ℝ × ℝ) := pathC W hWc
  have hXm : Measurable X := measurable_pathC hWc hWm
  have hlaw : ∀ n, P.map (fun ω => afterC (dy n (T ω)) (X ω)) = P.map X := fun n => by
    obtain ⟨h1, h2, -⟩ := isPlanarBM_restart hσ hρ' hW hW𝓕 hWc _ (hst n)
    have hm : ∀ t, Measurable fun ω => W (dy n (T ω) + t) ω - W (dy n (T ω)) ω := fun t =>
      (h2.adapted t).mono (Filtration.le _ t) le_rfl
    exact (identDistrib_pathC h1 hW hm hWm (fun ω => by have := hWc ω; fun_prop) hWc).map_eq
  have hdm : ∀ n, Measurable (dy n) := fun n => by unfold dy; fun_prop
  have hlim : ∀ ω, Tendsto (fun n => afterC (dy n (T ω)) (X ω)) atTop (𝓝 (afterC (T ω) (X ω))) := fun ω =>
    (afterC_cont.tendsto (T ω, X ω)).comp ((dy_lim (T ω)).prodMk_nhds tendsto_const_nhds)
  have hAm : ∀ {S : Ω → ℝ≥0}, Measurable S → Measurable fun ω => afterC (S ω) (X ω) := fun hS => afterC_cont.measurable.comp (hS.prodMk hXm)
  refine ⟨β, h0β, hβ, X, fun ω => path ℓ ω, T, hXm, hTm, ?_, ?_, ?_, hlaw⟩
  · filter_upwards [hae, hae'] with ω h1 h2 t
    exact (congrFun h1 t).symm.trans (h2 t)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, L.gaps hβ] with ω h1 h2
    exact ⟨hclk ω h1, h2, by simp [T, h1]⟩
  · have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (P.map fun ω => afterC (T ω) (X ω)) := (Measure.isProbabilityMeasure_map_iff (hAm hTm).aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have h1 : Tendsto (fun n => ∫ ω, f (afterC (dy n (T ω)) (X ω)) ∂P) atTop (𝓝 (∫ ω, f (afterC (T ω) (X ω)) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => (f.continuous.measurable.comp (hAm ((hdm n).comp hTm))).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _) (ae_of_all _ fun ω => (f.continuous.tendsto _).comp (hlim ω))
    have h2 : ∀ n, ∫ ω, f (afterC (dy n (T ω)) (X ω)) ∂P = ∫ z, f z ∂P.map X := fun n => by
      rw [← hlaw n]
      exact (integral_map (φ := fun ω => afterC (dy n (T ω)) (X ω)) (hAm ((hdm n).comp hTm)).aemeasurable f.continuous.aestronglyMeasurable).symm
    simp only [h2] at h1
    rw [integral_map (hAm hTm).aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique h1 tendsto_const_nhds

end MoT.S31B1
