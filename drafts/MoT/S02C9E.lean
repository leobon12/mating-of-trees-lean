import MoT.S02C9C
import MoT.S02C9D
import MoT.Pf.S27_F1c

/-!
# 2.C9, part E: the value at a stopping time in `F` is the limit of the sums over the gaps

`S` is a finite stopping time with values in `F`, `W` has centred increments. `gapSum F δ S W m` is the sum over the gaps before `S`,
longer than `δ`, of the increment of `W` from age `δ` to the end, all stopped at time `m`.
* `sq_gapSum`: the mean of `(W (S ∧ m) - gapSum)²` is small: at most `v (η + m nearP (δ/η))` for every `η > 0`.
* `mean_gapSum`: the mean of `gapSum` is zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.S02C9

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {W : ℝ≥0 → Ω → ℝ} {v : ℝ}
  {S : Ω → ℝ≥0}

lemma card_grid (k n : ℕ) (η : ℝ≥0) : ∑ j ∈ Finset.range n, (if gr k j < η then (1 : ℝ) else 0) ≤ η * 2 ^ k + 1 := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : (Finset.range n).filter (fun j => gr k j < η) ⊆ Finset.range ⌈η * 2 ^ k⌉₊ := fun j hj =>
    Finset.mem_range.2 ((gr_lt_iff k j η).1 (Finset.mem_filter.1 hj).2)
  have h2 := Finset.card_le_card h1
  rw [Finset.card_range] at h2
  have h3 : ((⌈η * 2 ^ k⌉₊ : ℕ) : ℝ) < η * 2 ^ k + 1 := by
    have := Nat.ceil_lt_add_one (zero_le (a := η * 2 ^ k))
    exact_mod_cast this
  exact (Nat.cast_le.2 h2).trans h3.le

/-- The two sums along the grid. -/
theorem exists_approx [IsProbabilityMeasure P] (h : IsRegen 𝓕 F X P) (hW : IncL2 𝓕 W v P) (hv : 0 ≤ v)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (hSF : ∀ᵐ ω ∂P, S ω ∈ F ω) {δ : ℝ≥0} (hδ : 0 < δ) (m : ℕ) :
    ∃ A B : ℕ → Ω → ℝ, (∀ k, Measurable (A k) ∧ MemLp (A k) 2 P ∧ ∫ ω, A k ω ∂P = 0 ∧ ∫ ω, A k ω ^ 2 ∂P ≤ v * m) ∧
      (∀ k, Measurable (B k) ∧ MemLp (B k) 2 P ∧
        ∀ η : ℝ≥0, 0 < η → ∫ ω, B k ω ^ 2 ∂P ≤ v * (η + (1 / 2) ^ k + m * (nearP F P (δ / η)).toReal)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => A k ω) atTop (𝓝 (gapSum (F ω) hδ (S ω) (fun t => W t ω) m)) ∧
        Tendsto (fun k => B k ω) atTop (𝓝 (W (min (S ω) m) ω - gapSum (F ω) hδ (S ω) (fun t => W t ω) m)) := by
  classical
  choose A hA hAe using fun k j => h.observed (gr k j - δ) (gr k j) tsub_le_self
  have hU : ∀ k j, MeasurableSet[𝓕 (gr k j)] {ω | gr k j < S ω} := fun k j => by
    have := (hS (gr k j)).compl
    convert this using 1
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, WithTop.coe_le_coe, not_le]
  set D : ℕ → ℕ → Ω → ℝ := fun k j ω => dl (fun t => W t ω) k j
  have hA1 := fun k => sum_sq hW k (H := fun j => {ω | gr k j < S ω} ∩ (A k j)ᶜ) (fun j => (hU k j).inter (hA k j).compl) (m * 2 ^ k)
  have hB1 := fun k => sum_sq hW k (H := fun j => {ω | gr k j < S ω} ∩ A k j) (fun j => (hU k j).inter (hA k j)) (m * 2 ^ k)
  have hvk : ∀ k : ℕ, 0 ≤ v / 2 ^ k := fun k => by positivity
  refine ⟨fun k ω => ∑ j ∈ Finset.range (m * 2 ^ k), ({ω | gr k j < S ω} ∩ (A k j)ᶜ).indicator (D k j) ω,
    fun k ω => ∑ j ∈ Finset.range (m * 2 ^ k), ({ω | gr k j < S ω} ∩ A k j).indicator (D k j) ω, fun k => ?_, fun k => ?_, ?_⟩
  · refine ⟨(hA1 k).1.mono (𝓕.le _) le_rfl, (hA1 k).2.1, (hA1 k).2.2.1, ?_⟩
    rw [(hA1 k).2.2.2]
    calc _ ≤ v / 2 ^ k * ∑ j ∈ Finset.range (m * 2 ^ k), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => measureReal_le_one) (hvk k)
      _ = v * m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast
          field_simp
  · refine ⟨(hB1 k).1.mono (𝓕.le _) le_rfl, (hB1 k).2.1, fun η hη => ?_⟩
    rw [(hB1 k).2.2.2]
    set c := (nearP F P (δ / η)).toReal
    have h1 : ∀ j, P.real ({ω | gr k j < S ω} ∩ A k j) ≤ (if gr k j < η then (1 : ℝ) else 0) + c := fun j => by
      split_ifs with hj
      · exact measureReal_le_one.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
      · rw [zero_add]
        refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono inter_subset_right).trans ?_)
        have hpos : 0 < gr k j := hη.trans_le (not_lt.1 hj)
        rw [← measure_congr (hAe k j), near_eq h hpos δ]
        exact nearP_mono F (div_le_div_of_nonneg_left zero_le hη (not_lt.1 hj))
    calc _ ≤ v / 2 ^ k * ∑ j ∈ Finset.range (m * 2 ^ k), ((if gr k j < η then (1 : ℝ) else 0) + c) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h1 j) (hvk k)
      _ ≤ v / 2 ^ k * ((η * 2 ^ k + 1) + m * 2 ^ k * c) := by
          refine mul_le_mul_of_nonneg_left ?_ (hvk k)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          exact add_le_add_left (card_grid k _ η) _
      _ = _ := by rw [div_pow, one_pow]; field_simp
  · have hall : ∀ᵐ ω ∂P, ∀ k j, (F ω ∩ Icc (gr k j - δ) (gr k j)).Nonempty ↔ ω ∈ A k j :=
      ae_all_iff.2 fun k => ae_all_iff.2 fun j => (hAe k j).mono fun ω hω => iff_of_eq hω
    filter_upwards [hall, h.closed, h.zero_mem, hWc, hW0, hSF] with ω a1 a2 a3 a4 a5 a6
    have hlim := tendsto_gapSum a4 a5 a2 a3 a6 hδ m
    have e1 : ∀ k, ∑ j ∈ Finset.range (m * 2 ^ k), ({ω | gr k j < S ω} ∩ (A k j)ᶜ).indicator (D k j) ω =
        ∑ j ∈ Finset.range (m * 2 ^ k),
          (if gr k j < S ω ∧ ¬ (F ω ∩ Icc (gr k j - δ) (gr k j)).Nonempty then dl (fun t => W t ω) k j else 0) := fun k => by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [indicator_apply]
      refine if_congr ?_ rfl rfl
      rw [a1 k j]; rfl
    have hA' : Tendsto (fun k => ∑ j ∈ Finset.range (m * 2 ^ k), ({ω | gr k j < S ω} ∩ (A k j)ᶜ).indicator (D k j) ω) atTop
        (𝓝 (gapSum (F ω) hδ (S ω) (fun t => W t ω) m)) := by
      simp only [e1]
      convert hlim using 5
    refine ⟨hA', ((tendsto_upto a4 a5 (S ω) m).sub hA').congr fun k => ?_⟩
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases b1 : gr k j < S ω <;> by_cases b2 : ω ∈ A k j <;> simp [b1, b2, D]

theorem sq_gapSum [IsProbabilityMeasure P] (h : IsRegen 𝓕 F X P) (hW : IncL2 𝓕 W v P) (hv : 0 ≤ v)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (hSF : ∀ᵐ ω ∂P, S ω ∈ F ω) {δ : ℝ≥0} (hδ : 0 < δ) (m : ℕ)
    {η : ℝ≥0} (hη : 0 < η) :
    ∫⁻ ω, ENNReal.ofReal ((W (min (S ω) m) ω - gapSum (F ω) hδ (S ω) (fun t => W t ω) m) ^ 2) ∂P ≤
      ENNReal.ofReal (v * (η + m * (nearP F P (δ / η)).toReal)) := by
  obtain ⟨A, B, -, hB, hlim⟩ := exists_approx h hW hv hWc hW0 hS hSF hδ m
  calc _ = ∫⁻ ω, liminf (fun k => ENNReal.ofReal (B k ω ^ 2)) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.2.pow 2)).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal (B k ω ^ 2) ∂P) atTop :=
        lintegral_liminf_le fun k => ((hB k).1.pow_const 2).ennreal_ofReal
    _ ≤ liminf (fun k : ℕ => ENNReal.ofReal (v * (η + (1 / 2) ^ k + m * (nearP F P (δ / η)).toReal))) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hB k).2.1.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((hB k).2.2 η hη)
    _ = _ := by
        refine Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
        have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using ((h1.const_add (η : ℝ)).add_const (m * (nearP F P (δ / η)).toReal)).const_mul v

theorem aemeasurable_gapSum [IsProbabilityMeasure P] (h : IsRegen 𝓕 F X P) (hW : IncL2 𝓕 W v P) (hv : 0 ≤ v)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (hSF : ∀ᵐ ω ∂P, S ω ∈ F ω) {δ : ℝ≥0} (hδ : 0 < δ) (m : ℕ) :
    AEMeasurable (fun ω => gapSum (F ω) hδ (S ω) (fun t => W t ω) m) P ∧
      AEMeasurable (fun ω => W (min (S ω) m) ω - gapSum (F ω) hδ (S ω) (fun t => W t ω) m) P := by
  obtain ⟨A, B, hA, hB, hlim⟩ := exists_approx h hW hv hWc hW0 hS hSF hδ m
  exact ⟨aemeasurable_of_tendsto_metrizable_ae' (fun k => (hA k).1.aemeasurable) (hlim.mono fun ω hω => hω.1),
    aemeasurable_of_tendsto_metrizable_ae' (fun k => (hB k).1.aemeasurable) (hlim.mono fun ω hω => hω.2)⟩

theorem mean_gapSum [IsProbabilityMeasure P] (h : IsRegen 𝓕 F X P) (hW : IncL2 𝓕 W v P) (hv : 0 ≤ v)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (hSF : ∀ᵐ ω ∂P, S ω ∈ F ω) {δ : ℝ≥0} (hδ : 0 < δ) (m : ℕ)
    (hi : Integrable (fun ω => gapSum (F ω) hδ (S ω) (fun t => W t ω) m) P) :
    ∫ ω, gapSum (F ω) hδ (S ω) (fun t => W t ω) m ∂P = 0 := by
  obtain ⟨A, B, hA, -, hlim⟩ := exists_approx h hW hv hWc hW0 hS hSF hδ m
  have key : ∀ s : ℝ, |s| = 1 → Tendsto (fun k => ∫ ω, max (s * A k ω) 0 ∂P) atTop
      (𝓝 (∫ ω, max (s * gapSum (F ω) hδ (S ω) (fun t => W t ω) m) 0 ∂P)) := by
    intro s hs
    have hle : ∀ k ω, (max (s * A k ω) 0) ^ 2 ≤ A k ω ^ 2 := fun k ω => by
      rw [← sq_abs (A k ω), show |A k ω| = |s * A k ω| by rw [abs_mul, hs, one_mul]]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
    have hm : ∀ k, Measurable fun ω => max (s * A k ω) 0 := fun k => ((hA k).1.const_mul s).max measurable_const
    have hq : ∀ k, Integrable (fun ω => (max (s * A k ω) 0) ^ 2) P := fun k =>
      (hA k).2.1.integrable_sq.mono' ((hm k).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle k ω)
    refine Pf.S27_F1.tendsto_integral_of_sq (C := v * m) hm (fun _ _ => le_max_right _ _) hq
      (fun k => (integral_mono (hq k) (hA k).2.1.integrable_sq (hle k)).trans (hA k).2.2.2) ?_
    filter_upwards [hlim] with ω hω
    exact (hω.1.const_mul s).max tendsto_const_nhds
  have split : ∀ f : Ω → ℝ, Integrable f P → ∫ ω, f ω ∂P = ∫ ω, max (1 * f ω) 0 ∂P - ∫ ω, max (-1 * f ω) 0 ∂P := by
    intro f hf
    rw [← integral_sub (hf.const_mul 1).pos_part (hf.const_mul (-1)).pos_part]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rcases le_total 0 (f ω) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have h1 := (key 1 (by norm_num)).sub (key (-1) (by norm_num))
  rw [← split _ hi] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
  rw [← split _ ((hA k).2.1.integrable one_le_two), (hA k).2.2.1]

end MoT.S02C9
