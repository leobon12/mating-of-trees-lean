import MoT.Num.N23_squares
import IGBlueprint.Lib.N12_1FinEnd
import IGBlueprint.Lib.N56_12Fin

/-! # 23.5: the content of the chord is finite on bounded sets -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

/-- **23.5, b.** The content of a bounded set is finite. -/
theorem n23_seed (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ R : ℝ, (m A).map (point A) (Metric.ball 0 R) ≠ ∞ := by
  obtain ⟨ρ, C, hρ, hρm, hC⟩ := content_version hm
  have hk0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk4 : γ ^ 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := IGBlueprint.Lib.N12_1Fin.adj_prob hk0
  have htr : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, A.openTrace ⊆ half :=
    IGBlueprint.Lib.N56_12Fin.avoidStep (γ ^ 2) 0 0 ⟨hk0, hk4⟩ (by norm_num) (by norm_num)
      (by unfold avoid; linarith) (by unfold avoid; linarith)
  set d := dim γ with hd
  have hd1 : 1 < d := by rw [hd]; unfold dim; linarith
  have key : ∀ N : ℕ, ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ρ A (IGBlueprint.H ∩ Metric.ball 0 N) ≠ ∞ := by
    intro N
    set S : ℕ → ℤ → Set ℂ := fun i j => dyadicSquare ((i : ℤ) - N) j 1 with hS
    set J : ℕ → Finset ℤ := fun i => Finset.Icc (-((N : ℤ) * 2 ^ i + 1)) ((N : ℤ) * 2 ^ i + 1) with hJ
    have hmS : ∀ i j, Measurable fun A => ρ A (S i j) := fun i j =>
      (Measure.measurable_coe (measurableSet_square _ _ _)).comp hρ
    have hsm : ∀ i, Measurable fun A => ∑ j ∈ J i, ρ A (S i j) := fun i =>
      Finset.measurable_fun_sum _ fun j _ => hmS i j
    have hone : ∀ i j, ∫⁻ A, ρ A (S i j) ∂adjLaw (γ ^ 2) 0 0 ≤
        ((C : ℝ≥0∞) + 1) * ENNReal.ofReal ((2 : ℝ) ^ (-d * (((i : ℤ) - N : ℤ) : ℝ))) := by
      intro i j
      set n : ℤ := (i : ℤ) - N with hn
      set t : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-d * (n : ℝ))) with ht
      have ht0 : t ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos two_pos _)).ne'
      have htt : t ≠ ∞ := ENNReal.ofReal_ne_top
      have hδ : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos two_pos _
      have h2 := moment_le hγ hC n j 1 one_pos hδ (fun z hz => by
        have := hz.2.1; rwa [Nat.cast_one, one_mul] at this)
      have e : ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ (dim γ - 2)) * ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ 2) = t := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ht, ← Real.rpow_natCast _ 2,
          ← Real.rpow_add hδ, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, ← hd]
        congr 2
        push_cast
        ring
      rw [e, ← hd, ← ht] at h2
      have hx : ∀ x : ℝ≥0∞, x ≤ t⁻¹ * x ^ 2 + t := by
        intro x
        rcases le_total x t with h | h
        · exact h.trans le_add_self
        · refine le_trans ?_ le_self_add
          calc x = t⁻¹ * t * x := by rw [ENNReal.inv_mul_cancel ht0 htt, one_mul]
            _ ≤ t⁻¹ * x * x := mul_le_mul_left (mul_le_mul_right h _) _
            _ = t⁻¹ * x ^ 2 := by rw [sq, mul_assoc]
      refine (lintegral_mono fun A => hx (ρ A (S i j))).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ ((hmS i j).pow_const 2),
        lintegral_const, measure_univ, mul_one]
      refine (add_le_add_left (mul_le_mul_right h2 _) t).trans_eq ?_
      have : t⁻¹ * ((C : ℝ≥0∞) * t * t) = C * t := by
        rw [show t⁻¹ * ((C : ℝ≥0∞) * t * t) = t⁻¹ * t * (C * t) by ring, ENNReal.inv_mul_cancel ht0 htt,
          one_mul]
      rw [this]; ring
    have hcard : ∀ i, (J i).card ≤ (2 * N + 3) * 2 ^ i := by
      intro i
      have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      rw [hJ]
      dsimp only
      rw [Int.card_Icc]
      refine Int.toNat_le.2 ?_
      push_cast
      have : (1 : ℤ) ≤ 2 ^ i := by exact_mod_cast h1
      nlinarith
    set B : ℝ := (2 * N + 3 : ℕ) * ((C : ℝ) + 1) * (2 : ℝ) ^ (d * N) with hB
    set r : ℝ := (2 : ℝ) ^ (1 - d) with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg two_pos.le _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hB0 : 0 ≤ B := by
      have : (0 : ℝ) ≤ C := C.coe_nonneg
      positivity
    have hlev : ∀ i, ∫⁻ A, ∑ j ∈ J i, ρ A (S i j) ∂adjLaw (γ ^ 2) 0 0 ≤ ENNReal.ofReal (B * r ^ i) := by
      intro i
      rw [lintegral_finsetSum _ fun j _ => hmS i j]
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hone i j).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_left (Nat.cast_le.2 (hcard i)) _).trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add C.coe_nonneg zero_le_one,
        ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (add_nonneg C.coe_nonneg zero_le_one),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have e1 : (2 : ℝ) ^ (-d * (((i : ℤ) - N : ℤ) : ℝ)) = (2 : ℝ) ^ (d * N) * ((2 : ℝ) ^ (-d)) ^ i := by
        rw [← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_add two_pos]
        congr 1
        push_cast
        ring
      have e2 : r = 2 * (2 : ℝ) ^ (-d) := by
        rw [hr, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
      rw [e1, e2, hB, mul_pow]
      push_cast
      ring
    have htot : ∫⁻ A, ∑' i, ∑ j ∈ J i, ρ A (S i j) ∂adjLaw (γ ^ 2) 0 0 ≠ ∞ := by
      rw [lintegral_tsum fun i => (hsm i).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hlev)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg hB0 (pow_nonneg hr0 _))
        ((summable_geometric_of_lt_one hr0 hr1).mul_left _)]
      exact ENNReal.ofReal_ne_top
    have hsub : IGBlueprint.H ∩ Metric.ball 0 N ⊆ ⋃ i, ⋃ j ∈ J i, S i j := by
      rintro z ⟨hz, hzN⟩
      have h0 : 0 < z.im := hz
      rw [mem_ball_zero_iff] at hzN
      set l : ℤ := Int.log 2 z.im with hl
      have l1 : (2 : ℝ) ^ l ≤ z.im := by exact_mod_cast Int.zpow_log_le_self one_lt_two h0
      have l2 : z.im < (2 : ℝ) ^ (l + 1) := by exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two z.im
      have hlN : l < N := by
        have h1 : z.im < (2 : ℝ) ^ (N : ℤ) := by
          rw [zpow_natCast]
          exact ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans_lt
            (hzN.trans (by exact_mod_cast Nat.lt_two_pow_self))
        exact (zpow_lt_zpow_iff_right₀ one_lt_two).1 (l1.trans_lt h1)
      set i : ℕ := ((N : ℤ) - l).toNat with hi
      have hin : (i : ℤ) - N = -l := by omega
      have h2l : (0 : ℝ) < (2 : ℝ) ^ (-l) := zpow_pos two_pos _
      have hle : (2 : ℝ) ^ (-l) ≤ 2 ^ i := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ one_le_two (by omega)
      set j : ℤ := ⌊z.re * (2 : ℝ) ^ (-l)⌋ with hj
      have hre : |z.re * (2 : ℝ) ^ (-l)| ≤ (N : ℝ) * 2 ^ i := by
        rw [abs_mul, abs_of_pos h2l]
        exact mul_le_mul ((Complex.abs_re_le_norm z).trans hzN.le) hle h2l.le (Nat.cast_nonneg _)
      have hjm : j ∈ J i := by
        rw [hJ]
        refine Finset.mem_Icc.2 ⟨?_, ?_⟩
        · refine Int.le_floor.2 ?_
          push_cast
          linarith [(abs_le.1 hre).1]
        · refine Int.floor_le_iff.2 ?_
          push_cast
          linarith [(abs_le.1 hre).2]
      refine mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨j, hjm, ?_⟩⟩
      have e : (2 : ℝ) ^ (-((i : ℤ) - N)) = (2 : ℝ) ^ l := by rw [hin, neg_neg]
      have einv : (2 : ℝ) ^ (-l) * (2 : ℝ) ^ l = 1 := by
        rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
      have hl0 : (0 : ℝ) < (2 : ℝ) ^ l := zpow_pos two_pos _
      have hre' : z.re * (2 : ℝ) ^ (-l) * (2 : ℝ) ^ l = z.re := by rw [mul_assoc, einv, mul_one]
      refine ⟨?_, ?_⟩
      · rw [e]
        constructor
        · exact (mul_le_mul_of_nonneg_right (Int.floor_le _) hl0.le).trans_eq hre'
        · exact hre'.symm.trans_lt (mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hl0)
      · rw [e]
        rw [zpow_add_one₀ two_ne_zero] at l2
        push_cast
        constructor
        · rw [one_mul]; exact l1
        · linarith
    filter_upwards [ae_lt_top (Measurable.tsum hsm) htot] with A hA
    refine ne_top_of_le_ne_top hA.ne ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_))
    exact ENNReal.tsum_le_tsum fun i => measure_biUnion_finset_le _ _
  obtain ⟨-, hcont, -⟩ := hm
  filter_upwards [ae_all_iff.2 key, hρm, htr, hcont] with A hA hAρ hAtr hAc
  intro R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  rw [← hAρ]
  refine ne_top_of_le_ne_top ?_ (measure_mono (Metric.ball_subset_ball hN))
  have hH : MeasurableSet (IGBlueprint.H) := measurableSet_lt measurable_const Complex.measurable_im
  have hout : ρ A IGBlueprint.Hᶜ = 0 := by
    have hpt : Measurable (point A) := measurable_point_pair.comp measurable_prodMk_left
    rw [hAρ, Measure.map_apply hpt hH.compl]
    refine measure_mono_null (t := (Ioo (0 : ℝ) 1)ᶜ) ?_ hAc.supp
    intro t ht h01
    apply ht
    obtain ⟨z, hz, hzt⟩ := hAtr (mem_image_of_mem A.run h01)
    have : point A t = z := by unfold point; rw [← hzt]; rfl
    rw [this]; exact hz
  have h1 := measure_inter_add_sdiff (μ := ρ A) (Metric.ball (0 : ℂ) N) hH
  rw [← h1, inter_comm]
  refine ENNReal.add_ne_top.2 ⟨hA N, ?_⟩
  exact ne_top_of_le_ne_top ENNReal.zero_ne_top ((measure_mono (fun _ h => h.2)).trans hout.le)

end MoT.N23.Piece
