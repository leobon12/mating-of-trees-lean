import MoT.S27F2C

/-!
# 27.F2, part D: lower values immediately before a fixed time, the Borel-Cantelli argument

Times `t - h k` with `h k → 0` fast (`stp`). The increments over `[t - h k, t - h (k+1)]` are independent, and each is above
`x k = δ (h k - h (k+1))^{1/p}` with the same positive probability; the rest `X_t - X_{t - h (k+1)}` is above `-x k` for all large `k`.
No time reversal and no 0-1 law is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S27F2

open MoT.Lev MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The ratios of the steps. -/
def rat (d : ℝ≥0) (k : ℕ) : ℝ≥0 := d / (d + (k + 1) ^ 2)

/-- The distances to the fixed time. -/
def stp (t d : ℝ≥0) : ℕ → ℝ≥0
  | 0 => t
  | k + 1 => stp t d k * rat d k

lemma stp_pos {t d : ℝ≥0} (ht : 0 < t) (hd : 0 < d) (k : ℕ) : 0 < stp t d k := by
  induction k with
  | zero => exact ht
  | succ k ih => exact mul_pos ih (div_pos hd (by positivity))

lemma rat_le (d : ℝ≥0) (k : ℕ) : rat d k ≤ d / (d + 1) := by
  unfold rat
  gcongr
  exact one_le_pow₀ (by simp)

lemma rat_lt {d : ℝ≥0} (k : ℕ) : rat d k < 1 := by
  unfold rat
  rw [div_lt_one (by positivity)]
  exact lt_add_of_pos_right _ (by positivity)

lemma stp_lt {t d : ℝ≥0} (ht : 0 < t) (hd : 0 < d) (k : ℕ) : stp t d (k + 1) < stp t d k :=
  mul_lt_of_lt_one_right (stp_pos ht hd k) (rat_lt k)

lemma stp_tendsto (t d : ℝ≥0) : Tendsto (stp t d) atTop (𝓝 0) := by
  have h1 : ∀ k, stp t d k ≤ t * (d / (d + 1)) ^ k := fun k => by
    induction k with
    | zero => simp [stp]
    | succ k ih => rw [stp, pow_succ, ← mul_assoc]; exact mul_le_mul' ih (rat_le d k)
  have h2 : d / (d + 1) < 1 := by rw [div_lt_one (by positivity)]; exact lt_add_of_pos_right _ one_pos
  have h3 := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2).const_mul t
  rw [mul_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) h1

/-- The next distance is much smaller than the step. -/
lemma stp_ratio (t d : ℝ≥0) (k : ℕ) :
    (stp t d (k + 1) : ℝ) * ((k : ℝ) + 1) ^ 2 = d * ((stp t d k : ℝ) - stp t d (k + 1)) := by
  have h : (d : ℝ) + (k + 1) ^ 2 ≠ 0 := by positivity
  simp only [stp, rat]
  push_cast
  field_simp
  ring

/-- **At a fixed time there are lower values immediately before.** -/
theorem below_before (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, ∀ a < t, ∃ s, a ≤ s ∧ s < t ∧ X s ω < X t ω := by
  have hp0 : 0 < p := by linarith [hp.1]
  -- a level with positive probability
  obtain ⟨δ, hδ, hc⟩ : ∃ δ : ℝ, 0 < δ ∧ P {ω | δ < X 1 ω} ≠ 0 := by
    by_contra hne
    push Not at hne
    refine pos_one hp hX ?_
    have h1 : {ω | 0 < X 1 ω} ⊆ ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) < X 1 ω} := fun ω hω => by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < X 1 ω from hω)
      exact mem_iUnion.2 ⟨n, hn⟩
    exact measure_mono_null h1 (measure_iUnion_null fun n => hne _ (by positivity))
  set d : ℝ≥0 := ⟨δ ^ p, Real.rpow_nonneg hδ.le p⟩ with hd
  have hd0 : 0 < d := show (0 : ℝ) < δ ^ p from Real.rpow_pos_of_pos hδ p
  set h : ℕ → ℝ≥0 := stp t d with hh
  have hpos : ∀ k, 0 < h k := stp_pos ht hd0
  have hlt : ∀ k, h (k + 1) < h k := stp_lt ht hd0
  have hanti : Antitone h := antitone_nat_of_succ_le fun k => (hlt k).le
  have hle : ∀ k, h k ≤ t := fun k => hanti (Nat.zero_le k)
  set τ : ℕ → ℝ≥0 := fun k => t - h k with hτ
  have hmono : Monotone τ := fun a b hab => tsub_le_tsub_left (hanti hab) t
  set u : ℕ → ℝ≥0 := fun k => h k - h (k + 1) with hu
  have hu0 : ∀ k, 0 < u k := fun k => tsub_pos_of_lt (hlt k)
  have huc : ∀ k, (u k : ℝ) = h k - h (k + 1) := fun k => NNReal.coe_sub (hlt k).le
  set x : ℕ → ℝ := fun k => δ * (u k : ℝ) ^ (1 / p) with hx
  have hx0 : ∀ k, 0 < x k := fun k => mul_pos hδ (Real.rpow_pos_of_pos (hu0 k) _)
  -- the independent increments
  set ξ : ℕ → Ω → ℝ := fun k ω => X (τ (k + 1)) ω - X (τ k) ω with hξ
  have hξm : ∀ k, AEMeasurable (ξ k) P := fun k => (hX.meas _).sub (hX.meas _)
  have hξi : iIndepFun (fun k => (hξm k).mk (ξ k)) P :=
    (iIndepFun_congr fun k => (hξm k).ae_eq_mk).1 (hX.indep.nat hmono)
  set A : ℕ → Set Ω := fun k => (hξm k).mk (ξ k) ⁻¹' Ioi (x k) with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => (hξm k).measurable_mk measurableSet_Ioi
  have hAP : ∀ k, P (A k) = P {ω | δ < X 1 ω} := fun k => by
    have h1 : P (A k) = P (ξ k ⁻¹' Ioi (x k)) := measure_congr ((hξm k).ae_eq_mk.symm.preimage _)
    have h2 : IdentDistrib (ξ k) (X (u k)) P P := by
      have := hX.stat _ _ (hmono (Nat.le_succ k))
      rwa [show τ (k + 1) - τ k = u k from tsub_tsub_tsub_cancel_left (hle k)] at this
    rw [h1, (h2.trans (scaling hp hX (hu0 k))).measure_mem_eq measurableSet_Ioi]
    congr 1
    ext ω
    have hr : 0 < (u k : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (hu0 k) _
    simp only [hx, mem_preimage, mem_Ioi, mem_ofPred_eq]
    rw [mul_comm δ, mul_lt_mul_iff_right₀ hr]
  have hAi : iIndepSet A P := (iIndepSet_iff_meas_biInter hAm).2 fun s =>
    hξi.measure_inter_preimage_eq_mul s fun _ _ => measurableSet_Ioi
  have hBC2 : ∀ᵐ ω ∂P, ∃ᶠ k in atTop, x k < ξ k ω := by
    have h1 := measure_limsup_eq_one hAm hAi (by simp only [hAP]; exact ENNReal.tsum_const_eq_top_of_ne_zero hc)
    have h2 : ∀ᵐ ω ∂P, ω ∈ limsup A atTop :=
      (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hAm)).2 h1
    filter_upwards [h2, ae_all_iff.2 fun k => (hξm k).ae_eq_mk] with ω h3 h4
    refine (mem_limsup_iff_frequently_mem.1 h3).mono fun k hk => ?_
    rw [h4 k]
    exact hk
  -- the rests
  have hBC1 : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, -x k < X t ω - X (τ (k + 1)) ω := by
    have h1 : ∀ k : ℕ, P {ω | X t ω - X (τ (k + 1)) ω ≤ -x k} ≤ ENNReal.ofReal (Real.exp (1 - k)) := fun k => by
      have h2 : IdentDistrib (fun ω => X t ω - X (τ (k + 1)) ω) (X (h (k + 1))) P P := by
        have := hX.stat (τ (k + 1)) t tsub_le_self
        rwa [show t - τ (k + 1) = h (k + 1) from tsub_tsub_cancel_of_le (hle _)] at this
      have h3 : P {ω | X t ω - X (τ (k + 1)) ω ≤ -x k} = P {ω | X (h (k + 1)) ω ≤ -x k} := h2.measure_mem_eq measurableSet_Iic
      rw [h3]
      refine (lower_tail hX (h (k + 1)) (l := k / x k) (div_nonneg k.cast_nonneg (hx0 k).le) (x k)).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      rw [div_mul_cancel₀ _ (hx0 k).ne']
      have h4 : (x k) ^ p = d * u k := by
        rw [hx]
        dsimp only
        rw [Real.mul_rpow hδ.le (Real.rpow_nonneg (u k).coe_nonneg _), ← Real.rpow_mul (u k).coe_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
        rfl
      have h5 : (0 : ℝ) < d * u k := mul_pos hd0 (hu0 k)
      have h6 : (h (k + 1) : ℝ) * (k / x k) ^ p ≤ 1 := by
        rw [Real.div_rpow k.cast_nonneg (hx0 k).le, h4, ← mul_div_assoc, div_le_one h5, huc, ← stp_ratio]
        refine mul_le_mul_of_nonneg_left ?_ (h (k + 1)).2
        calc (k : ℝ) ^ p ≤ ((k : ℝ) + 1) ^ p := Real.rpow_le_rpow k.cast_nonneg (by linarith) hp0.le
          _ ≤ ((k : ℝ) + 1) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) hp.2.le
          _ = ((k : ℝ) + 1) ^ 2 := by norm_cast
      linarith
    have hsum : Summable fun k : ℕ => Real.exp (1 - k) := by
      simp_rw [sub_eq_add_neg, Real.exp_add]
      exact Real.summable_exp_neg_nat.mul_left _
    have h2 := ae_eventually_notMem (μ := P) (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum h1))
    filter_upwards [h2] with ω h3
    exact h3.mono fun k hk => not_le.1 hk
  filter_upwards [hBC1, hBC2] with ω h1 h2 a hat
  have h3 : ∀ᶠ k in atTop, h k < t - a := (stp_tendsto t d).eventually (gt_mem_nhds (tsub_pos_of_lt hat))
  obtain ⟨k, hk, hk1, hk2⟩ := (h2.and_eventually (h1.and h3)).exists
  refine ⟨τ k, ?_, tsub_lt_self ht (hpos k), ?_⟩
  · exact le_tsub_of_add_le_left (add_comm (h k) a ▸ (lt_tsub_iff_right.1 hk2).le)
  · have : x k < X (τ (k + 1)) ω - X (τ k) ω := hk
    linarith

end MoT.S27F2
