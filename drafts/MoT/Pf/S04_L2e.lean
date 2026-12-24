import MoT.Pf.S04_L2d

/-!
# 4.L2 at drift zero, the last visit of a level

The norm of a Brownian motion in space as the motion on the line killed at zero and weighted by the position, the
probability of never visiting a level, and the law of the path before and after the last visit, at fixed times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Pf.S04_L2

/-! ## Finite sets of times -/

lemma increments : ∀ (n : ℕ) (t : Fin n → ℝ≥0), StrictMono t → (∀ i, 0 < t i) →
    ∃ d : Fin n → ℝ≥0, (∀ i, d i ≠ 0) ∧ ∀ i, ∑ j ∈ Finset.Iic i, d j = t i := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro t ht h0
    have hlt : ∀ i : Fin n, t 0 < t i.succ := fun i => ht (Fin.succ_pos i)
    obtain ⟨d, hd, hs⟩ := ih (fun i => t i.succ - t 0)
      (fun i j hij => tsub_lt_tsub_right_of_le (hlt i).le (ht (Fin.succ_lt_succ_iff.2 hij)))
      (fun i => tsub_pos_of_lt (hlt i))
    refine ⟨Fin.cons (t 0) d, fun i => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa using (h0 0).ne'
      | succ i => simpa using hd i
    · induction i using Fin.cases with
      | zero =>
        have : Finset.Iic (0 : Fin (n + 1)) = {0} := by ext j; simp
        simp [this]
      | succ i =>
        rw [sum_Iic_succ]
        show t 0 + ∑ j ∈ Finset.Iic i, d j = t i.succ
        rw [hs, add_tsub_cancel_of_le (hlt i).le]

lemma path_ext_fin {μ ν : Measure Path} [IsFiniteMeasure μ]
    (h : ∀ I : Finset ℝ≥0, μ.map (fun f : Path => fun i : I => f i) = ν.map (fun f : Path => fun i : I => f i)) :
    μ = ν := by
  have hc : Measurable fun f : Path => ⇑f := measurable_pi_iff.mpr meas_ev
  refine ext_path (IsProjectiveLimit.unique (P := fun I => μ.map (fun f : Path => fun i : I => f i))
    (fun I => ?_) (fun I => ?_))
  · exact Measure.map_map (Finset.measurable_restrict I) hc
  · exact (Measure.map_map (Finset.measurable_restrict I) hc).trans (h I).symm

/-! ## The norm as a weighted killed motion -/

def shiftp (y : ℝ) (ω : Path) : Path := ContinuousMap.const ℝ≥0 y + ω

@[simp] lemma shiftp_apply (y : ℝ) (ω : Path) (t : ℝ≥0) : shiftp y ω t = y + ω t := rfl

lemma meas_shiftp (y : ℝ) : Measurable (shiftp y) := meas_path fun t => (meas_ev t).const_add y

lemma htrans {a : E3} (ha : a ≠ 0) (T : ℝ≥0) (hT : T ≠ 0) {G : Path → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (stp T (rpath a ω)) ∂W3
      = ENNReal.ofReal ‖a‖⁻¹ * ∫⁻ ω, (alive ‖a‖ T).indicator
          (fun ω => G (stp T (shiftp ‖a‖ ω)) * ENNReal.ofReal (‖a‖ + ω T)) ω ∂wiener := by
  set y := ‖a‖ with hy
  have hy0 : 0 < y := norm_pos_iff.2 ha
  set w : Path → ℝ≥0∞ := fun ω => ENNReal.ofReal y⁻¹ * ENNReal.ofReal (y + ω T) with hw
  have hwm : Measurable w := (ENNReal.measurable_ofReal.comp ((meas_ev T).const_add y)).const_mul _
  set μ1 : Measure Path := W3.map (fun ω => stp T (rpath a ω)) with h1
  set μ2 : Measure Path := ((wiener.restrict (alive y T)).withDensity w).map (fun ω => stp T (shiftp y ω)) with h2
  have hm1 : Measurable fun ω => stp T (rpath a ω) := (meas_stp T).comp (meas_rpath a)
  have hm2 : Measurable fun ω => stp T (shiftp y ω) := (meas_stp T).comp (meas_shiftp y)
  have e1 : ∀ F : Path → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂μ1 = ∫⁻ ω, F (stp T (rpath a ω)) ∂W3 :=
    fun F hF => lintegral_map hF hm1
  have e2 : ∀ F : Path → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂μ2
      = ENNReal.ofReal y⁻¹ * ∫⁻ ω, (alive y T).indicator
          (fun ω => F (stp T (shiftp y ω)) * ENNReal.ofReal (y + ω T)) ω ∂wiener := by
    intro F hF
    rw [h2, lintegral_map hF hm2, lintegral_withDensity_eq_lintegral_mul _ hwm
        (show Measurable fun ω => F (stp T (shiftp y ω)) from hF.comp hm2),
      ← lintegral_indicator (meas_alive y T), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ alive y T
    · simp only [indicator_of_mem hω, Pi.mul_apply, hw]
      ring
    · simp only [indicator_of_notMem hω, mul_zero]
  have hfin : IsFiniteMeasure μ1 := by rw [h1]; infer_instance
  have key : μ1 = μ2 := by
    refine path_ext_fin fun I => ?_
    have hr : Measurable fun f : Path => fun i : I => f i := measurable_pi_iff.2 fun i => meas_ev _
    refine Measure.ext_of_lintegral _ fun Ψ hΨ => ?_
    rw [lintegral_map hΨ hr, lintegral_map hΨ hr, e1 (fun f => Ψ fun i : I => f i) (hΨ.comp hr), e2 (fun f => Ψ fun i : I => f i) (hΨ.comp hr)]
    set J : Finset ℝ≥0 := (insert T (I.image fun i => min i T)).erase 0 with hJ
    have hTJ : T ∈ J := Finset.mem_erase.2 ⟨hT, Finset.mem_insert_self _ _⟩
    set t : Fin J.card → ℝ≥0 := fun i => J.orderEmbOfFin rfl i with ht
    have htm : StrictMono t := fun i j h => (J.orderEmbOfFin rfl).strictMono h
    have htJ : ∀ i, t i ∈ J := fun i => J.orderEmbOfFin_mem rfl i
    have htsurj : ∀ s ∈ J, ∃ i, t i = s := fun s hs => by
      have : s ∈ Set.range (J.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hs
      exact this
    have ht0 : ∀ i, 0 < t i := fun i => pos_iff_ne_zero.2 (Finset.mem_erase.1 (htJ i)).1
    have htT : ∀ i, t i ≤ T := fun i => by
      rcases Finset.mem_insert.1 (Finset.mem_erase.1 (htJ i)).2 with h | h
      · exact h.le
      · obtain ⟨s, _, hs⟩ := Finset.mem_image.1 h
        exact hs ▸ min_le_right _ _
    obtain ⟨d, hd, hs⟩ := increments _ t htm ht0
    -- the values at the times of `I` are read off the values at the times of `J`
    set rd : ℝ → (Fin J.card → ℝ) → I → ℝ := fun z v i =>
      if h : ∃ j, t j = min (i:ℝ≥0) T then v h.choose else z with hrd
    have hrdm : ∀ z, Measurable (rd z) := fun z => measurable_pi_iff.2 fun i => by
      by_cases h : ∃ j, t j = min (i:ℝ≥0) T
      · simp only [hrd, dif_pos h]; exact measurable_pi_apply _
      · simp only [hrd, dif_neg h]; exact measurable_const
    have hrdv : ∀ (f : ℝ≥0 → ℝ), (fun i : I => f (min (i:ℝ≥0) T)) = rd (f 0) (fun j => f (t j)) := by
      intro f
      funext i
      simp only [hrd]
      split_ifs with h
      · exact congrArg f h.choose_spec.symm
      · by_cases h0 : min (i:ℝ≥0) T = 0
        · rw [h0]
        · exact absurd (htsurj _ (Finset.mem_erase.2 ⟨h0, Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ i.2)⟩)) h
    obtain ⟨jT, hjT⟩ := htsurj T hTJ
    have hcard : J.card ≠ 0 := Finset.card_ne_zero.2 ⟨T, hTJ⟩
    obtain ⟨m, hm⟩ : ∃ m, J.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hcard
    have hlast : ∀ j : Fin J.card, j ≤ ⟨m, by omega⟩ := fun j => by
      have := j.2
      exact Fin.mk_le_mk.2 (by omega) |> fun h => h
    have htl : t ⟨m, by omega⟩ = T := le_antisymm (htT _) (by have := htm.monotone (hlast jT); rwa [hjT] at this)
    have hsum : ∑ i, d i = T := by
      have : Finset.Iic (⟨m, by omega⟩ : Fin J.card) = Finset.univ := by
        ext j; simpa using hlast j
      rw [← this, hs, htl]
    have hrval : ∀ ω, (fun i : I => stp T (rpath a ω) i) = rd y (rval J.card d a ω) ∨ W ω 0 ≠ 0 := by
      intro ω
      by_cases h0 : W ω 0 = 0
      · left
        have h := hrdv (fun s => ‖a + W ω s‖)
        simp only [h0, add_zero, ← hy] at h
        refine h.trans (congrArg _ (funext fun j => ?_))
        simp only [rval, hs]
      · exact Or.inr h0
    have hL : ∫⁻ ω, Ψ (fun i : I => stp T (rpath a ω) i) ∂W3 = ∫⁻ ω, Ψ (rd y (rval J.card d a ω)) ∂W3 := by
      refine lintegral_congr_ae (W_zero_ae.mono fun ω h0 => ?_)
      rcases hrval ω with h | h
      · exact congrArg Ψ h
      · exact absurd h0 h
    have hΨr : Measurable fun v => Ψ (rd y v) := hΨ.comp (hrdm y)
    rw [hL, rad_fdd _ d hd a hΨr, ← hy, KR_eq _ d hy0 hΨr]
    congr 1
    have hΦ : Measurable fun p : (Fin J.card → ℝ) × Path => Ψ (rd y p.1)
        * ENNReal.ofReal (vlast y p.1) :=
      (hΨr.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
        ((meas_vlast (n := J.card) y).comp measurable_fst))
    have hk := killed_fdd _ d hd hy0 hΦ
    simp only [lintegral_const, measure_univ, mul_one, hsum] at hk
    rw [← hk]
    refine lintegral_congr_ae (zero_ae.mono fun ω h0 => ?_)
    by_cases hω : ω ∈ alive y T
    swap
    · simp only [indicator_of_notMem hω]
    simp only [indicator_of_mem hω]
    have hv : vlast y (val J.card d y ω) = y + ω T := by
      have key : ∀ (n : ℕ) (e : Fin n → ℝ≥0) (j : Fin n), n = j.1 + 1 →
          vlast y (val n e y ω) = val n e y ω j := by
        intro n e j hn
        cases n with
        | zero => exact j.elim0
        | succ n =>
          unfold vlast
          rw [show Fin.last (n + 1) = j.succ from Fin.ext (by simp; omega), Fin.cons_succ]
      rw [key _ d ⟨m, by omega⟩ (by simpa using hm)]
      simp only [val, hs, htl]
    have hvals : (fun i : I => stp T (shiftp y ω) i) = rd y (val J.card d y ω) := by
      have h := hrdv (fun s => y + ω s)
      simp only [h0, add_zero] at h
      refine h.trans (congrArg _ (funext fun j => ?_))
      simp only [val, hs]
    show Ψ (rd y (val J.card d y ω)) * ENNReal.ofReal (vlast y (val J.card d y ω))
      = Ψ (fun i : I => stp T (shiftp y ω) i) * ENNReal.ofReal (y + ω T)
    rw [hv, hvals]
  rw [← e1 G hG, key, e2 G hG]

end MoT.Pf.S04_L2
