import MoT.S05M4D

/-!
# 22.G6c, part F: the length of the bank up to the end of the support interval

A statement about real functions: `L₀`, `L₁` are the lengths of a bank in the two halves, `E` the points of the bank of the first half beyond the hull, `r ρ` the
change of chart on them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S22G6C

theorem bank_end {L₀ L₁ : ℝ → ℝ≥0∞} (G₀ : Sk04.Grows L₀) (G₁ : Sk04.Grows L₁) (h0 : L₁ 0 = 0) {E : Set ℝ} {ρ : ℝ → ℝ} {e r z m : ℝ} (hr : 0 < r)
    (hm : 0 ≤ m) (him : ρ '' E = Ioi e) (hlow : ∀ y ∈ E, ENNReal.ofReal m ≤ L₀ y) (hup : ∀ y, 0 < y → ENNReal.ofReal m < L₀ y → y ∈ E)
    (hL : ∀ y ∈ E, 0 < r * ρ y ∧ L₁ (r * ρ y) = ENNReal.ofReal (z + (L₀ y).toReal)) :
    0 ≤ e ∧ L₁ (r * e) = ENNReal.ofReal (z + m) := by
  have hval : ∀ x, e < x → 0 < r * x ∧ ENNReal.ofReal (z + m) ≤ L₁ (r * x) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := him.superset hx
    obtain ⟨h1, h2⟩ := hL y hy
    refine ⟨h1, h2 ▸ ENNReal.ofReal_le_ofReal ?_⟩
    have := (ENNReal.ofReal_le_iff_le_toReal (G₀.fin y).ne).1 (hlow y hy)
    linarith
  have he : 0 ≤ e := by
    by_contra hn
    have := (hval (e / 2) (by linarith)).1
    nlinarith
  refine ⟨he, le_antisymm ?_ ?_⟩
  · -- points of the first bank just beyond the hull
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (z + (m + ε))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (z + m))) := by
      have : Continuous fun ε : ℝ => ENNReal.ofReal (z + (m + ε)) := ENNReal.continuous_ofReal.comp (by fun_prop)
      have h1 := this.tendsto 0
      rw [add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    obtain ⟨y, hy⟩ := S05M4.root_grows G₀ (m := ENNReal.ofReal (m + ε)) (ENNReal.ofReal_pos.2 (by linarith)) ENNReal.ofReal_lt_top
    have hyE : y ∈ E := hup y hy.pos (by rw [hy.eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    obtain ⟨h1, h2⟩ := hL y hyE
    have h3 : e < ρ y := him.subset ⟨y, hyE, rfl⟩
    rw [hy.eq, ENNReal.toReal_ofReal (by linarith)] at h2
    rw [← h2]
    rcases he.eq_or_lt with h | h
    · rw [← h, mul_zero, h0]; exact bot_le
    · exact G₁.mono.monotoneOn (mul_pos hr h) h1 (mul_le_mul_of_nonneg_left h3.le hr.le)
  · have hlim : Tendsto (fun x => L₁ (r * x)) (𝓝[>] e) (𝓝 (L₁ (r * e))) := by
      have hx : Tendsto (fun x => r * x) (𝓝[>] e) (𝓝[>] (r * e)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul r).tendsto e).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx using mul_lt_mul_of_pos_left hx hr
      rcases he.eq_or_lt with h | h
      · rw [← h, mul_zero] at hx ⊢
        rw [h0]; exact G₁.zero.comp hx
      · exact ((G₁.cont.continuousAt (Ioi_mem_nhds (mul_pos hr h))).tendsto.mono_left nhdsWithin_le_nhds).comp hx
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (hval x hx).2

end MoT.S22G6C
