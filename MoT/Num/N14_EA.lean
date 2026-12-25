import Mathlib

/-! # Vague convergence on `(0,∞)` from the masses of the half-open intervals -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MoT.N14

/-- If the masses of all `[a,b)` with `0 < a ≤ b` tend to the increments of a continuous Stieltjes function `G`, the integrals of the
test functions on `(0,∞)` tend to their integrals against `dG`. -/
theorem tendsto_integral_of_Ico {ι : Type*} {l : Filter ι} {μ : ι → Measure ℝ} (G : StieltjesFunction ℝ) (hG : Continuous G)
    (hfin : ∀ a b : ℝ, 0 < a → ∀ᶠ i in l, μ i (Ico a b) < ⊤)
    (hlim : ∀ a b : ℝ, 0 < a → a ≤ b → Tendsto (fun i => (μ i).real (Ico a b)) l (𝓝 (G b - G a)))
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    Tendsto (fun i => ∫ x, φ x ∂μ i) l (𝓝 (∫ x, φ x ∂G.measure)) := by
  obtain ⟨a, b, ha, hab, hsub⟩ : ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport φ ⊆ Ico a b := by
    rcases (tsupport φ).eq_empty_or_nonempty with h | h
    · exact ⟨1, 2, one_pos, one_lt_two, by simp [h]⟩
    · have hK : IsCompact (tsupport φ) := hc
      have h1 := hK.sInf_mem h
      have h2 := hK.sSup_mem h
      have h0 : 0 < sInf (tsupport φ) := hs h1
      have hle : sInf (tsupport φ) ≤ sSup (tsupport φ) := le_csSup hK.bddAbove h1
      refine ⟨sInf (tsupport φ), sSup (tsupport φ) + 1, h0, by linarith, fun x hx => ?_⟩
      exact ⟨csInf_le hK.bddBelow hx, lt_of_le_of_lt (le_csSup hK.bddAbove hx) (lt_add_one _)⟩
  have hzero : ∀ x ∉ Ico a b, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
  have hGm : ∀ c d : ℝ, c ≤ d → G.measure.real (Ico c d) = G d - G c := by
    intro c d hcd
    have e : ∀ z : ℝ, Function.leftLim G z = G z := fun z => hG.continuousAt.continuousWithinAt.leftLim_eq
    rw [measureReal_def, G.measure_Ico, e, e, ENNReal.toReal_ofReal (sub_nonneg.2 (G.mono hcd))]
  have hfinG : G.measure (Ico a b) < ⊤ := by rw [G.measure_Ico]; exact ENNReal.ofReal_lt_top
  set M := G b - G a with hM
  have hM0 : 0 ≤ M := sub_nonneg.2 (G.mono hab.le)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (4 * (M + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hu : UniformContinuous φ := hφ.uniformContinuous_of_tendsto_cocompact (x := 0) hc.is_zero_at_infty
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1 hu δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / η)
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos (sub_pos.2 hab) hη) hn
  set d := (b - a) / n with hd
  have hd0 : 0 < d := div_pos (sub_pos.2 hab) hn0
  have hdη : d < η := by
    rw [hd, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hη] at hn
    linarith
  set y : ℕ → ℝ := fun k => a + k * d with hy
  have hymono : Monotone y := fun i j hij => by
    have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    have := mul_le_mul_of_nonneg_right this hd0.le
    simp only [hy]; linarith
  have hy0 : y 0 = a := by simp [hy]
  have hyn : y n = b := by
    have : (n : ℝ) * d = b - a := by rw [hd]; field_simp
    simp only [hy]; linarith
  have hya : ∀ k, a ≤ y k := fun k => hy0 ▸ hymono (Nat.zero_le k)
  have hsubk : ∀ k < n, Ico (y k) (y (k + 1)) ⊆ Ico a b := fun k hk =>
    Ico_subset_Ico (hya k) (hyn ▸ hymono (Nat.succ_le_of_lt hk))
  set s : ℝ → ℝ := fun x => ∑ k ∈ Finset.range n, (Ico (y k) (y (k + 1))).indicator (fun _ => φ (y k)) x with hsdef
  have happ : ∀ x, ‖φ x - s x‖ ≤ (Ico a b).indicator (fun _ => δ) x := by
    intro x
    by_cases hx : x ∈ Ico a b
    · have h1 : 0 ≤ (x - a) / d := div_nonneg (by linarith [hx.1]) hd0.le
      set k := ⌊(x - a) / d⌋₊ with hk
      have hk1 : (k : ℝ) * d ≤ x - a := (le_div_iff₀ hd0).1 (Nat.floor_le h1)
      have hk2 : x - a < (k + 1) * d := (div_lt_iff₀ hd0).1 (Nat.lt_floor_add_one _)
      have hxk : x ∈ Ico (y k) (y (k + 1)) := by
        refine ⟨by simp only [hy]; linarith, ?_⟩
        simp only [hy]; push_cast; linarith
      have hkn : k < n := by
        by_contra h
        have : y n ≤ y k := hymono (not_lt.1 h)
        rw [hyn] at this
        exact absurd hx.2 (not_lt.2 (this.trans hxk.1))
      have hsx : s x = φ (y k) := by
        rw [hsdef]
        refine (Finset.sum_eq_single k (fun j _ hj => ?_) fun h => absurd (Finset.mem_range.2 hkn) h).trans
          (indicator_of_mem hxk _)
        refine indicator_of_notMem (fun hxj => ?_) _
        rcases lt_or_gt_of_ne hj with h | h
        · exact absurd hxj.2 (not_lt.2 ((hymono (Nat.succ_le_of_lt h)).trans hxk.1))
        · exact absurd hxk.2 (not_lt.2 ((hymono (Nat.succ_le_of_lt h)).trans hxj.1))
      rw [hsx, indicator_of_mem hx, ← dist_eq_norm]
      refine (hη' ?_).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hxk.1])]
      have : y (k + 1) = y k + d := by simp only [hy]; push_cast; ring
      linarith [hxk.2]
    · have hsx : s x = 0 := by
        rw [hsdef]
        exact Finset.sum_eq_zero fun k hk => indicator_of_notMem (fun h => hx (hsubk k (Finset.mem_range.1 hk) h)) _
      rw [hsx, hzero x hx, indicator_of_notMem hx]
      simp
  -- integrals of the step function and the error, for any measure finite on `[a,b)`
  have hstep : ∀ ν : Measure ℝ, ν (Ico a b) < ⊤ →
      ∫ x, s x ∂ν = ∑ k ∈ Finset.range n, ν.real (Ico (y k) (y (k + 1))) * φ (y k) ∧
        ‖(∫ x, φ x ∂ν) - ∫ x, s x ∂ν‖ ≤ ν.real (Ico a b) * δ := by
    intro ν hν
    have hint : ∀ k ∈ Finset.range n, Integrable ((Ico (y k) (y (k + 1))).indicator fun _ => φ (y k)) ν := by
      intro k hk
      refine (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const ?_)
      exact ((measure_mono (hsubk k (Finset.mem_range.1 hk))).trans_lt hν).ne
    have hsint : Integrable s ν := integrable_finset_sum _ hint
    have hδint : Integrable ((Ico a b).indicator fun _ => δ) ν :=
      (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const hν.ne)
    have hdint : Integrable (fun x => φ x - s x) ν :=
      hδint.mono' (hφ.aestronglyMeasurable.sub hsint.aestronglyMeasurable) (ae_of_all _ happ)
    have hφint : Integrable φ ν := (hdint.add hsint).congr (ae_of_all _ fun x => sub_add_cancel _ _)
    refine ⟨?_, ?_⟩
    · rw [hsdef]
      rw [integral_finset_sum _ hint]
      exact Finset.sum_congr rfl fun k _ => by rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    · rw [← integral_sub hφint hsint]
      refine (norm_integral_le_of_norm_le hδint (ae_of_all _ happ)).trans_eq ?_
      rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
  have hsum : Tendsto (fun i => ∑ k ∈ Finset.range n, (μ i).real (Ico (y k) (y (k + 1))) * φ (y k)) l
      (𝓝 (∑ k ∈ Finset.range n, G.measure.real (Ico (y k) (y (k + 1))) * φ (y k))) := by
    refine tendsto_finset_sum _ fun k _ => Tendsto.mul_const _ ?_
    rw [hGm _ _ (hymono k.le_succ)]
    exact hlim _ _ (ha.trans_le (hya k)) (hymono k.le_succ)
  have hmass : ∀ᶠ i in l, (μ i).real (Ico a b) < M + 1 :=
    (hlim a b ha hab.le).eventually_lt_const (lt_add_one M)
  filter_upwards [hfin a b ha, hmass, Metric.tendsto_nhds.1 hsum (ε / 4) (by positivity)] with i hi hm hsi
  have h1 := hstep (μ i) hi
  have h2 := hstep G.measure hfinG
  rw [← h1.1, ← h2.1] at hsi
  have e1 : (μ i).real (Ico a b) * δ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_right hm.le hδ.le).trans_eq ?_
    rw [hδdef]; field_simp
  have e2 : G.measure.real (Ico a b) * δ ≤ ε / 4 := by
    rw [hGm a b hab.le]
    refine (mul_le_mul_of_nonneg_right (show M ≤ M + 1 by linarith) hδ.le).trans_eq ?_
    rw [hδdef]; field_simp
  have k1 := h1.2.trans e1
  have k2 := h2.2.trans e2
  rw [← dist_eq_norm] at k1 k2
  calc dist (∫ x, φ x ∂μ i) (∫ x, φ x ∂G.measure)
      ≤ dist (∫ x, φ x ∂μ i) (∫ x, s x ∂μ i) + dist (∫ x, s x ∂μ i) (∫ x, s x ∂G.measure)
        + dist (∫ x, s x ∂G.measure) (∫ x, φ x ∂G.measure) := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm (∫ x, s x ∂G.measure)]; linarith

end MoT.N14
