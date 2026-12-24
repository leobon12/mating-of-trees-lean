import MoT.S02C12A
import MoT.S02C12B
import MoT.Pf.S01_A5

/-!
# 2.C12: Lemma 2.5 of the text (a quantifier at a gap opening), PROVED

Almost surely, simultaneously for `s ∈ F` and `t > s`: `t ∈ F` if and only if `t` has no ancestor in `(s,t)`. The type is that of
`MoT.Lev.lemma_2_5`. All correlations `-1 < ρ < 1` are treated at once: read backwards from a rational time, either records
exist and accumulate, or there are none (`S02C12A`). Theorem 2.4 is not used.
-/

set_option autoImplicit false
noncomputable section

namespace MoT.S02C12

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MoT.Lev MoT.Pf.S02_C0

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}
  {Z : ℝ≥0 → Ω → ℝ × ℝ}

omit [IsProbabilityMeasure P] in
/-- Almost surely the minima of a coordinate over disjoint intervals with ends in the dense sequence differ. -/
lemma ae_minNe (hσ : 0 < σ) (hZ : IsPlanarBM σ ρ Z P) (b : Bool) : ∀ᵐ ω ∂P, MinNe fun t => cr b (Z t ω) := by
  have hB : IsBrownianReal (fun t ω => σ⁻¹ * cr b (Z t ω)) P := by
    have hg : IsGaussianProcess (fun t ω => σ⁻¹ * cr b (Z t ω)) P :=
      hZ.gauss.of_isGaussianProcess fun t => ⟨{t},
        σ⁻¹ • (cr b).comp (ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩), fun ω => rfl⟩
    refine { toIsPreBrownianReal := hg.isPreBrownianReal_of_covariance (fun t => ?_) (fun s t hst => ?_), cont := ?_ }
    · rw [integral_const_mul, mean_cr hZ, mul_zero]
    · rw [covariance_const_mul_left, covariance_const_mul_right, cov_cr hZ, min_eq_left (NNReal.coe_le_coe.2 hst)]
      have := hσ.ne'
      cases b <;> simp [kc] <;> field_simp
    · exact hZ.cont.mono fun ω h => continuous_const.mul ((cr b).continuous.comp h)
  simp only [MinNe, ae_all_iff, eventually_imp_distrib_left]
  intro i j k hij hjk
  filter_upwards [MoT.Pf.S01_A5.min_ne_of_disjoint_real hB (a := 0) zero_le hij hjk] with ω h e
  have key : ∀ I : Set ℝ≥0, sInf ((fun t => σ⁻¹ * cr b (Z t ω)) '' I) = σ⁻¹ * sInf ((fun t => cr b (Z t ω)) '' I) := by
    intro I
    rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (inv_pos.2 hσ).le, ← image_smul, image_image]
    rfl
  exact h (by rw [key, key, e])

/-- **2.C12, Lemma 2.5.** Almost surely, simultaneously for `s ∈ F` and `t > s`: `t ∈ F` if and only if `t` has no ancestor
in `(s,t)`. -/
theorem lemma_2_5 (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ s ∈ ancFree (path Z ω), ∀ t, s < t →
      (t ∈ ancFree (path Z ω) ↔ ∀ r ∈ Ioo s t, ¬ IsAnc (path Z ω) r t) := by
  set W : ℝ≥0 → ℝ≥0 → Ω → ℝ × ℝ := fun q u ω => -(Z (max u q) ω - Z (q - min u q) ω) with hW
  have hWb : ∀ q, IsPlanarBM σ ρ (W q) P := fun q => isPlanarBM_neg (isPlanarBM_reverse hZ q)
  have hall : ∀ q, ∀ᵐ ω ∂P, (∀ t ∈ simMin (path (W q) ω), t = 0) ∨ NoIso (path (W q) ω) ∧
      (MinNe fun t => (path (W q) ω t).1) ∧ MinNe fun t => (path (W q) ω t).2 := by
    intro q
    by_cases hH : HasRec Ω P σ ρ
    · filter_upwards [simMin_no_isolated hσ hρ hH (hWb q), ae_minNe hσ (hWb q) true, ae_minNe hσ (hWb q) false]
        with ω h1 h2 h3
      exact Or.inr ⟨h1, h2, h3⟩
    · exact (no_record hH (hWb q)).mono fun ω h => Or.inl h
  filter_upwards [hZ.cont, ae_all_iff.2 fun n => hall (TopologicalSpace.denseSeq ℝ≥0 n),
    ae_all_iff.2 fun n => (hWb (TopologicalSpace.denseSeq ℝ≥0 n)).cont] with ω hc h hcW s hs t hst
  refine ⟨fun ht r hr => ht r (zero_le.trans_lt hr.1), fun hno r hr0 hr => ?_⟩
  rcases lt_trichotomy r s with h1 | rfl | h1
  · exact hs r hr0 (MoT.Pf.S02_C4.isAnc_restrict hr h1 hst.le)
  · -- `r = s` is itself the ancestor: go to a rational time `q > t` of which it is still an ancestor
    obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ((MoT.Pf.S02_C4.isAnc_iff_lt_exitAfter hc r t).1 hr).2
    obtain ⟨_, ⟨n, rfl⟩, hq1, hq2⟩ :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between (ENNReal.coe_lt_coe.1 hc1)
    set q := TopologicalSpace.denseSeq ℝ≥0 n with hq
    have hrq : IsAnc (path Z ω) r q := (MoT.Pf.S02_C4.isAnc_iff_lt_exitAfter hc r q).2
      ⟨hst.trans hq1, (ENNReal.coe_lt_coe.2 hq2).trans hc2⟩
    have hzw : ∀ u ≤ q, path (W q) ω u = path Z ω (q - u) - path Z ω q := by
      intro u hu
      simp only [path, hW, max_eq_right hu, min_eq_left hu, neg_sub]
    obtain ⟨a, ha1, ha2, ha3⟩ := exists_anc_right (hcW n) hzw (h n) hr0 hs hrq (tsub_pos_of_lt hst)
    rw [add_tsub_cancel_of_le hst.le] at ha2
    exact hno a ⟨ha1, ha2⟩ (MoT.Pf.S02_C4.isAnc_restrict ha3 ha2 hq1.le)
  · exact hno r ⟨h1, hr.1⟩ hr

end MoT.S02C12
