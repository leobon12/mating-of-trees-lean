import QuantumZipper.Proofs.Probability.TailTrivial
import MoT.S02C9B
import MoT.Pf.S02_C0b

/-!
# 2.C9, part C: sums of increments over a grid, in mean square

`IncL2 𝓕 W v P`: the increments of `W` are centred, square integrable of variance `v (t - s)`, and independent of the past.
`sum_sq`: for events `H j` known at the grid point `j`, the sum of the increments on `H j` has mean zero and second moment
`v 2^{-k} ∑ P(H j)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.S02C9

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Centred square integrable increments, independent of the past. -/
structure IncL2 (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (v : ℝ) (P : Measure Ω) : Prop where
  adapted : ∀ t, Measurable[𝓕 t] (W t)
  indep : ∀ s t, s ≤ t → Indep (𝓕 s) (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) P
  memLp : ∀ s t, s ≤ t → MemLp (fun ω => W t ω - W s ω) 2 P
  mean : ∀ s t, s ≤ t → ∫ ω, (W t ω - W s ω) ∂P = 0
  var : ∀ s t, s ≤ t → ∫ ω, (W t ω - W s ω) ^ 2 ∂P = v * ((t : ℝ) - s)

theorem incL2_coord [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P)
    (h𝓕 : IsIncrFilt 𝓕 Z P) (b : Bool) : IncL2 𝓕 (fun t ω => cr b (Z t ω)) (σ ^ 2) P where
  adapted t := (cr b).measurable.comp (h𝓕.adapted t)
  indep s t hst := by
    refine indep_of_indep_of_le_right (h𝓕.indep s) ?_
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨(fun f : ℝ≥0 → ℝ × ℝ => cr b (f (t - s))) ⁻¹' A, ((cr b).measurable.comp (measurable_pi_apply _)) hA, ?_⟩
    ext ω
    simp only [mem_preimage, map_sub, add_tsub_cancel_of_le hst]
  memLp s t _ := (memLp_cr hZ.gauss b t).sub (memLp_cr hZ.gauss b s)
  mean s t _ := by
    rw [integral_sub ((memLp_cr hZ.gauss b t).integrable one_le_two) ((memLp_cr hZ.gauss b s).integrable one_le_two),
      mean_cr hZ, mean_cr hZ, sub_zero]
  var s t hst := by
    have ht := memLp_cr hZ.gauss b t
    have hs := memLp_cr hZ.gauss b s
    have h0 : ∫ ω, (cr b (Z t ω) - cr b (Z s ω)) ∂P = 0 := by
      rw [integral_sub (ht.integrable one_le_two) (hs.integrable one_le_two), mean_cr hZ, mean_cr hZ, sub_zero]
    have h1 : kc ρ b b = 1 := by simp [kc]
    have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    rw [← variance_of_integral_eq_zero (X := fun ω => cr b (Z t ω) - cr b (Z s ω))
        (ht.sub hs).aestronglyMeasurable.aemeasurable h0, variance_fun_sub ht hs,
      ← covariance_self ht.aestronglyMeasurable.aemeasurable, ← covariance_self hs.aestronglyMeasurable.aemeasurable, cov_cr hZ,
      cov_cr hZ, cov_cr hZ, h1, min_self, min_self, min_eq_right hst']
    ring

lemma gr_mono (k : ℕ) : Monotone (gr k) := fun i j h => by
  unfold gr; gcongr

variable {W : ℝ≥0 → Ω → ℝ} {v : ℝ}

theorem sum_sq [IsProbabilityMeasure P] (h : IncL2 𝓕 W v P) (k : ℕ) {H : ℕ → Set Ω} (hH : ∀ j, MeasurableSet[𝓕 (gr k j)] (H j)) (n : ℕ) :
    Measurable[𝓕 (gr k n)] (fun ω => ∑ j ∈ Finset.range n, (H j).indicator (fun ω => dl (fun t => W t ω) k j) ω) ∧
      MemLp (fun ω => ∑ j ∈ Finset.range n, (H j).indicator (fun ω => dl (fun t => W t ω) k j) ω) 2 P ∧
      ∫ ω, ∑ j ∈ Finset.range n, (H j).indicator (fun ω => dl (fun t => W t ω) k j) ω ∂P = 0 ∧
      ∫ ω, (∑ j ∈ Finset.range n, (H j).indicator (fun ω => dl (fun t => W t ω) k j) ω) ^ 2 ∂P =
        v / 2 ^ k * ∑ j ∈ Finset.range n, P.real (H j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    set T : Ω → ℝ := fun ω => ∑ j ∈ Finset.range n, (H j).indicator (fun ω => dl (fun t => W t ω) k j) ω with hT
    set D : Ω → ℝ := fun ω => dl (fun t => W t ω) k n with hD
    have hle : gr k n ≤ gr k (n + 1) := gr_mono k n.le_succ
    have hHm : MeasurableSet (H n) := 𝓕.le _ _ (hH n)
    have hDm : Measurable[𝓕 (gr k (n + 1))] D := (h.adapted _).sub ((h.adapted _).mono (𝓕.mono hle) le_rfl)
    have hD2 : MemLp D 2 P := h.memLp _ _ hle
    have hHD : MemLp ((H n).indicator D) 2 P := hD2.indicator hHm
    have hind : ∀ {f : Ω → ℝ}, Measurable[𝓕 (gr k n)] f → IndepFun f D P := fun {f} hf => by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (h.indep _ _ hle) hf.comap_le
    have h1 : Measurable[𝓕 (gr k n)] ((H n).indicator (1 : Ω → ℝ)) :=
      (@measurable_const ℝ Ω _ (𝓕 (gr k n)) 1).indicator (hH n)
    have mean : ∀ {f : Ω → ℝ}, Measurable[𝓕 (gr k n)] f → ∫ ω, f ω * D ω ∂P = 0 := fun {f} hf => by
      rw [(hind hf).integral_fun_mul_eq_mul_integral (hf.mono (𝓕.le _) le_rfl).aestronglyMeasurable hD2.aestronglyMeasurable,
        show ∫ ω, D ω ∂P = 0 from h.mean _ _ hle, mul_zero]
    have e : ∀ ω, (H n).indicator D ω = (H n).indicator (1 : Ω → ℝ) ω * D ω := fun ω => by
      by_cases hω : ω ∈ H n <;> simp [hω]
    have hs : (fun ω => ∑ j ∈ Finset.range (n + 1), (H j).indicator (fun ω => dl (fun t => W t ω) k j) ω) =
        fun ω => T ω + (H n).indicator D ω := funext fun ω => Finset.sum_range_succ _ _
    have m0 : ∫ ω, (H n).indicator D ω ∂P = 0 := by simp only [e]; exact mean h1
    have hsq : ∫ ω, ((H n).indicator D ω) ^ 2 ∂P = v / 2 ^ k * P.real (H n) := by
      have e2 : ∀ ω, ((H n).indicator D ω) ^ 2 = (H n).indicator (1 : Ω → ℝ) ω * D ω ^ 2 := fun ω => by
        by_cases hω : ω ∈ H n <;> simp [hω]
      simp only [e2]
      have hi : IndepFun ((H n).indicator (1 : Ω → ℝ)) (fun ω => D ω ^ 2) P := (hind h1).comp measurable_id (measurable_id.pow_const 2)
      rw [hi.integral_fun_mul_eq_mul_integral (h1.mono (𝓕.le _) le_rfl).aestronglyMeasurable hD2.integrable_sq.aestronglyMeasurable,
        integral_indicator_one hHm, show ∫ ω, D ω ^ 2 ∂P = v * ((gr k (n + 1) : ℝ) - gr k n) from h.var _ _ hle]
      simp only [gr]; push_cast
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs]
      exact (i1.mono (𝓕.mono hle) le_rfl).add (hDm.indicator (𝓕.mono hle _ (hH n)))
    · rw [hs]; exact i2.add hHD
    · rw [hs, integral_add (i2.integrable one_le_two) (hHD.integrable one_le_two), i3, m0, add_zero]
    · have e3 : ∀ ω, (∑ j ∈ Finset.range (n + 1), (H j).indicator (fun ω => dl (fun t => W t ω) k j) ω) ^ 2 =
          T ω ^ 2 + 2 * (T ω * (H n).indicator D ω) + ((H n).indicator D ω) ^ 2 := fun ω => by
        rw [Finset.sum_range_succ]; ring
      have hc : ∫ ω, T ω * (H n).indicator D ω ∂P = 0 := by
        have : ∀ ω, T ω * (H n).indicator D ω = (T ω * (H n).indicator (1 : Ω → ℝ) ω) * D ω := fun ω => by rw [e]; ring
        simp only [this]
        exact mean (i1.mul h1)
      have j1 : Integrable (fun ω => T ω ^ 2) P := i2.integrable_sq
      have j2 : Integrable (fun ω => 2 * (T ω * (H n).indicator D ω)) P := (i2.integrable_mul hHD).const_mul 2
      have j3 : Integrable (fun ω => ((H n).indicator D ω) ^ 2) P := hHD.integrable_sq
      simp only [e3]
      rw [integral_add (f := fun ω => T ω ^ 2 + 2 * (T ω * (H n).indicator D ω)) (j1.add j2) j3,
        integral_add j1 j2, integral_const_mul, hc, hsq, i4,
        Finset.sum_range_succ]
      ring

end MoT.S02C9
