import MoT.S24N8AB

/-!
# 24.N7 (c), part C: the bead measure times the shift is `Λ_a`

Part B gives the law of the path to the right of zero. Both measures are invariant under shifts, so the laws to the right of `-T` agree for every `T`;
on `{X_0 > r}` both are finite, so they agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24N8A

open MoT.Anc MoT.S04B2 MoT.S04L1 MoT.Pf.S24_N7

variable {G : HalfPath → ℝ≥0∞}

/-- The path seen from the shift. -/
def sft (a : ℝ) (q : (TwoSided × ℝ) × ℝ) : C(ℝ, ℝ) := shiftC q.2 (pth a q.1)

theorem measurable_sft (a : ℝ) : Measurable (sft a) :=
  measurable_shift2.comp (((measurable_pth a).comp measurable_fst).prodMk measurable_snd)

/-- The bead measure times Lebesgue measure of the shift. -/
def nu (a : ℝ) : Measure C(ℝ, ℝ) := ((excM 2 a).prod volume).map (sft a)

theorem nu_lint (a : ℝ) {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ X, F X ∂nu a = ∫⁻ q, (∫⁻ s, F (shiftC s (pth a q))) ∂excM 2 a := by
  have h : Measurable fun q => F (sft a q) := hF.comp (measurable_sft a)
  unfold nu
  rw [lintegral_map hF (measurable_sft a), lintegral_prod _ h.aemeasurable]
  rfl

theorem nu_shift (a c : ℝ) : (nu a).map (shiftC c) = nu a := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFs : Measurable fun X => F (shiftC c X) := hF.comp (meas_shiftC c)
  rw [lintegral_map hF (meas_shiftC c), nu_lint a hFs, nu_lint a hF]
  refine lintegral_congr fun q => ?_
  simp only [shift_shift]
  exact lintegral_add_left_eq_self (fun s => F (shiftC s (pth a q))) c

theorem lift_shift {a : ℝ} (ha : 0 < a) (c : ℝ) : (liftLaw a).map (shiftC c) = liftLaw a := by
  have h := n7_shift a ha c
  have e : (fun X : C(ℝ, ℝ) => toR fun t => X (t + c)) = shiftC c := funext fun X => toR_coe (shiftC c X)
  rwa [e] at h

/-- The two measures above `r`, to the right of zero. -/
theorem cut_eq {a : ℝ} (ha : 0 < a) (r : ℝ) (hG : Measurable G) : ∫⁻ X, cut r G X ∂nu a = ∫⁻ X, cut r G X ∂liftLaw a := by
  rw [nu_lint a (measurable_cut r hG), lift_half r hG, ← exc_half ha r hG]
  rfl

/-- The whole laws to the right of zero. -/
theorem half_eq {a : ℝ} (ha : 0 < a) (hG : Measurable G) : ∫⁻ X, G (half X) ∂nu a = ∫⁻ X, G (half X) ∂liftLaw a := by
  have e : ∀ X, G (half X) = ⨆ n : ℕ, cut (-(n : ℝ)) G X := fun X => by
    obtain ⟨n, hn⟩ := exists_nat_gt (-(X 0))
    refine le_antisymm (le_iSup_of_le n (le_of_eq (ite_eq_left (by linarith)).symm)) (iSup_le fun m => ?_)
    unfold cut; split_ifs <;> simp
  have hm : Monotone fun n : ℕ => cut (-(n : ℝ)) G := fun m n hmn X => by
    have h : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    show cut _ G X ≤ cut _ G X
    unfold cut
    by_cases h1 : -(m : ℝ) < X 0
    · rw [ite_eq_left h1, ite_eq_left (by linarith)]
    · rw [ite_eq_right h1]; exact zero_le
  simp only [e]
  rw [lintegral_iSup (fun n => measurable_cut _ hG) hm, lintegral_iSup (fun n => measurable_cut _ hG) hm]
  exact iSup_congr fun n => cut_eq ha _ hG

/-- The laws to the right of `-T`. -/
theorem window_eq {a : ℝ} (ha : 0 < a) (T : ℝ) (hG : Measurable G) :
    ∫⁻ X, G (half (shiftC (-T) X)) ∂nu a = ∫⁻ X, G (half (shiftC (-T) X)) ∂liftLaw a := by
  have h : Measurable fun X => G (half X) := hG.comp measurable_half
  have h1 := lintegral_map (μ := nu a) h (meas_shiftC (-T))
  have h2 := lintegral_map (μ := liftLaw a) h (meas_shiftC (-T))
  rw [nu_shift] at h1
  rw [lift_shift ha] at h2
  rw [← h1, ← h2]
  exact half_eq ha hG

def above (r : ℝ) : Set C(ℝ, ℝ) := {X | r < X 0}

theorem measurableSet_above (r : ℝ) : MeasurableSet (above r) := measurableSet_lt measurable_const (continuous_eval_const (0 : ℝ)).measurable

theorem above_fin {a : ℝ} (ha : 0 < a) (r : ℝ) : liftLaw a (above r) < ⊤ := by
  have m0 : Measurable fun X : C(ℝ, ℝ) => X 0 := (continuous_eval_const (0 : ℝ)).measurable
  have h : liftLaw a (above r) = ((liftLaw a).map fun X => X 0) (Ioi r) := (Measure.map_apply m0 measurableSet_Ioi).symm
  have hi : IntegrableOn (fun u : ℝ => a⁻¹ * Real.exp (-(a * u))) (Ioi r) := by
    have := (integrableOn_exp_mul_Ioi (by linarith : -a < 0) r)
    refine IntegrableOn.congr_fun (Integrable.const_mul this a⁻¹) (fun u _ => ?_) measurableSet_Ioi
    simp only [neg_mul]
  rw [h, n7_value a ha, expLift, withDensity_apply _ measurableSet_Ioi]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => by positivity)).1 hi.2

/-- Finitely many times, on `{X_0 > r}`. -/
theorem fdd_eq {a : ℝ} (ha : 0 < a) (r : ℝ) (I : Finset ℝ) {A : Set (I → ℝ)} (hA : MeasurableSet A) :
    nu a ({X | (fun i : I => X i) ∈ A} ∩ above r) = liftLaw a ({X | (fun i : I => X i) ∈ A} ∩ above r) := by
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ ∀ i ∈ I, 0 ≤ i + T := by
    obtain ⟨M, hM⟩ := I.finite_toSet.bddBelow
    exact ⟨|M|, abs_nonneg _, fun i hi => by have := hM hi; have := neg_abs_le M; linarith⟩
  have ev (t : ℝ≥0) : Measurable fun w : HalfPath => w t := (continuous_eval_const t).measurable
  set B : Set HalfPath := {w | (fun i : I => w ((i : ℝ) + T).toNNReal) ∈ A} ∩ {w | r < w T.toNNReal} with hB
  have mB : MeasurableSet B :=
    ((measurable_pi_iff.2 fun i : I => ev ((i : ℝ) + T).toNNReal) hA).inter (measurableSet_lt measurable_const (ev _))
  have e : ∀ X : C(ℝ, ℝ), half (shiftC (-T) X) ∈ B ↔ X ∈ {X : C(ℝ, ℝ) | (fun i : I => X i) ∈ A} ∩ above r := fun X => by
    have h1 : ∀ t : ℝ, 0 ≤ t + T → half (shiftC (-T) X) (t + T).toNNReal = X t := fun t ht => by
      show X (((t + T).toNNReal : ℝ) + -T) = X t
      rw [Real.coe_toNNReal _ ht, add_neg_cancel_right]
    have h2 : (fun i : I => half (shiftC (-T) X) ((i : ℝ) + T).toNNReal) = fun i : I => X i := funext fun i => h1 i (hT i i.2)
    have h3 := h1 0 (by linarith)
    rw [zero_add] at h3
    show (fun i : I => half (shiftC (-T) X) ((i : ℝ) + T).toNNReal) ∈ A ∧ r < half (shiftC (-T) X) T.toNNReal ↔ _
    rw [h2, h3]; rfl
  have mS : MeasurableSet ({X : C(ℝ, ℝ) | (fun i : I => X i) ∈ A} ∩ above r) :=
    ((measurable_pi_iff.2 fun i : I => (continuous_eval_const (i : ℝ)).measurable) hA).inter (measurableSet_above r)
  have h := window_eq ha T (G := B.indicator 1) (measurable_one.indicator mB)
  have e2 : (fun X : C(ℝ, ℝ) => B.indicator (1 : HalfPath → ℝ≥0∞) (half (shiftC (-T) X))) =
      ({X : C(ℝ, ℝ) | (fun i : I => X i) ∈ A} ∩ above r).indicator 1 := by
    funext X
    by_cases h : half (shiftC (-T) X) ∈ B
    · rw [indicator_of_mem h, indicator_of_mem ((e X).1 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((e X).2 h')]
  rw [e2, lintegral_indicator_one mS, lintegral_indicator_one mS] at h
  exact h

theorem nu_eq {a : ℝ} (ha : 0 < a) : nu a = liftLaw a := by
  have hc : Measurable fun f : C(ℝ, ℝ) => (f : ℝ → ℝ) := measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  have key : ∀ r, (nu a).restrict (above r) = (liftLaw a).restrict (above r) := fun r => by
    have f2 : IsFiniteMeasure ((liftLaw a).restrict (above r)) := ⟨by rw [Measure.restrict_apply_univ]; exact above_fin ha r⟩
    refine ext_coe (IsProjectiveLimit.unique
      (P := fun I : Finset ℝ => ((liftLaw a).restrict (above r)).map fun X (i : I) => X i) (fun I => ?_) fun I => ?_)
    · have hI : Measurable fun X : C(ℝ, ℝ) => fun i : I => X i := measurable_pi_iff.2 fun i : I => (continuous_eval_const (i : ℝ)).measurable
      rw [Measure.map_map (Finset.measurable_restrict I) hc]
      ext A hA
      refine (Measure.map_apply hI hA).trans ?_
      rw [Measure.map_apply hI hA, Measure.restrict_apply (hI hA), Measure.restrict_apply (hI hA)]
      exact fdd_eq ha r I hA
    · rw [Measure.map_map (Finset.measurable_restrict I) hc]; rfl
  have hu : ⋃ n : ℕ, above (-(n : ℝ)) = univ := eq_univ_of_forall fun X => by
    obtain ⟨n, hn⟩ := exists_nat_gt (-(X 0))
    exact mem_iUnion.2 ⟨n, by show -(n : ℝ) < X 0; linarith⟩
  have := Measure.restrict_iUnion_congr.2 fun n : ℕ => key (-(n : ℝ))
  rwa [hu, Measure.restrict_univ, Measure.restrict_univ] at this

/-- **24.N7 (c)**: the radial part of the bead measure (`4.B2`: maximum `m` with density `a e^{-am} dm`, two independent copies of `m - R^{2,a}`), times
Lebesgue measure of the shift, is the lifted measure `Λ_a`. -/
theorem n7_bead (a : ℝ) (ha : 0 < a) :
    HasLawOn ((excM 2 a).prod volume) (fun q => toR fun t => exc 2 a q.1 (t + q.2)) (liftLaw a) := by
  have h : sft a =ᵐ[(excM 2 a).prod volume] fun q => toR fun t => exc 2 a q.1 (t + q.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (exc_pth ha)] with q hq
    rw [hq]
    exact (toR_coe (shiftC q.2 (pth a q.1))).symm
  exact ⟨(measurable_sft a).aemeasurable.congr h, (Measure.map_congr h).symm.trans (nu_eq ha)⟩

end MoT.S24N8A
