import MoT.Num.N23_4Mixing
import MoT.Num.N23_4Moments
import MoT.Num.N23_4Scale
import IGBlueprint.Lib.N29_2ClosedE

/-! # Proposition 23.4 (e): `n23_4_mixing` from three premises

The curve is the image of the whole-plane field, on which the dilation by two is mixing (24.4). That dilation shrinks the
curve by the factor `1/2`; mixing is turned round to get the factor `2`. The premises are the rotation invariance and the
dilation invariance of the law and the second moment of the diameter. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open IGBlueprint

namespace MoT.N23.Erg

lemma scale_inv (c : Contour) : scale 2 (scale (1 / 2) c) = c := by
  cases c with
  | mk η =>
    refine congrArg Contour.mk (funext fun t => ?_)
    change ((2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * η (t / 2 ^ 2 / (1 / 2) ^ 2)) = η t
    rw [← mul_assoc, ← Complex.ofReal_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Complex.ofReal_one, one_mul]
    congr 1
    ring

lemma measurable_scale {a : ℝ} (ha : a ≠ 0) : Measurable (scale a) := by
  have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  refine Iso.measurable_contour _ (fun t => (Iso.measurable_eta _).const_mul _) fun c =>
    ⟨fun hc => ?_, fun hc => continuous_const.mul (hc.comp (continuous_id.div_const _))⟩
  have h' := (continuous_const (y := (a : ℂ)⁻¹)).mul (hc.comp (continuous_id.mul (continuous_const (y := a ^ 2))))
  refine h'.congr fun t => ?_
  simp [scale, inv_mul_cancel_left₀ hne, ha]

/-- **`n23_4_mixing` from the invariances of the law and the second moment.** -/
theorem mixing_of_premises {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hrot : ∀ θ : ℝ, (Sfc.curveLaw γ).map (Sfc.rotate θ) = Sfc.curveLaw γ)
    (hscale : ∀ a : ℝ, 0 < a → (Sfc.curveLaw γ).map (scale a) = Sfc.curveLaw γ)
    (hmom : ∫⁻ c, ENNReal.ofReal (Metric.diam (c.interval 0 1) ^ 2) ∂Sfc.curveLaw γ < ⊤) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ, Tendsto (fun n : ℕ => eLpNorm (fun c : Contour =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ⟪v, (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹⟫ ^ 2 - κ * ‖v‖ ^ 2) 1
      (Sfc.curveLaw γ)) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have hr : (IGBlueprint.Lib.N28_4Fin.sd (γ ^ 2)).r = period (γ ^ 2) :=
    (IGBlueprint.Lib.N29_11Fin.sd_r hk).symm ▸ rfl
  set p : Seed := IGBlueprint.Lib.N28_4Fin.sd (γ ^ 2) with hp
  have hg : p.good := IGBlueprint.Lib.PlaneTurn.flow_good hk
  have hQ : IsProbabilityMeasure (wpField p.r) := (IGBlueprint.Lib.N21_2.wpField_isWP _ hg).1
  have hmixF := IGBlueprint.Lib.N29_2Closed.wpField_mixing_of_joint hg (IGBlueprint.Lib.N24_5.Closed.n24_4 p hg)
  have hD : Measurable (dyadicField p) :=
    IGBlueprint.Lib.N24_5.measurable_inChart_scale (IGBlueprint.Lib.N21_2.seed_r_pos hg) two_ne_zero _
  have hT : MeasurePreserving (dyadicField p) (wpField p.r) (wpField p.r) := ⟨hD, hmixF.1.2⟩
  have hF : ∀ (r : ℝ) (e : r = period (γ ^ 2)),
      Measurable (fun H : WPField r => planeContour (γ ^ 2) (e ▸ H)) ∧
        (wpField r).map (fun H : WPField r => planeContour (γ ^ 2) (e ▸ H)) = Sfc.curveLaw γ := by
    intro r e
    subst e
    exact ⟨(IGBlueprint.n32_2 _ hk).1.1, rfl⟩
  obtain ⟨hFm, hlaw⟩ := hF p.r hr
  set F : WPField p.r → Contour := fun H => planeContour (γ ^ 2) (hr ▸ H) with hFdef
  have hFT : ∀ᵐ H ∂wpField p.r, F (dyadicField p H) = scale (1 / 2) (F H) :=
    MoT.N23.planeContour_dyadicField hγ hr
  have hit : ∀ n : ℕ, ∀ᵐ H ∂wpField p.r, F ((dyadicField p)^[n] H) = (scale (1 / 2))^[n] (F H) := by
    intro n
    have h1 : ∀ j, ∀ᵐ H ∂wpField p.r, F (dyadicField p ((dyadicField p)^[j] H))
        = scale (1 / 2) (F ((dyadicField p)^[j] H)) := fun j => (hT.iterate j).quasiMeasurePreserving.ae hFT
    filter_upwards [ae_all_iff.2 h1] with H hH
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hH n, ih, Function.iterate_succ_apply' (scale (1 / 2))]
  have hS : Measurable (scale (1 / 2)) := measurable_scale (by norm_num)
  have hS2 : Measurable (scale 2) := measurable_scale two_ne_zero
  have hinv : ∀ n : ℕ, Function.LeftInverse ((scale 2)^[n]) ((scale (1 / 2))^[n]) := fun n =>
    Function.LeftInverse.iterate scale_inv n
  have hmix : ∀ A B : Set Contour, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => (Sfc.curveLaw γ).real (A ∩ ((scale 2)^[n]) ⁻¹' B)) atTop
        (𝓝 ((Sfc.curveLaw γ).real A * (Sfc.curveLaw γ).real B)) := by
    intro A B hA hB
    have hsw : ∀ n : ℕ, (Sfc.curveLaw γ).real (A ∩ ((scale 2)^[n]) ⁻¹' B)
        = (wpField p.r).real (F ⁻¹' B ∩ (dyadicField p)^[n] ⁻¹' (F ⁻¹' A)) := by
      intro n
      have h1 : MeasurePreserving ((scale (1 / 2))^[n]) (Sfc.curveLaw γ) (Sfc.curveLaw γ) :=
        MeasurePreserving.iterate ⟨hS, hscale _ (by norm_num)⟩ n
      have hm : MeasurableSet (A ∩ ((scale 2)^[n]) ⁻¹' B) := hA.inter (hB.preimage (hS2.iterate n))
      have e1 : ((scale (1 / 2))^[n]) ⁻¹' (A ∩ ((scale 2)^[n]) ⁻¹' B)
          = B ∩ ((scale (1 / 2))^[n]) ⁻¹' A := by
        ext c
        simp only [mem_preimage, mem_inter_iff, hinv n c]
        exact and_comm
      have hm' : MeasurableSet (B ∩ ((scale (1 / 2))^[n]) ⁻¹' A) := hB.inter (hA.preimage (hS.iterate n))
      rw [measureReal_def, ← h1.measure_preimage hm.nullMeasurableSet, e1, ← hlaw,
        Measure.map_apply hFm hm', ← measureReal_def]
      refine measureReal_congr ?_
      filter_upwards [hit n] with H hH
      change (F H ∈ B ∧ (scale (1 / 2))^[n] (F H) ∈ A) = (F H ∈ B ∧ F ((dyadicField p)^[n] H) ∈ A)
      rw [hH]
    have hA' : (Sfc.curveLaw γ).real A = (wpField p.r).real (F ⁻¹' A) := by
      rw [← hlaw, measureReal_def, Measure.map_apply hFm hA, ← measureReal_def]
    have hB' : (Sfc.curveLaw γ).real B = (wpField p.r).real (F ⁻¹' B) := by
      rw [← hlaw, measureReal_def, Measure.map_apply hFm hB, ← measureReal_def]
    rw [hA', hB', mul_comm]
    exact (hmixF.2 _ _ (hB.preimage hFm) (hA.preimage hFm)).congr fun n => (hsw n).symm
  exact mixing_of_covariance hγ hrot hscale hmom (P := Sfc.curveLaw γ) (T := scale 2)
    ⟨hS2, hscale 2 two_pos⟩ hmix measurable_id Measure.map_id (Eventually.of_forall fun _ => rfl)

/-- **`n23_4_mixing` from the two invariances of the law**, the second moment being `n23_4_moments`. -/
theorem mixing_of_invariances {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hrot : ∀ θ : ℝ, (Sfc.curveLaw γ).map (Sfc.rotate θ) = Sfc.curveLaw γ)
    (hscale : ∀ a : ℝ, 0 < a → (Sfc.curveLaw γ).map (scale a) = Sfc.curveLaw γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ, Tendsto (fun n : ℕ => eLpNorm (fun c : Contour =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ⟪v, (2 : ℝ) ^ j • c.η ((4 : ℝ) ^ j)⁻¹⟫ ^ 2 - κ * ‖v‖ ^ 2) 1
      (Sfc.curveLaw γ)) atTop (𝓝 0) :=
  mixing_of_premises hγ hrot hscale (MoT.N23.n23_4_moments γ hγ 2)

end MoT.N23.Erg
