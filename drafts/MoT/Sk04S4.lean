import MoT.SRO3
import MoT.Anc4Def

/-!
# 4.S4, the rest: the sphere measure is `σ`-finite, the maps with maximum zero are measurable

`SRO3` proves the obligations of `SrfOpen.lean`. The disintegrations (4.C3) and `anc_4_text_sphere` need in addition what is here, with the same proofs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk04

open MoT.S06O2 MoT.S03F1 MoT.SRO3

/-- The bead with maximum zero is a measurable function of its data, half-plane (`v = 2`) and plane (`v = 1`). -/
theorem aemeasurable_maxZero {U : Window} (G : ℂ → ℂ → ℝ) (γ : ℝ) {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    AEMeasurable (fun p => beadOf γ c (U := U) v (p, 0)) (fieldSample U G) :=
  aemeasurable_radField (X := fun p : TwoSided × Fld U => fun x => 0 + hat v c p.1 x) γ
    (measurable_const.add ((measurable_hat v c).comp (measurable_fst.fst.prodMk measurable_snd))) measurable_snd
    ((ae_good_sample G).mono fun _ h => GoodPath.add_const (hat_good hv c h) _)

theorem exists_unit_test_plane : ∃ φ : Test (⊤ : Window), (∀ z, 0 ≤ φ z) ∧ ∫ z, φ z = 1 := by
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  exact ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, fun _ _ => trivial⟩,
    fun z => β.nonneg_normed z, β.integral_normed⟩

theorem sphereOf_le (γ c : ℝ) {φ : Test (⊤ : Window)} (h0 : ∀ z, 0 ≤ φ z) (h1 : ∫ z, φ z = 1)
    {p : (TwoSided × PlaneField) × ℝ} (hp : GoodTwo p.1.1) :
    beadOf γ c 1 p φ ≤ p.1.2 φ + (p.2 + ∫ z, rad γ (fun _ => 0) z * φ z) := by
  have hg : GoodPath fun x => p.2 + hat 1 c p.1.1 x := GoodPath.add_const (hat_good (by norm_num) c hp) _
  have hz : GoodPath fun _ : ℝ => (0 : ℝ) := ⟨continuous_const, 0, le_rfl, fun x => by simp⟩
  have e : beadOf γ c 1 p φ = p.1.2 φ + ∫ z, rad γ (fun x => p.2 + hat 1 c p.1.1 x) z * φ z :=
    radField_eval γ hg _ _
  have i1 : Integrable fun z => p.2 * φ z := (integrable_test φ).const_mul _
  have e2 : p.2 + ∫ z, rad γ (fun _ => 0) z * φ z = ∫ z, (p.2 * φ z + rad γ (fun _ => 0) z * φ z) := by
    rw [integral_add i1 (integrable_rad γ hz φ), integral_const_mul, h1, mul_one]
  rw [e, e2]
  refine add_le_add_right (integral_mono (integrable_rad γ hg φ) (i1.add (integrable_rad γ hz φ)) fun z => ?_) _
  show rad γ (fun x => p.2 + hat 1 c p.1.1 x) z * φ z ≤ p.2 * φ z + rad γ (fun _ => 0) z * φ z
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 z)
  unfold rad
  linarith [hat_nonpos 1 c p.1.1 (Real.log ‖z‖)]

theorem sphere_lt_top (γ : ℝ) {W : ℝ} (hc : 0 < coneDrift γ W) {φ : Test (⊤ : Window)} (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∫ z, φ z = 1) (r : ℝ) : sphereField γ W {h | r < h φ} < ⊤ := by
  have hm : Measurable fun h : PlaneField => h φ := LQGMetric.measurable_distOn_apply φ
  set c := coneDrift γ W
  set K := ∫ z, rad γ (fun _ => 0) z * φ z with hK
  let S : Set ((TwoSided × PlaneField) × ℝ) := {p | r - K - p.1.2 φ ≤ p.2}
  have hS : MeasurableSet S := measurableSet_le (measurable_const.sub (hm.comp measurable_fst.snd)) measurable_snd
  have hG : IsGaussField ⊤ latC (gaussField ⊤ latC) := by
    have H := S03F3.latC_exists
    unfold gaussField; rw [dite_eq_left H]; exact H.choose_spec
  unfold sphereField
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_beadOf latC γ (by norm_num) c) (measurableSet_lt measurable_const hm)]
  refine (measure_mono_ae (t := S) ?_).trans_lt ?_
  · filter_upwards [ae_good_bead (U := ⊤) latC 1 c] with p hp h
    have h2 : r < beadOf γ c 1 p φ := h
    have h3 := sphereOf_le γ c h0 h1 hp
    show r - K - p.1.2 φ ≤ p.2
    linarith
  · rw [Measure.prod_apply hS]
    have e : ∀ p : TwoSided × PlaneField, maxInt 1 c (Prod.mk p ⁻¹' S) =
        ENNReal.ofReal (Real.exp (2 * c * (K - r))) * ENNReal.ofReal (Real.exp (2 * c * p.2 φ)) := fun p => by
      have : Prod.mk p ⁻¹' S = Ici (r - K - p.2 φ) := rfl
      rw [this, maxInt_Ici one_pos hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    simp_rw [e]
    have hm2 : Measurable fun h : PlaneField => ENNReal.ofReal (Real.exp (2 * c * h φ)) :=
      ((hm.const_mul (2 * c)).exp).ennreal_ofReal
    have hm3 : Measurable fun p : TwoSided × PlaneField => ENNReal.ofReal (Real.exp (2 * c * p.2 φ)) := hm2.comp measurable_snd
    rw [lintegral_const_mul _ hm3]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    unfold fieldSample
    rw [lintegral_prod _ hm3.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact lintegral_exp_pair hG φ (2 * c)

/-- The sphere measure is `σ`-finite (first clause of `anc_4_text_sphere`). -/
theorem sigmaFinite_sphereField {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : SigmaFinite (sphereField γ W) := by
  have hc : 0 < coneDrift γ W := div_pos hW (by have := hγ.1; positivity)
  obtain ⟨φ, h0, h1⟩ := exists_unit_test_plane
  refine ⟨⟨⟨fun n : ℕ => {h : PlaneField | -(n : ℝ) < h φ}, fun _ => trivial, fun n => sphere_lt_top γ hc h0 h1 _, ?_⟩⟩⟩
  refine eq_univ_of_forall fun h => mem_iUnion.2 ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (-(h φ))
  exact ⟨n, by show -(n : ℝ) < h φ; linarith⟩

end MoT.Sk04
