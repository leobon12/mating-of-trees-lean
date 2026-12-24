import MoT.Sk24tDef
import MoT.S33P1Def
import MoT.GEN
import MoT.Sk24Def

/-!
# 26.Tr11, 24.6 part B: the disk of perimeter larger than one

Repeated from the join `Sk24tJoinB` (which a piece does not import), with the proved versions of the pieces where they exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11.Lim

open MoT.Sk24t MoT.Anc

theorem range_two {γ : ℝ} (hγ : Zip.Range γ) : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_pos.2 two_pos).trans hγ.1, hγ.2⟩

theorem lamS_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : lamS γ = 4 / γ ^ 2 - 1 := by
  have := hγ.1.ne'
  unfold lamS wedgeDrift
  field_simp
  ring

theorem lamS_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 0 < lamS γ := by
  have h0 : 0 < γ := hγ.1
  have h2 : γ < 2 := hγ.2
  rw [lamS_eq hγ, sub_pos, one_lt_div (by positivity)]
  nlinarith

theorem dDr_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 0 < dDr γ := by
  have h := lamS_pos hγ
  have h0 : 0 < γ := hγ.1
  unfold lamS at h
  have := (div_pos_iff_of_pos_right h0).1 h
  show 0 < wedgeDrift γ 2
  linarith

theorem meas_per (γ : ℝ) : Measurable (perimeter γ) := by
  have h (s : Side) : Measurable fun h : HField => bankTotal γ h s := by
    simp_rw [bankTotal_eq]
    exact (Measure.measurable_coe (measurable_const_mul _ measurableSet_Ioi)).comp (S33P1.measurable_qLen γ)
  exact ((h .left).add (h .right)).ennreal_toReal

/-- The disk on a set of perimeters. -/
theorem disk_restrict {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∃ C : ℝ, 0 < C ∧ AEMeasurable (diskAt γ 2) (volume.restrict (Ioi 0)) ∧
    ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 0 → (diskField γ 2).restrict (perimeter γ ⁻¹' B) =
      ((volume.restrict B).withDensity fun l => ENNReal.ofReal (C * l ^ (-1 - lamS γ))).bind (diskAt γ 2) := by
  have h2 : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have h2' : (2 : ℝ) < 2 + γ ^ 2 / 2 := by have := hγ.1; have : 0 < γ ^ 2 := by positivity
                                           linarith
  obtain ⟨C, hC, hm, hD⟩ := MoT.GEN.diskField_disintegration hγ h2 h2'
  refine ⟨C, hC, hm, fun B hB hB0 => ?_⟩
  set f : ℝ → ℝ≥0∞ := fun l => ENNReal.ofReal (C * l ^ (-1 - lamS γ)) with hf
  have hD' : diskField γ 2 = ((volume.restrict (Ioi 0)).withDensity f).bind (diskAt γ 2) := hD
  have hac : (volume.restrict (Ioi (0 : ℝ))).withDensity f ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  have hacB : (volume.restrict B).withDensity f ≪ volume.restrict (Ioi (0 : ℝ)) :=
    (withDensity_absolutelyContinuous _ _).trans (Measure.restrict_mono hB0 le_rfl).absolutelyContinuous
  have hfm : Measurable f := by fun_prop
  ext A hA
  rw [Measure.restrict_apply hA, hD', Measure.bind_apply (hA.inter (meas_per γ hB)) (hm.mono_ac hac), Measure.bind_apply hA (hm.mono_ac hacB)]
  have key : ∀ᵐ l ∂(volume.restrict (Ioi (0 : ℝ))).withDensity f,
      diskAt γ 2 l (A ∩ perimeter γ ⁻¹' B) = B.indicator (fun l => diskAt γ 2 l A) l := by
    refine hac.ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hp := (MoT.GEN.diskAt_spec hγ h2 h2' hl).2
    by_cases hlB : l ∈ B
    · rw [indicator_of_mem hlB]
      refine measure_congr ?_
      filter_upwards [hp] with h hh
      exact propext ⟨fun q => q.1, fun q => ⟨q, by show perimeter γ h ∈ B; rwa [hh]⟩⟩
    · rw [indicator_of_notMem hlB]
      refine measure_mono_null (fun h hh => ?_) (ae_iff.1 hp)
      intro h'
      exact hlB (by rw [← h']; exact hh.2)
  rw [lintegral_congr_ae key, lintegral_indicator hB, restrict_withDensity hB, Measure.restrict_restrict hB, inter_eq_left.2 hB0]

theorem lint_size {C lam : ℝ} (hC : 0 < C) (hl : 0 < lam) :
    ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal (C * l ^ (-1 - lam)) = ENNReal.ofReal (C / lam) := by
  have h1 : IntegrableOn (fun l : ℝ => l ^ (-1 - lam)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  rw [← ofReal_integral_eq_lintegral_ofReal (h1.const_mul C)]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
    rw [show -1 - lam + 1 = -lam by ring, neg_div_neg_eq, mul_one_div]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl'
    have : (0 : ℝ) < l := one_pos.trans hl'
    show 0 ≤ C * l ^ (-1 - lam)
    positivity

theorem per_null {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : diskField γ 2 {h | perimeter γ h = 1} = 0 := by
  obtain ⟨C, -, -, h⟩ := disk_restrict hγ
  have h1 := h {1} (measurableSet_singleton 1) (by simp)
  rw [Measure.restrict_singleton, Real.volume_singleton, zero_smul, withDensity_zero_left, Measure.bind_zero_left] at h1
  exact Measure.restrict_eq_zero.1 h1

/-- The mass of the disks of perimeter larger than one, and their law. -/
theorem per_cond {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    0 < diskField γ 2 {h | 1 < perimeter γ h} ∧ diskField γ 2 {h | 1 < perimeter γ h} < ⊤ ∧
      cond (diskField γ 2) {h | 1 < perimeter γ h} = (Sk24.sizeLaw (4 / γ ^ 2)).bind (diskAt γ 2) := by
  obtain ⟨C, hC, hm, h⟩ := disk_restrict hγ
  have hl := lamS_pos hγ
  have h2 : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have h2' : (2 : ℝ) < 2 + γ ^ 2 / 2 := by have := hγ.1; have : 0 < γ ^ 2 := by positivity
                                           linarith
  have h1 := h (Ioi 1) measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
  have hset : perimeter γ ⁻¹' Ioi 1 = {h | 1 < perimeter γ h} := rfl
  rw [hset] at h1
  set f : ℝ → ℝ≥0∞ := fun l => ENNReal.ofReal (C * l ^ (-1 - lamS γ)) with hf
  have hac : (volume.restrict (Ioi (1 : ℝ))).withDensity f ≪ volume.restrict (Ioi (0 : ℝ)) :=
    (withDensity_absolutelyContinuous _ _).trans (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl).absolutelyContinuous
  have hmass : diskField γ 2 {h | 1 < perimeter γ h} = ENNReal.ofReal (C / lamS γ) := by
    have h3 := congrArg (fun μ : Measure HField => μ univ) h1
    simp only [Measure.restrict_apply_univ] at h3
    rw [h3, Measure.bind_apply MeasurableSet.univ (hm.mono_ac hac), ← lint_size hC hl]
    rw [lintegral_congr_ae (g := fun _ => 1), lintegral_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine hac.ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl'
    have := (MoT.GEN.diskAt_spec hγ h2 h2' hl').1
    exact measure_univ
  have hp : 0 < C / lamS γ := div_pos hC hl
  refine ⟨by rw [hmass]; exact ENNReal.ofReal_pos.2 hp, by rw [hmass]; exact ENNReal.ofReal_lt_top, ?_⟩
  have hs : Sk24.sizeLaw (4 / γ ^ 2) = (ENNReal.ofReal (C / lamS γ))⁻¹ • (volume.restrict (Ioi (1 : ℝ))).withDensity f := by
    rw [Sk24.sizeLaw, ← withDensity_smul _ (by fun_prop : Measurable f)]
    congr 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, hf, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_pos.2 hp).le, ← lamS_eq hγ]
    congr 1
    rw [show -(4 / γ ^ 2) = -1 - lamS γ by rw [lamS_eq hγ]; ring]
    field_simp
  rw [ProbabilityTheory.cond, hmass, h1, hs, Measure.bind_smul]
  exact hm.mono_ac hac

end MoT.S26TR11.Lim
