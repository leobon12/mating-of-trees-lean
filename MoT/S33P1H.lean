import MoT.S33P1G

/-!
# 33.P1, part H: the exterior bead as a rooted disk with its opening mark

Integration of `rooted_open` over the perimeter with the density `C l^{-p}` of `diskField γ 2` (4.C3a), and the change of variables
`l = a + d`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc For MoT.Sk33 MoT.Zip

variable {γ : ℝ}

theorem exponent (hγ : γ ∈ Ioo 0 2) : -1 - 2 * wedgeDrift γ 2 / γ = -pIdx γ := by
  have := hγ.1.ne'
  unfold wedgeDrift pIdx
  field_simp
  ring

/-- A finite kernel which is `diskAt γ 2 l` for almost every `l`. -/
theorem exists_ker (hm : AEMeasurable (diskAt γ 2) (volume.restrict (Ioi 0))) (hp : ∀ l, 0 < l → IsProbabilityMeasure (diskAt γ 2 l)) :
    ∃ κ : Kernel ℝ HField, IsFiniteKernel κ ∧ ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), κ l = diskAt γ 2 l := by
  have h0 := hm.measurable_mk
  have h1 : MeasurableSet {l | hm.mk _ l univ ≤ 1} := measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp h0) measurable_const
  let κ : Kernel ℝ HField := ⟨fun l => if hm.mk _ l univ ≤ 1 then hm.mk _ l else 0, Measurable.ite h1 h0 measurable_const⟩
  refine ⟨κ, ⟨1, ENNReal.one_lt_top, fun l => ?_⟩, ?_⟩
  · show (if hm.mk _ l univ ≤ 1 then hm.mk _ l else 0) univ ≤ 1
    split_ifs with h
    · exact h
    · simp
  · filter_upwards [hm.ae_eq_mk, ae_restrict_mem measurableSet_Ioi] with l hl hl0
    show (if hm.mk _ l univ ≤ 1 then hm.mk _ l else 0) = _
    have := hp l hl0
    rw [ite_eq_left (by rw [← hl]; exact prob_le_one), hl]

/-- **33.P1.** -/
theorem disk_open_aux (hγ : Zip.Range γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Side) (f : ℝ × ℝ × Bead γ × RDisk γ → ℝ≥0∞), Measurable f →
      ∫⁻ g, f (recB γ e g) ∂diskField γ 2 =
        ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal (C * (a + d) ^ (-1 - pIdx γ)) *
          ∫⁻ g, f (a, d, Bead.of γ (openAt γ e g d), RDisk.mk γ g) ∂diskAt γ 2 (a + d) := by
  have hγ' := range_mem hγ
  have hW : γ ^ 2 / 2 < 2 := by nlinarith [hγ'.1, hγ'.2]
  have hW' : (2 : ℝ) < 2 + γ ^ 2 / 2 := by nlinarith [hγ'.1, hγ'.2]
  obtain ⟨C, hC, hm, hD⟩ := MoT.GEN.diskField_disintegration hγ' hW hW'
  rw [exponent hγ'] at hD
  refine ⟨C, hC, fun e f hf => ?_⟩
  obtain ⟨κ, hκ, hκe⟩ := exists_ker hm fun l hl => (MoT.GEN.diskAt_spec hγ' hW hW' hl).1
  have hreg := ae_reg hγ'
  -- the integral over the disk of perimeter `l`, measurable in `(l, d)`
  set Φ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ h, f (recO γ e (q, h)) ∂κ q.1 with hΦ
  have mΦ : Measurable Φ :=
    Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst) (hf.comp (measurable_recO γ e))
  have mB : Measurable fun g => f (recB γ e g) := hf.comp (measurable_recB γ e)
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (C * q.1 ^ (-1 - pIdx γ)) * Φ q with hF
  have mF : Measurable F := Measurable.mul (by fun_prop) mΦ
  have mρ : Measurable fun l : ℝ => ENNReal.ofReal (C * l ^ (-pIdx γ)) := by fun_prop
  have hac : (volume.restrict (Ioi (0 : ℝ))).withDensity (fun l => ENNReal.ofReal (C * l ^ (-pIdx γ))) ≪ volume.restrict (Ioi 0) :=
    withDensity_absolutelyContinuous _ _
  have h1 : ∫⁻ g, f (recB γ e g) ∂diskField γ 2 = ∫⁻ l in Ioi (0 : ℝ), ∫⁻ d in Ioo 0 l, F (l, d) := by
    rw [hD, Measure.lintegral_bind (hm.mono_ac hac) mB.aemeasurable,
      lintegral_congr_ae (g := fun l => ∫⁻ g, f (recB γ e g) ∂κ l) (hac.ae_le (hκe.mono fun l hl => by simp only [hl])),
      lintegral_withDensity_eq_lintegral_mul _ mρ mB.lintegral_kernel]
    refine lintegral_congr_ae ?_
    filter_upwards [hκe, hreg, ae_restrict_mem measurableSet_Ioi] with l h2 h3 h4
    have hl : 0 < l := h4
    show ENNReal.ofReal (C * l ^ (-pIdx γ)) * ∫⁻ g, f (recB γ e g) ∂κ l = _
    rw [h2, rooted_open hγ hl h3 e hf, ← mul_assoc]
    simp only [hF, hΦ, h2]
    rw [lintegral_const_mul]
    · congr 1
      rw [← ENNReal.ofReal_inv_of_pos hl, ← ENNReal.ofReal_mul (mul_pos hC (Real.rpow_pos_of_pos hl _)).le, mul_assoc]
      congr 2
      rw [show -1 - pIdx γ = -pIdx γ + -1 by ring, Real.rpow_add hl, Real.rpow_neg_one]
    · have := mΦ.comp (measurable_prodMk_left (x := l))
      simpa only [hΦ, Function.comp_def, h2] using this
  rw [h1, tri_swap mF]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have h5 : ∀ᵐ l : ℝ, l ∈ Ioi (0 : ℝ) → κ l = diskAt γ 2 l ∧ Reg γ l := (ae_restrict_iff' measurableSet_Ioi).1 (hκe.and hreg)
  have h6 : ∀ᵐ d : ℝ, a + d ∈ Ioi (0 : ℝ) → κ (a + d) = diskAt γ 2 (a + d) ∧ Reg γ (a + d) :=
    (measurePreserving_add_left volume a).quasiMeasurePreserving.ae h5
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h6, ae_restrict_mem measurableSet_Ioi] with d h7 h8
  have ha' : 0 < a := ha
  have hd : 0 < d := h8
  have hl : 0 < a + d := add_pos ha' hd
  obtain ⟨h9, h10⟩ := h7 hl
  simp only [hF, hΦ, h9]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nice hγ hl h10] with h hh
  unfold recO openAt
  rw [openPosM_eq hh.2 ⟨hd, by linarith⟩, add_sub_cancel_right]
  rfl

end MoT.S33P1
