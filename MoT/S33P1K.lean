import MoT.S33P1D

/-!
# 33.P1b, part K: almost every bead is nice

`Nice` is a Borel property of the field (a finite measure `ρ` has no atoms if and only if `∫ ρ{x} ρ(dx) = 0`), and by 4.C3a almost every field under
`diskField γ 2` has it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A1B For

variable {γ : ℝ}

/-- For a finite kernel the fibres without atoms are a measurable set. -/
theorem measurable_noAtom {X : Type} [MeasurableSpace X] (κ : Kernel X ℝ) [IsFiniteKernel κ] : MeasurableSet {x | ∀ y, κ x {y} = 0} := by
  have hT : MeasurableSet {q : (X × ℝ) × ℝ | q.2 = q.1.2} := measurableSet_eq_fun measurable_snd measurable_fst.snd
  have h1 : Measurable fun q : X × ℝ => κ q.1 {q.2} :=
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) hT
  have h2 : Measurable fun x => ∫⁻ y, κ x {y} ∂κ x := Measurable.lintegral_kernel_prod_right' (κ := κ) h1
  have h3 : {x | ∀ y, κ x {y} = 0} = {x | ∫⁻ y, κ x {y} ∂κ x = 0} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [lintegral_eq_zero_iff (f := fun y => κ x {y}) (h1.comp measurable_prodMk_left)]
    refine ⟨fun h => Eventually.of_forall h, fun h y => ?_⟩
    by_contra hy
    have h4 : κ x {z | ¬ κ x {z} = 0} = 0 := h
    exact hy (measure_mono_null (singleton_subset_iff.2 hy) h4)
  rw [h3]
  exact measurableSet_eq_fun h2 measurable_const

/-- The length of total mass at most one. -/
def unitKer (γ : ℝ) : Kernel HField ℝ where
  toFun h := (1 + rootLen γ h univ)⁻¹ • rootLen γ h
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : ∀ B, MeasurableSet B → Measurable fun h => rootLen γ h B := fun B hB => (Measure.measurable_coe hB).comp (measurable_rootLen γ)
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((h1 univ MeasurableSet.univ).const_add 1).inv.mul (h1 B hB)

theorem unitKer_apply (h : HField) (B : Set ℝ) : unitKer γ h B = (1 + rootLen γ h univ)⁻¹ * rootLen γ h B := by
  show ((1 + rootLen γ h univ)⁻¹ • rootLen γ h) B = _
  rw [Measure.smul_apply, smul_eq_mul]

instance : IsFiniteKernel (unitKer γ) := ⟨1, ENNReal.one_lt_top, fun h => by
  rw [unitKer_apply, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)⟩

/-- **`Nice` is Borel.** -/
theorem measurable_nice (γ : ℝ) : MeasurableSet {h : HField | Nice γ h} := by
  have h1 : ∀ B, MeasurableSet B → Measurable fun h => rootLen γ h B := fun B hB => (Measure.measurable_coe hB).comp (measurable_rootLen γ)
  have e : {h : HField | Nice γ h} = {h | EdgeEvent γ univ h} ∩ ({h | rootLen γ h univ < ⊤} ∩ ({h | ∀ x, unitKer γ h {x} = 0} ∩
      ⋂ p : ℚ, ⋂ q : ℚ, {h | p < q → 0 < rootLen γ h (Ioo (p : ℝ) q)})) := by
    ext h
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    have h2 : rootLen γ h univ < ⊤ → ∀ x, unitKer γ h {x} = 0 ↔ rootLen γ h {x} = 0 := fun hf x => by
      rw [unitKer_apply, mul_eq_zero]
      exact or_iff_right (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hf.ne⟩))
    exact ⟨fun H => ⟨H.ev, H.fin, fun x => (h2 H.fin x).2 (H.atom x), H.supp⟩,
      fun H => ⟨H.1, H.2.1, fun x => (h2 H.2.1 x).1 (H.2.2.1 x), H.2.2.2⟩⟩
  rw [e]
  refine (measurable_event isOpen_univ).inter ((measurableSet_lt (h1 _ MeasurableSet.univ) measurable_const).inter
    ((measurable_noAtom (unitKer γ)).inter (MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_)))
  by_cases hpq : p < q
  · simp only [hpq, true_imp_iff]
    exact measurableSet_lt measurable_const (h1 _ measurableSet_Ioo)
  · simp [hpq]

/-- **Almost every disk is nice.** -/
theorem ae_nice_disk (hγ : Zip.Range γ) : ∀ᵐ h ∂diskField γ 2, Nice γ h := by
  have hγ' := range_mem hγ
  have hW : γ ^ 2 / 2 < 2 := by nlinarith [hγ'.1, hγ'.2]
  have hW' : (2 : ℝ) < 2 + γ ^ 2 / 2 := by nlinarith [hγ'.1, hγ'.2]
  obtain ⟨C, hC, hm, hD⟩ := MoT.GEN.diskField_disintegration hγ' hW hW'
  have hac : (volume.restrict (Ioi (0 : ℝ))).withDensity (fun l => ENNReal.ofReal (C * l ^ (-1 - 2 * wedgeDrift γ 2 / γ))) ≪
    volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  rw [ae_iff, hD]
  change Measure.bind _ _ {h | Nice γ h}ᶜ = 0
  rw [Measure.bind_apply (measurable_nice γ).compl (hm.mono_ac hac)]
  refine lintegral_eq_zero_of_ae_eq_zero (hac.ae_le ?_)
  filter_upwards [ae_reg hγ', ae_restrict_mem measurableSet_Ioi] with l h1 h2
  exact (ae_nice hγ h2 h1).mono fun h hh => hh.1

end MoT.S33P1
