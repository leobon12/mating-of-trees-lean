import MoT.S24N9BB
import MoT.S24N9BC

/-!
# 24.N9b, part D: both marks, for the disk measure (`disk_id`) and for every perimeter `l > 0` (`size_id`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9B

open MoT.S33P1 For

variable {γ : ℝ}

/-! ## Both marks -/

/-- The mean over both marks. -/
def avg (γ : ℝ) (G : HField → ℝ≥0∞) (h : HField) : ℝ≥0∞ := ∫⁻ q, ∫⁻ p, G (mv γ h p q) ∂nor γ h ∂nor γ h

theorem measurable_avg {G : HField → ℝ≥0∞} (hG : Measurable G) : Measurable (avg γ G) := by
  have m1 : Measurable fun q : (HField × ℝ) × ℝ => G (mv γ q.1.1 q.2 q.1.2) :=
    hG.comp ((measurable_mv γ).comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))
  exact meas_nor (Measurable.lintegral_kernel_prod_right' (κ := (nor γ).comap Prod.fst measurable_fst) m1)

theorem avg_eq (G : HField → ℝ≥0∞) {h : HField} (H : h ∈ Evt γ) :
    avg γ G h = (qLen γ h univ)⁻¹ ^ 2 * ∫⁻ q, ∫⁻ p, G (mv γ h p q) ∂qLen γ h ∂qLen γ h := by
  unfold avg
  rw [nor_on H]
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 H.2.1.ne'), ← mul_assoc, sq]

theorem avg_shift (G : HField → ℝ≥0∞) {h : HField} (H : Ok γ h) (c : ℝ) :
    avg γ G (shift h c) = ∫⁻ q, ∫⁻ p, G (shift (mv γ h p q) c) ∂nor γ h ∂nor γ h := by
  unfold avg mv
  rw [nor_shift H.weyl H.evt]
  simp only [chg_shift (conf_mark _ _)]

theorem per_eq {h : HField} (H : h ∈ Evt γ) : (qLen γ h univ).toReal = perimeter γ h := by rw [qLen_univ H.1]; rfl

theorem disk_id (hγ : γ ∈ Ioo 0 2) {G : HField → ℝ≥0∞} (hG : Inv γ G) : ∫⁻ h, G h ∂diskField γ 2 = ∫⁻ h, avg γ G h ∂diskField γ 2 :=
  two hγ (W := fun _ => G) (hG.meas.comp measurable_snd) fun _ => hG.dil

theorem ae_evt (hγ : γ ∈ Ioo 0 2) {l : ℝ} (hl : 0 < l) : ∀ᵐ h ∂diskAt γ 2 l, h ∈ Evt γ := by
  obtain ⟨m, m0, -, H⟩ := to_size hγ
  have hm : Measurable ((Evt γ)ᶜ.indicator fun _ : HField => (1 : ℝ≥0∞)) := measurable_const.indicator measurable_evt.compl
  have h1 := H l hl _ hm
  have h2 : ∫⁻ h, win (perimeter γ h) * (Evt γ)ᶜ.indicator (fun _ => 1) (shift h (lift γ l (perimeter γ h))) ∂diskField γ 2 = 0 := by
    rw [← lintegral_zero (μ := diskField γ 2)]
    refine lintegral_congr_ae ((ae_ok hγ).mono fun h hh => ?_)
    have h3 : shift h (lift γ l (perimeter γ h)) ∈ Evt γ := by
      by_contra h4
      have h5 := nor_shift hh.weyl hh.evt (lift γ l (perimeter γ h))
      rw [nor_off h4] at h5
      have h6 := nor_univ hh.evt
      rw [← h5] at h6
      simp at h6
    beta_reduce
    rw [indicator_of_notMem (fun h' : _ ∈ (Evt γ)ᶜ => h' h3), mul_zero]
  rw [h2, lintegral_indicator_const measurable_evt.compl, one_mul] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left m0

theorem size_id (hγ : γ ∈ Ioo 0 2) {G : HField → ℝ≥0∞} (hG : Inv γ G) {l : ℝ} (hl : 0 < l) :
    ∫⁻ h, G h ∂diskAt γ 2 l = ∫⁻ h, avg γ G h ∂diskAt γ 2 l := by
  obtain ⟨m, m0, m1, H⟩ := to_size hγ
  refine (ENNReal.mul_right_inj m0 m1).1 ?_
  rw [← H l hl G hG.meas, ← H l hl _ (measurable_avg hG.meas)]
  have h1 := two hγ (W := fun t h => win t.toReal * G (shift h (lift γ l t.toReal)))
    ((meas_lifted γ l hG.meas).comp (measurable_fst.ennreal_toReal.prodMk measurable_snd)) fun t h a ha => by
      rw [← chg_shift (S35S4B.confOnto_aff 0 ha).conf, hG.dil _ a ha]
  have ht : ∀ h, Ok γ h → (tot γ h).toReal = perimeter γ h := fun h hh => by rw [tot_on hh.evt, per_eq hh.evt]
  refine Eq.trans (lintegral_congr_ae ((ae_ok hγ).mono fun h hh => ?_)) (h1.trans (lintegral_congr_ae ((ae_ok hγ).mono fun h hh => ?_)))
  · beta_reduce
    rw [ht h hh]
  · beta_reduce
    rw [ht h hh, avg_shift G hh]
    simp only [lintegral_const_mul' _ _ (win_ne (perimeter γ h))]

end MoT.S24N9B
