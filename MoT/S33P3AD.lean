import MoT.Pf.S27_F1
import MoT.S27FOC

/-!
# 33.P3a, part D: the size of a jump is the perimeter of its disk, in all charts

`ae_fit`: almost every list of jumps gives a forest with `Fit R`, for every function `R` which is the perimeter for nice fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3A

open MoT.For MoT.S33P1

variable {γ : ℝ}

/-- The good marked sizes. -/
def fine (γ : ℝ) : Set (ℝ≥0 × ℝ × HField) := {q | Nice γ q.2.2 ∧ rootLen γ q.2.2 univ = ENNReal.ofReal q.2.1}

theorem measurable_fine (γ : ℝ) : MeasurableSet (fine γ) :=
  (measurable_snd.snd (measurable_nice γ)).inter
    (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp ((measurable_rootLen γ).comp measurable_snd.snd))
      measurable_snd.fst.ennreal_ofReal)

theorem ae_fine (hγ : Zip.Range γ) (K : Kernel ℝ HField) [IsMarkovKernel K] (hK : ∀ l : ℝ, 0 < l → K l = diskAt γ 2 l) :
    ∀ᵐ q ∂Lev.leb.prod (Sec27.levyUp (4 / γ ^ 2) ⊗ₘ K), q ∈ fine γ := by
  have hm : MeasurableSet {x : ℝ × HField | Nice γ x.2 ∧ rootLen γ x.2 univ = ENNReal.ofReal x.1} :=
    (measurable_snd (measurable_nice γ)).inter
      (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp ((measurable_rootLen γ).comp measurable_snd)) measurable_fst.ennreal_ofReal)
  have h1 : ∀ᵐ x ∂Sec27.levyUp (4 / γ ^ 2) ⊗ₘ K, Nice γ x.2 ∧ rootLen γ x.2 univ = ENNReal.ofReal x.1 := by
    refine (Measure.ae_compProd_iff hm).2 ((withDensity_absolutelyContinuous _ _).ae_le ?_)
    filter_upwards [ae_reg (range_mem hγ), ae_restrict_mem measurableSet_Ioi] with l h2 h3
    rw [hK l h3]
    exact ae_nice hγ h3 h2
  exact Measure.quasiMeasurePreserving_snd.ae h1

theorem ae_fit (hγ : Zip.Range γ) (e : Side) {R : RDisk γ → ℝ≥0∞}
    (hR : ∀ g, (∀ a b, 0 < a → rootLen γ (chg γ hWin (affChart a b) g) univ = rootLen γ g univ) → R (RDisk.mk γ g) = rootLen γ g univ) :
    ∀ᵐ r ∂rawForest γ, Fit R (toForest γ e r) := by
  have hp := index_range hγ
  have hX := (MoT.S27FO.l1_path hγ).2
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨K, hKM, D, hK, hD, hdisk⟩ := MoT.S27FO.l1_hasMarks hγ
  have hN := Pf.S27_F1.f1_marked_poisson hp hX hD
  have hB := (measurable_fine γ).compl
  have hf : Measurable ((fine γ)ᶜ.indicator (1 : ℝ≥0 × ℝ × HField → ℝ≥0∞)) := measurable_one.indicator hB
  have h0 := POIA.lintegral_lintegral hN hf
  rw [lintegral_indicator_one hB, show (Lev.leb.prod (Sec27.levyUp (4 / γ ^ 2) ⊗ₘ K)) (fine γ)ᶜ = 0 from ae_fine hγ K hK,
    lintegral_eq_zero_iff' (POIA.aemeasurable_lintegral hN hf)] at h0
  filter_upwards [h0, hX.cadlag, hdisk] with r h1 h2 h3
  refine ⟨h2, fun v hv => ?_⟩
  have h4 : (Lev.markMeasure (Lev.jumps (rawPath (4 / γ ^ 2) r)) fun v => (Lev.jump (rawPath (4 / γ ^ 2) r) v, D v r)) (fine γ)ᶜ = 0 := by
    rw [← lintegral_indicator_one hB]; exact h1
  rw [Lev.markMeasure, Measure.sum_apply _ hB, ENNReal.tsum_eq_zero] at h4
  have h5 := h4 ⟨v, hv⟩
  have h6 : (v, Lev.jump (rawPath (4 / γ ^ 2) r) v, D v r) ∈ fine γ := by
    by_contra hn
    rw [Measure.dirac_apply' _ hB, indicator_of_mem (show _ ∈ (fine γ)ᶜ from hn)] at h5
    exact one_ne_zero h5
  obtain ⟨h7, h8⟩ := h6
  have h9 : R ((toForest γ e r).disk v) = ENNReal.ofReal (Lev.jump (rawPath (4 / γ ^ 2) r) v) := by
    rw [h3 v hv e, ← h8]
    refine hR _ fun a b ha => ?_
    rw [(root_aff (range_mem hγ) h7.ev b ha).2, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  rw [h9]
  exact (ENNReal.toReal_ofReal (le_of_lt (show 0 < Lev.jump (rawPath (4 / γ ^ 2) r) v from hv))).symm

end MoT.S33P3A
