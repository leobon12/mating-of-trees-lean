import MoT.S27FOB
import MoT.Sec27

/-!
# Three obligations on the law of a forest, part C: the marks are conditionally independent

`marks`: given the path of the list, the fields at the jumps are independent with the laws `diskAt γ 2` of the sizes. The list is
`attachDisk γ (q, h)`, with independent `q` (jumps) and `h` (one field for each index). For fixed `q` the path is fixed, a chosen jump is an
entry of `q`, different jumps have different indices, and the fields of different indices are independent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27FO

open MoT.For

variable {γ : ℝ}

/-- Finitely many different coordinates of a product measure. -/
theorem coords {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} {k : Fin n → ℕ} (hk : Function.Injective k)
    {B : Fin n → Set X} (hB : ∀ i, MeasurableSet (B i)) :
    Measure.infinitePi (fun _ : ℕ => μ) {h | ∀ i, h (k i) ∈ B i} = ∏ i, μ (B i) := by
  have h1 := (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => x) fun _ => measurable_id).precomp hk
  have h2 := h1.measure_inter_preimage_eq_mul Finset.univ (sets := B) fun i _ => hB i
  have h3 : {h : ℕ → X | ∀ i, h (k i) ∈ B i} = ⋂ i ∈ Finset.univ, (fun h : ℕ → X => h (k i)) ⁻¹' B i := by
    ext h; simp
  rw [h3]
  refine h2.trans (Finset.prod_congr rfl fun i _ => ?_)
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) (k i)).measure_preimage (hB i).nullMeasurableSet

/-- The path does not depend on the fields. -/
theorem rawPath_attach (γ p : ℝ) (q : RawChain ℝ) (h h' : ℕ → HField) : rawPath p (attachDisk γ (q, h)) = rawPath p (attachDisk γ (q, h')) := by
  rw [rawPath_eq, rawPath_eq, points_attach, points_attach]

/-- **Given the path, the fields at the jumps are independent, of the laws of the disks with the sizes as perimeters.** -/
theorem marks (hγ : γ ∈ Ioo (√2) 2) :
    Lev.CondIndepMarks (rawForest γ) (MeasurableSpace.comap (rawPath (4 / γ ^ 2)) MeasurableSpace.pi)
      (fun r => Lev.jumps (rawPath (4 / γ ^ 2) r)) disk (fun v r => diskAt γ 2 (Lev.jump (rawPath (4 / γ ^ 2) r) v)) := by
  intro n V hV hVJ hVi G₀ hG₀ A hA
  have hγ' := range_mem hγ
  have hP := GEN.isProb_diskSeed hγ'
  set p := 4 / γ ^ 2 with hp
  choose v hv hVv using fun i => (hV i).exists_eq_measurable_comp
  obtain rfl : V = fun i => v i ∘ rawPath p := funext hVv
  obtain ⟨G, hG, rfl⟩ := hG₀
  have mx := measurable_rawPath p
  have mv : ∀ i, Measurable fun r => v i (rawPath p r) := fun i => (hv i).comp mx
  have m := S34J1.measurable_attachDisk γ
  set E : Set RawForest := rawPath p ⁻¹' G ∩ {r | ∀ i, disk (v i (rawPath p r)) r ∈ A i} with hE
  have mE : MeasurableSet E := by
    refine (mx hG).inter ?_
    rw [ofPred_forall]
    exact .iInter fun i => (measurable_disk.comp ((mv i).prodMk measurable_id)) (hA i)
  set F : RawForest → ℝ≥0∞ := (rawPath p ⁻¹' G).indicator fun r => ∏ i, fieldKer hγ' (S33J2.jm (rawPath p r) (v i (rawPath p r))) (A i) with hF
  have mF : Measurable F := by
    refine Measurable.indicator (Finset.measurable_fun_prod _ fun i _ => ?_) (mx hG)
    exact ((fieldKer hγ').measurable_coe (hA i)).comp (S33J2.meas_jm mx (mv i))
  have hR : ∫⁻ r in rawPath p ⁻¹' G, ∏ i, diskAt γ 2 (Lev.jump (rawPath p r) (v i (rawPath p r))) (A i) ∂rawForest γ = ∫⁻ r, F r ∂rawForest γ := by
    rw [← lintegral_indicator (mx hG)]
    refine lintegral_congr_ae ((regular hγ).mono fun r H => ?_)
    have e : ∀ i, S33J2.jm (rawPath p r) (v i (rawPath p r)) = Lev.jump (rawPath p r) (v i (rawPath p r)) := fun i => S33J2.jm_eq H.1 _
    simp only [hF, indicator, e, fieldKer_apply]
  refine Eq.trans ?_ hR.symm
  show rawForest γ E = _
  rw [rawForest_eq, Measure.map_apply m mE, lintegral_map mF m, Measure.prod_apply (m mE)]
  refine Eq.trans ?_ (lintegral_prod _ (mF.comp m).aemeasurable).symm
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map m.aemeasurable ((regular hγ).and (hVJ.and hVi)))] with q hq
  obtain ⟨h0, H, HJ, Hi⟩ := hq.exists
  have H : Reg p (attachDisk γ (q, h0)) := H
  set y := rawPath p (attachDisk γ (q, h0)) with hy0
  have hy : ∀ h, rawPath p (attachDisk γ (q, h)) = y := fun h => rawPath_attach γ p q h h0
  have hreg : ∀ h, Reg p (attachDisk γ (q, h)) := fun h => by
    refine ⟨by rw [hy]; exact H.1, ?_⟩
    rw [hy, points_attach, ← points_attach γ (q, h0)]
    exact H.2
  have hk : ∀ i, ∃ (k : ℕ) (j : ℝ × ℝ), q k = some j ∧ j.1.toNNReal = v i y ∧ j.2 = Lev.jump y (v i y) := fun i => by
    obtain ⟨k, b, h1, h2, h3⟩ := Reg.exists_entry (p := p) (r := attachDisk γ (q, h0)) H (HJ i)
    obtain ⟨j, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨k, j, h4, h2, h3⟩
  choose k j k1 k2 k3 using hk
  have kinj : Function.Injective k := fun i i' h => Hi (by
    show v i y = v i' y
    have : j i = j i' := Option.some_injective _ (by rw [← k1 i, ← k1 i', h])
    rw [← k2 i, ← k2 i', this])
  have hd : ∀ h i, disk (v i y) (attachDisk γ (q, h)) = resize γ (Lev.jump y (v i y)) (h (k i)) := fun h i => by
    have h1 : attachDisk γ (q, h) (k i) = some ((j i).1, (j i).2, resize γ (j i).2 (h (k i))) := by
      show (q (k i)).map _ = _
      rw [k1 i]; rfl
    rw [(hreg h).disk_eq h1 (k2 i), ← k3 i]
  by_cases hG' : y ∈ G
  · have e1 : Prod.mk q ⁻¹' (attachDisk γ ⁻¹' E) = {h | ∀ i, h (k i) ∈ resize γ (Lev.jump y (v i y)) ⁻¹' A i} := by
      ext h
      show (rawPath p (attachDisk γ (q, h)) ∈ G ∧ ∀ i, disk (v i (rawPath p (attachDisk γ (q, h)))) (attachDisk γ (q, h)) ∈ A i) ↔ _
      rw [hy]
      simp only [hG', true_and, hd]
      rfl
    have e2 : ∀ h, (F ∘ attachDisk γ) (q, h) = ∏ i, diskAt γ 2 (Lev.jump y (v i y)) (A i) := fun h => by
      show F (attachDisk γ (q, h)) = _
      rw [hF, indicator_of_mem (show attachDisk γ (q, h) ∈ rawPath p ⁻¹' G by rw [mem_preimage, hy]; exact hG')]
      simp only [hy, S33J2.jm_eq H.1, fieldKer_apply]
    have e3 : asProb (diskSeed γ) = diskSeed γ := ite_eq_left hP
    rw [e1, e3, coords _ kinj fun i => S34J1.meas_fourth γ _ (hA i)]
    refine Eq.trans ?_ (lintegral_congr fun h => (e2 h).symm)
    rw [lintegral_const, measure_univ, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [diskAt_eq_resize, Measure.map_apply (S34J1.meas_fourth γ _) (hA i)]
  · have e1 : Prod.mk q ⁻¹' (attachDisk γ ⁻¹' E) = ∅ := by
      refine eq_empty_of_forall_notMem fun h hh => hG' ?_
      have := hh.1
      rwa [mem_preimage, hy] at this
    have e2 : ∀ h, (F ∘ attachDisk γ) (q, h) = 0 := fun h => by
      show F (attachDisk γ (q, h)) = 0
      rw [hF, indicator_of_notMem (show attachDisk γ (q, h) ∉ rawPath p ⁻¹' G by rw [mem_preimage, hy]; exact hG')]
    rw [e1, measure_empty]
    exact (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall e2)).symm

/-- **27.L1, the marks**. -/
theorem l1_hasMarks : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2),
    ∃ (K : Kernel ℝ HField) (_ : IsMarkovKernel K) (D : ℝ≥0 → RawForest → HField),
      (∀ l : ℝ, 0 < l → K l = diskAt γ 2 l) ∧
      MoT.Sec27.HasMarks K (fun t r => rawPath (4 / γ ^ 2) r t) D (rawForest γ) ∧
      ∀ᵐ r ∂rawForest γ, ∀ v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r), ∀ s : Side,
        (toForest γ s r).disk v = RDisk.mk γ (D v r) := by
  intro γ hγ
  exact ⟨fieldKer (range_mem hγ), inferInstance, disk, fun _ _ => rfl, ⟨measurable_disk, marks hγ⟩,
    (regular hγ).mono fun r H v hv s => Reg.toForest_disk H hv s⟩

end MoT.S27FO
