import MoT.Sec27L
import MoT.Pf.S27_F1
import MoT.Pf.S27_L1c

/-!
The perimeter path of the raw forest is a compensated sum of the sizes of its Poisson jumps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_L1

open MoT.For MoT.Pf.S27_F1

/-- The label and the size of a jump. -/
def labelSize (j : ℝ × (ℝ × HField)) : ℝ≥0 × ℝ := (j.1.toNNReal, j.2.1)

theorem measurable_labelSize : Measurable labelSize :=
  (measurable_real_toNNReal.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

/-- The jumps of a raw forest as a point measure. -/
def jumpPoints (r : RawForest) : Measure (ℝ≥0 × ℝ) :=
  Measure.sum fun n => (r n).elim 0 fun j => Measure.dirac (labelSize j)

theorem measurable_jumpPoints : Measurable jumpPoints := measurable_sum_dirac measurable_labelSize

theorem rawPath_eq (p : ℝ) (r : RawForest) (t : ℝ≥0) : rawPath p r t = Phi 1 p (jumpPoints r) t := by
  unfold rawPath Phi
  congr 1
  funext n
  unfold Sn compSum mm un
  rw [one_mul]
  congr 1
  have hset : MeasurableSet (Iic t ×ˢ Ioi ((1 / 2 : ℝ) ^ n)) := measurableSet_Iic.prod measurableSet_Ioi
  have e : (∫⁻ x in Iic t ×ˢ Ioi ((1 / 2 : ℝ) ^ n), ENNReal.ofReal x.2 ∂jumpPoints r) =
      ∑' m, ENNReal.ofReal ((r m).elim 0 fun q => if q.1 ≤ (t : ℝ) ∧ (1 / 2 : ℝ) ^ n < q.2.1 then q.2.1 else 0) := by
    unfold jumpPoints
    rw [Measure.restrict_sum _ hset, lintegral_sum_measure]
    refine tsum_congr fun m => ?_
    cases r m with
    | none => simp
    | some q =>
      show ∫⁻ x in _, ENNReal.ofReal x.2 ∂Measure.dirac (labelSize q) =
        ENNReal.ofReal (if q.1 ≤ (t : ℝ) ∧ (1 / 2 : ℝ) ^ n < q.2.1 then q.2.1 else 0)
      rw [setLIntegral_dirac' measurable_snd.ennreal_ofReal hset]
      have hm : labelSize q ∈ Iic t ×ˢ Ioi ((1 / 2 : ℝ) ^ n) ↔ q.1 ≤ (t : ℝ) ∧ (1 / 2 : ℝ) ^ n < q.2.1 := by
        show q.1.toNNReal ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1 ↔ _
        rw [Real.toNNReal_le_iff_le_coe]
      simp only [hm]
      split_ifs
      · rfl
      · rw [ENNReal.ofReal_zero]
  rw [e, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  refine tsum_congr fun m => (ENNReal.toReal_ofReal ?_).symm
  cases r m with
  | none => exact le_rfl
  | some q =>
    show 0 ≤ if q.1 ≤ (t : ℝ) ∧ (1 / 2 : ℝ) ^ n < q.2.1 then q.2.1 else 0
    split_ifs with h
    · exact ((pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n).trans h.2).le
    · exact le_rfl

theorem intensity_eq (p : ℝ) :
    (((volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas p)).map fun q : ℝ × ℝ => (q.1.toNNReal, q.2)) =
      IntSt 1 p := by
  have e : jumpMeas p = PiSt 1 p := by
    unfold jumpMeas PiSt
    simp only [one_mul]
  have hl : (volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal = Lev.leb := by
    unfold Lev.leb
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  unfold IntSt
  rw [e, ← hl]
  have h := Measure.map_prod_map (volume.restrict (Ioi (0 : ℝ))) (PiSt 1 p) measurable_real_toNNReal
    (measurable_id (α := ℝ))
  rw [Measure.map_id] at h
  exact h.symm

theorem isPoisson_jumpPoints (γ : ℝ) :
    Lev.IsPoisson jumpPoints (IntSt 1 (4 / γ ^ 2)) (rawForest γ) := by
  set p := 4 / γ ^ 2 with hp
  set μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas p) with hμ
  have : SFinite (jumpMeas p) := by unfold jumpMeas; infer_instance
  set φ : ℝ × ℝ → ℝ≥0 × ℝ := fun q => (q.1.toNNReal, q.2) with hφ
  have hφm : Measurable φ := (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have h1 := POIA.isPoisson_map (isPoisson_poissonSeq μ) hφm
  rw [intensity_eq] at h1
  have hmφ : Measurable fun q : ℕ → Option (ℝ × ℝ) => (pointMeasure q).map φ := by
    simp only [sum_dirac_map hφm]
    exact measurable_sum_dirac hφm
  set D : Measure (ℕ → HField) := Measure.infinitePi fun _ : ℕ => asProb (diskSeed γ) with hD
  have hraw : rawForest γ = ((poissonSeq μ).prod D).map (attachDisk γ) := rfl
  refine POIA.of_identDistrib h1 ⟨hmφ.aemeasurable, measurable_jumpPoints.aemeasurable, ?_⟩
  have hfst : ((poissonSeq μ).prod D).map Prod.fst = poissonSeq μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hcomp : (jumpPoints ∘ attachDisk γ) = (fun q => (pointMeasure q).map φ) ∘ Prod.fst := by
    funext q
    show jumpPoints (attachDisk γ q) = (pointMeasure q.1).map φ
    rw [sum_dirac_map hφm]
    unfold jumpPoints attachDisk
    congr 1
    funext n
    cases q.1 n <;> rfl
  rw [hraw, Measure.map_map measurable_jumpPoints (measurable_attachDisk γ), hcomp,
    ← Measure.map_map hmφ measurable_fst, hfst]

theorem index_mem {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : 1 < 4 / γ ^ 2 ∧ 4 / γ ^ 2 < 2 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h1 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h2 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

theorem l1_path {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) :
    (∀ t : ℝ≥0, Measurable fun r : RawForest => rawPath (4 / γ ^ 2) r t) ∧
      Lev.IsPosStable (4 / γ ^ 2) 1 (fun t (r : RawForest) => rawPath (4 / γ ^ 2) r t) (rawForest γ) := by
  simp only [rawPath_eq]
  exact ⟨fun t => (measurable_Phi 1 _ t).comp measurable_jumpPoints,
    posStable_Phi (isPoisson_jumpPoints γ) measurable_jumpPoints one_pos (index_mem hγ)⟩

end MoT.Pf.S27_L1
