import MoT.S34J1E
import MoT.Pf.S27_F1d

/-!
# Three obligations on the law of a forest, part A: the path of the list of jumps

* `points r`: the times and sizes of a list of jumps as a point measure; under `rawForest γ` it is a Poisson process (`isPoisson_points`).
* `rawPath_eq`: the path of the list is the compensated sum `Phi` of 27.F1 of these points, for every list.

* `regular`: almost surely the points of the list are the jumps of its path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27FO

open MoT.For MoT.Pf.S27_F1

/-! ## The points of a list -/

/-- Contour time and size. -/
def tz (q : ℝ × ℝ) : ℝ≥0 × ℝ := (q.1.toNNReal, q.2)

theorem measurable_tz : Measurable tz := measurable_fst.real_toNNReal.prodMk measurable_snd

/-- Contour time and size of a jump with its field. -/
def tf (q : ℝ × ℝ × HField) : ℝ≥0 × ℝ := (q.1.toNNReal, q.2.1)

theorem measurable_tf : Measurable tf := measurable_fst.real_toNNReal.prodMk measurable_snd.fst

/-- The point measure of the times and sizes of a list of jumps. -/
def points (r : RawForest) : Measure (ℝ≥0 × ℝ) := (pointMeasure r).map tf

theorem measurable_points : Measurable points := (Measure.measurable_map _ measurable_tf).comp S04J0.measurable_pointMeasure

theorem points_apply (r : RawForest) {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) :
    points r B = ∑' n, (r n).elim 0 fun q => B.indicator 1 (tf q) := by
  rw [points, Measure.map_apply measurable_tf hB, S04J0.pointMeasure_apply _ (measurable_tf hB)]
  rfl

theorem lintegral_points (r : RawForest) {f : ℝ≥0 × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂points r = ∑' n, (r n).elim 0 fun q => f (tf q) := by
  rw [points, lintegral_map hf measurable_tf]
  exact S04J0.lintegral_pointMeasure r (hf.comp measurable_tf)

/-- The points do not depend on the fields. -/
theorem points_attach (γ : ℝ) (q : RawChain ℝ × (ℕ → HField)) : points (attachDisk γ q) = (pointMeasure q.1).map tz := by
  ext B hB
  rw [points_apply _ hB, Measure.map_apply measurable_tz hB, S04J0.pointMeasure_apply _ (measurable_tz hB)]
  refine tsum_congr fun n => ?_
  unfold attachDisk
  cases q.1 n <;> rfl

/-! ## The path is the compensated sum -/

theorem compSum_eq (p : ℝ) (r : RawForest) (n : ℕ) (t : ℝ≥0) : compSum p r ((1 / 2 : ℝ) ^ n) t = Sn 1 p (points r) n t := by
  have hB : MeasurableSet (Iic t ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) := measurableSet_Iic.prod measurableSet_Ioi
  have h : ∀ k, ((r k).elim 0 fun q => (Iic t ×ˢ Ioi (un n)).indicator (fun x : ℝ≥0 × ℝ => ENNReal.ofReal x.2) (tf q) : ℝ≥0∞).toReal =
      (r k).elim 0 fun q => if q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1 then q.2.1 else 0 := fun k => by
    cases r k with
    | none => rfl
    | some q =>
      have e : tf q ∈ Iic t ×ˢ Ioi (un n) ↔ q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1 :=
        and_congr (Real.toNNReal_le_iff_le_coe (r := q.1) (p := t)) Iff.rfl
      by_cases hq : q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1
      · simp only [Option.elim_some, indicator_of_mem (e.2 hq), ite_eq_left hq]
        exact ENNReal.toReal_ofReal ((un_pos n).trans hq.2).le
      · simp only [Option.elim_some, indicator_of_notMem (fun h => hq (e.1 h)), ite_eq_right hq, ENNReal.toReal_zero]
  unfold compSum Sn mm
  rw [← lintegral_indicator hB, lintegral_points _ (measurable_size.indicator hB), ENNReal.tsum_toReal_eq, tsum_congr h, one_mul]
  · rfl
  · intro k
    cases r k with
    | none => exact ENNReal.zero_ne_top
    | some q =>
      refine (lt_of_le_of_lt (b := ENNReal.ofReal (tf q).2) ?_ ENNReal.ofReal_lt_top).ne
      exact indicator_le_self _ (fun x : ℝ≥0 × ℝ => ENNReal.ofReal x.2) (tf q)

/-- **The path of the list is the compensated sum of its points**, for every list. -/
theorem rawPath_eq (p : ℝ) (r : RawForest) : rawPath p r = fun t => Phi 1 p (points r) t := by
  funext t
  unfold rawPath Phi
  exact congrArg _ (funext fun n => compSum_eq p r n t)

theorem measurable_rawPath (p : ℝ) : Measurable (rawPath p) := by
  rw [show rawPath p = fun r t => Phi 1 p (points r) t from funext (rawPath_eq p)]
  exact measurable_pi_iff.2 fun t => (measurable_Phi 1 p t).comp measurable_points

/-! ## The points are Poisson -/

theorem jumpMeas_eq (p : ℝ) : jumpMeas p = PiSt 1 p := by unfold jumpMeas PiSt; simp only [one_mul]

instance (p : ℝ) : SigmaFinite (jumpMeas p) := by unfold jumpMeas; exact SigmaFinite.withDensity_ofReal _

theorem intensity (p : ℝ) : ((volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas p)).map tz = IntSt 1 p := by
  have h : (volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal = Lev.leb := by
    unfold Lev.leb; rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have h2 : tz = Prod.map Real.toNNReal id := rfl
  have h3 : SFinite ((volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal) := inferInstance
  rw [h2, ← Measure.map_prod_map _ _ measurable_real_toNNReal measurable_id, Measure.map_id, h, jumpMeas_eq, IntSt]

/-- The sample space of the list: the jumps, and one field for each. -/
abbrev src (γ : ℝ) : Measure (RawChain ℝ × (ℕ → HField)) :=
  (poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas (4 / γ ^ 2)))).prod (Measure.infinitePi fun _ : ℕ => asProb (diskSeed γ))

theorem rawForest_eq (γ : ℝ) : rawForest γ = (src γ).map (attachDisk γ) := rfl

theorem isPoisson_points (γ : ℝ) : Lev.IsPoisson points (IntSt 1 (4 / γ ^ 2)) (rawForest γ) := by
  have h1 := POIA.isPoisson_map (S04J0.isPoisson_poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas (4 / γ ^ 2)))) measurable_tz
  rw [intensity] at h1
  have m1 : Measurable fun q : RawChain ℝ => (pointMeasure q).map tz :=
    (Measure.measurable_map _ measurable_tz).comp S04J0.measurable_pointMeasure
  refine POIA.of_identDistrib h1 ⟨m1.aemeasurable, measurable_points.aemeasurable, ?_⟩
  rw [rawForest_eq, Measure.map_map measurable_points (S34J1.measurable_attachDisk γ),
    show points ∘ attachDisk γ = (fun q : RawChain ℝ => (pointMeasure q).map tz) ∘ Prod.fst from funext (points_attach γ),
    ← Measure.map_map m1 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- **27.L1, the path**. -/
theorem l1_path : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2),
    (∀ t : ℝ≥0, Measurable fun r : RawForest => rawPath (4 / γ ^ 2) r t) ∧
      Lev.IsPosStable (4 / γ ^ 2) 1 (fun t (r : RawForest) => rawPath (4 / γ ^ 2) r t) (rawForest γ) := by
  intro γ hγ
  refine ⟨fun t => (measurable_pi_apply t).comp (measurable_rawPath _), ?_⟩
  have h := posStable_Phi (isPoisson_points γ) measurable_points one_pos (index_range hγ)
  have e : (fun t (r : RawForest) => rawPath (4 / γ ^ 2) r t) = fun t r => Phi 1 (4 / γ ^ 2) (points r) t := by
    funext t r; rw [rawPath_eq]
  rw [e]; exact h

/-- Almost surely the points of the list are the jumps of its path. -/
theorem regular {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ r ∂rawForest γ, IsCadlag (rawPath (4 / γ ^ 2) r) ∧
    points r = Lev.markMeasure (Lev.jumps (rawPath (4 / γ ^ 2) r)) (Lev.jump (rawPath (4 / γ ^ 2) r)) := by
  filter_upwards [ae_atoms (isPoisson_points γ) measurable_points one_pos (index_range hγ), (l1_path hγ).2.cadlag] with r h1 h2
  exact ⟨h2, by rw [rawPath_eq]; exact h1.2⟩

end MoT.S27FO
