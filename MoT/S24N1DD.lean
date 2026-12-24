import MoT.S33P3BK
import MoT.S04C2BA

/-!
# 24.N1b2, part D: a Poisson list with independent marks and dilated labels
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N1D

open MoT.Lev MoT.S33P3B

variable {H B : Type} [MeasurableSpace H] [MeasurableSpace B] [Inhabited (ℝ × H)]

/-- The label dilated by `a`, the mark added. -/
def stretch (a : ℝ) (q : (ℝ × H) × B) : ℝ × H × B := (a * q.1.1, q.1.2, q.2)

omit [Inhabited (ℝ × H)] in
theorem measurable_stretch (a : ℝ) : Measurable (stretch a : (ℝ × H) × B → ℝ × H × B) :=
  (measurable_fst.fst.const_mul a).prodMk (measurable_fst.snd.prodMk measurable_snd)

omit [Inhabited (ℝ × H)] in
theorem map_stretch (ν : Measure H) [SigmaFinite ν] (Q : Measure B) [IsProbabilityMeasure Q] {a : ℝ} (ha : 0 < a) :
    (((volume.restrict (Ioi (0 : ℝ))).prod ν).prod Q).map (stretch a) = (volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal a⁻¹ • ν.prod Q) := by
  have h1 := (measurePreserving_prodAssoc (volume.restrict (Ioi (0 : ℝ))) ν Q).map_eq
  have hm : Measurable (Prod.map (fun x : ℝ => a * x) (id : H × B → H × B)) := (measurable_const_mul a).prodMap measurable_id
  have h2 : (stretch a : (ℝ × H) × B → ℝ × H × B) = Prod.map (fun x : ℝ => a * x) id ∘ MeasurableEquiv.prodAssoc := rfl
  rw [h2, ← Measure.map_map hm MeasurableEquiv.prodAssoc.measurable, h1, ← Measure.map_prod_map _ _ (measurable_const_mul a) measurable_id,
    Measure.map_id, S04C2B.map_mul_vol ha, Measure.prod_smul_left, Measure.prod_smul_right]

/-- **The marked list with dilated labels is Poisson.** -/
theorem marked_poisson (ν : Measure H) [SigmaFinite ν] (Q : Measure B) [IsProbabilityMeasure Q] {a : ℝ} (ha : 0 < a) :
    IsPoisson (fun q : (ℕ → Option (ℝ × H)) × (ℕ → B) => pointMeasure fun n => (q.1 n).map fun p => stretch a (p, q.2 n))
      ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal a⁻¹ • ν.prod Q))
      ((poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν)).prod (Measure.infinitePi fun _ : ℕ => Q)) := by
  have hZ := measurable_stretch (H := H) (B := B) a
  have h1 := POIA.isPoisson_map (isPoisson_chain (Q := Q) ((volume.restrict (Ioi (0 : ℝ))).prod ν) hZ) measurable_snd
  have e1 : ((((volume.restrict (Ioi (0 : ℝ))).prod ν)) ⊗ₘ segK Q hZ).map Prod.snd =
      (volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal a⁻¹ • ν.prod Q) := by
    rw [← map_stretch ν Q ha]
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply measurable_snd hA, Measure.compProd_apply (measurable_snd hA), Measure.map_apply hZ hA, Measure.prod_apply (hZ hA)]
    refine lintegral_congr fun s => ?_
    rw [segK_apply]
    exact Measure.map_apply (hZ.comp measurable_prodMk_left) hA
  rw [e1] at h1
  refine (congrArg (fun N => IsPoisson N _ _) (funext fun q => ?_)).mp h1
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_snd hA, chainM, Measure.sum_apply _ (measurable_snd hA), pointMeasure, Measure.sum_apply _ hA]
  refine tsum_congr fun n => ?_
  cases q.1 n with
  | none => simp
  | some s =>
    show Measure.dirac _ _ = Measure.dirac _ _
    rw [Measure.dirac_apply' _ (measurable_snd hA), Measure.dirac_apply' _ hA]; rfl

end MoT.S24N1D
