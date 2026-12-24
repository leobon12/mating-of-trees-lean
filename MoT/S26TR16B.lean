import MoT.S34J1DDef

/-!
# 26.Tr16, part B: the area of the disks

`area_seed`: at perimeter `l` the area is `l²` times one variable of the seed. `exists_area_set`: an invariant Borel set of fields on which the total area is
the same in all charts of `(ℍ; ∞)`; so the area is a function of the rooted disk (`S29N1.affArea`). `area_of_rooted`: a law of fields with the rooted disks of
perimeter `l` has the area of `diskAt γ 2 l`, whatever the choice of the charts. `disk_area`: the area of a timed disk is the length of its interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR16

open MoT.Anc MoT.For MoT.Sfc MoT.Lev MoT.S34J1

variable {γ : ℝ}

theorem measurable_area (γ : ℝ) : Measurable fun h : HField => qArea γ h univ := S04C1.measurable_area γ

theorem zero_loc (γ c : ℝ) : LocGFF hWin (maxZero γ c) := by
  refine (S03S2.half_rad γ (P := fieldSample hWin latH) (h := Prod.snd) measurable_snd.aemeasurable
    Measure.quasiMeasurePreserving_snd.absolutelyContinuous (X := fun p x => 0 + hat 2 c p.1 x) (fun x => ?_) ?_).1
  · exact measurable_const.add ((measurable_hat 2 _).comp (measurable_fst.prodMk measurable_const))
  · exact (Measure.quasiMeasurePreserving_fst.ae S03S2.good_ae).mono fun p hp => continuous_const.add (S03S2.cont_hat hp _ _)

theorem seed_ac (γ : ℝ) : diskSeed γ ≪ maxZero γ (wedgeDrift γ 2) := S04C3.norm_ac

/-- The fields of the seed are good for the area and have a positive perimeter. -/
theorem seed_good (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂diskSeed γ, Sk03.AreaGood γ h ∧ 0 < perimeter γ h := by
  refine (seed_ac γ).ae_le ?_
  filter_upwards [S05M4.ae_area hγ (zero_loc γ _), ((S04C1.tails hγ).2.1 _ (drift_pos hγ)).2.1] with h h1 hh
  exact ⟨h1, ENNReal.toReal_pos ((hh.2.2 .left).1.trans_le le_self_add).ne' (ENNReal.add_lt_top.2 ⟨(hh.2.2 _).2, (hh.2.2 _).2⟩).ne⟩

end MoT.S26TR16
