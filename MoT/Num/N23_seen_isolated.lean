import MoT.Num.N23_arc_bank
import MoT.Num.N23_seen_local

/-! # 23.6: an isolated time of a simple stretch of a curve is seen from both open sides -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.N23.Piece

open IGBlueprint MoT MoT.Sfc MoT.Anc
open MoT.N23

/-- A time of a simple stretch of a curve which the curve visits at no other time is seen from both open sides. -/
theorem seen_of_isolated (A : Curve) (hA : A.finish = pole) (a b t : ℝ) (ha : 0 < a) (hat : a < t) (htb : t < b)
    (hb : b < 1) (hinj : InjOn A.run (Icc a b)) (hfin : ∀ u ∈ Icc a b, A.run u ≠ pole)
    (hiso : A.run t ∉ A.run '' (Icc 0 1 \ Ioo a b)) (i : Side) : t ∈ seen A i := by
  have hAc := IGBlueprint.Lib.N17_2Window.continuous_run A
  have hp : ∀ s ∈ Icc a b, pt (value (A.run s)) = A.run s := fun s hs =>
    IGBlueprint.Lib.N14_2Fin.pt_value_eq (hfin s hs)
  have hpc : ContinuousOn (fun s => value (A.run s)) (Icc a b) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (hAc.continuousOn.congr fun s hs => ?_)
    exact hp s hs
  have hpi : InjOn (fun s => value (A.run s)) (Icc a b) := fun s hs s' hs' h =>
    hinj hs hs' (by rw [← hp s hs, ← hp s' hs']; exact congrArg pt h)
  obtain ⟨F, J, u, hF, hJ, -, huc, hum, hu, hv, y, hy, rfl⟩ :=
    arc_bank (fun s => value (A.run s)) a b t hat htb hpc hpi i
  refine Seen.seen_of_bank hA (S := A.run '' (Icc 0 1 \ Ioo a b)) ?_
    ((isCompact_Icc.diff isOpen_Ioo).image hAc).isClosed ⟨1, ⟨⟨zero_le_one, le_rfl⟩, fun h => ?_⟩, hA⟩ i hF hJ huc hum
    (fun x hx => ⟨ha.trans (hu hx).1, (hu hx).2.trans hb⟩) (fun x hx => ?_) hy hiso
  · rintro _ ⟨s, hs, rfl⟩
    by_cases h : s ∈ Ioo a b
    · exact Or.inl ⟨_, ⟨s, Ioo_subset_Icc_self h, rfl⟩, hp s (Ioo_subset_Icc_self h)⟩
    · exact Or.inr ⟨s, ⟨hs, h⟩, rfl⟩
  · exact lt_asymm hb h.2
  · rw [hv x hx]
    exact hp _ (Ioo_subset_Icc_self (hu hx))

end MoT.N23.Piece
