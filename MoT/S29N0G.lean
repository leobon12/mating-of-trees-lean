import MoT.S29N0F

/-!
# Piece 29.N0, part G: the cut is a Borel function of field, chord and time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal Classical

namespace MoT.S29N0

theorem meas_cut_field (γ : ℝ) :
    Measurable fun p : (HField × Chords) × ℝ≥0 => Zip.cutField γ p.1.1 (Zip.capOf p.1.2) p.2 := by
  have h1 : Measurable fun p : (HField × Chords) × ℝ≥0 => (p.1.1, (p.1.2, p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  refine meas_eq ((meas_field γ).comp h1) ?_
  funext p
  rfl

theorem meas_cut_curve : Measurable fun p : (HField × Chords) × ℝ≥0 => (Zip.capOf p.1.2).liftedFuture p.2 := by
  have h1 : Measurable fun p : (HField × Chords) × ℝ≥0 => (p.1.2, p.2) := measurable_fst.snd.prodMk measurable_snd
  refine meas_eq (meas_future.comp h1) ?_
  funext p
  rfl

theorem meas_cut (γ : ℝ) : Measurable fun p : (HField × Chords) × ℝ≥0 => Zip.cutAt γ (p.1.1, (p.1.2 : Curve)) p.2 :=
  Measurable.prodMk (meas_cut_field γ) meas_cut_curve

theorem aemeas_cut (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → HField × Curve} {T : Ω → ℝ≥0}
    (hX : AEMeasurable X P) (hT : AEMeasurable T P) (hc : ∀ᵐ ω ∂P, (X ω).2 ∈ Chords) :
    AEMeasurable (fun ω => Zip.cutAt γ (X ω) (T ω)) P := by
  set S : Set ((HField × Curve) × ℝ≥0) := {p | p.1.2 ∈ Chords} with hS
  have hSm : MeasurableSet S := (measurable_snd.comp measurable_fst) measurableSet_chords
  let Φ : (HField × Curve) × ℝ≥0 → HField × Curve := fun p => if p ∈ S then Zip.cutAt γ p.1 p.2 else p.1
  have hΦ : Measurable Φ := by
    refine measurable_of_restrict_of_restrict_compl hSm ?_ ?_
    · have h1 : Measurable fun p : S => (((p.1.1.1, ⟨p.1.1.2, p.2⟩), p.1.2) : (HField × Chords) × ℝ≥0) :=
        ((measurable_fst.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_subtype_coe)).subtype_mk)).prodMk
          (measurable_snd.comp measurable_subtype_coe)
      refine meas_eq ((meas_cut γ).comp h1) ?_
      funext p
      exact (ite_eq_left p.2).symm
    · refine meas_eq (measurable_fst.comp measurable_subtype_coe) ?_
      funext p
      exact (ite_eq_right p.2).symm
  refine (hΦ.comp_aemeasurable (hX.prodMk hT)).congr ?_
  filter_upwards [hc] with ω hω
  exact ite_eq_left (show (X ω, T ω) ∈ S from hω)

end MoT.S29N0
