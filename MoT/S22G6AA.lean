import IGBlueprint.S36Jordan
import MoT.S29N0F
import MoT.SfcItemsDef

/-!
# 22.G6a, part A: the chord as a stage

For `K > 4` the stage of an ordinary chord (driver and trace in capacity time) is a Borel function `rd` of the curve. For `K ≥ 8` the filling of 36.2 is
the ordinary chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S22G6A

open MoT.S29N0 (Chords)

open Classical in
/-- The stage read off a curve. -/
def rd (c : Curve) : Stage := if h : c ∈ Chords then S29N0.stg ⟨c, h⟩ else default

theorem measurable_rd : Measurable rd := by
  classical
  exact Measurable.dite (s := Chords) S29N0.measurable_stg measurable_const S29N0.measurableSet_chords

theorem rd_drives {c : Curve} (h : c ∈ Chords) : Zip.Drives (rd c) c := by
  unfold rd; rw [dite_eq_left h]; exact S29N0.drives_stg ⟨c, h⟩

/-- A stage without marks is read off its path. -/
theorem rd_path {a : Stage} (h : Zip.Drives a a.path) (hf : a.toDrive.frozen .bare) : rd a.path = a := by
  have hc : a.path ∈ Chords := ⟨a, h⟩
  obtain ⟨h1, h2, -⟩ := (rd_drives hc).unique h 0
  have h3 : (rd a.path).life = a.life := (rd_drives hc).life.trans h.life.symm
  have h4 : (rd a.path).V = a.V := by
    have e : a.V = fun _ _ _ => 0 := by
      funext s i
      exact hf.2.2.1 s i (by cases s <;> exact Nat.zero_le _)
    rw [e]; unfold rd; rw [dite_eq_left hc]; rfl
  revert h1 h2 h3 h4
  generalize rd a.path = b
  obtain ⟨⟨_, _, _⟩, _⟩ := a
  obtain ⟨⟨_, _, _⟩, _⟩ := b
  rintro h1 h2 h3 h4
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- **The law of the stage read off the chord.** -/
theorem rd_law {K : ℝ} (hK : 4 < K) :
    (chordal K .bare).map rd = stageLaw K .bare ∧ ∀ᵐ c ∂chordal K .bare, c ∈ Chords := by
  have hk : 0 < K := by linarith
  have hw : Word.bare.legal := Lib.N36_2Fin.bare_legal
  obtain ⟨e, X, ⟨hXm, -, hfg⟩, hXa, hlaw⟩ := Lib.N2_6.isStageLaw_stageLaw hk hw.1
  have hp : AEMeasurable Stage.path (stageLaw K .bare) := Lib.PathMeasurable.aemeasurable_path hk hw.1
  have hs := Lib.N72_2Fin.Leg.stage_right hK hw
  have hd : ∀ᵐ a ∂stageLaw K .bare, Zip.Drives a a.path := hs.mono fun a h => ⟨h.1, h.2.2.2.1, h.2.1, h.2.2.1, rfl⟩
  refine ⟨?_, ?_⟩
  · unfold chordal
    rw [AEMeasurable.map_map_of_aemeasurable measurable_rd.aemeasurable hp]
    have h1 : AEMeasurable (rd ∘ Stage.path) (e.law.map X) := by rw [hlaw]; exact measurable_rd.comp_aemeasurable hp
    conv_lhs => rw [← hlaw]
    rw [AEMeasurable.map_map_of_aemeasurable h1 hXa, ← hlaw]
    refine Measure.map_congr ?_
    rw [← hlaw] at hd
    filter_upwards [ae_of_ae_map hXa hd, hfg] with ω h2 h3 using rd_path h2 h3.1
  · unfold chordal
    exact (ae_map_iff hp S29N0.measurableSet_chords).2 (hd.mono fun a h => ⟨a, h⟩)

/-- For `K ≥ 8` the filling is the ordinary chord. -/
theorem fill_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) : 8 ≤ Sfc.kappa' γ ∧ Sfc.chordFill γ = chordal (Sfc.kappa' γ) .bare := by
  have h0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have h8 : 8 ≤ dual (γ ^ 2) := by unfold dual; rw [le_div_iff₀ h0]; linarith
  refine ⟨h8, ?_⟩
  unfold Sfc.chordFill
  rw [Measure.map_congr ((n36_2 (dual (γ ^ 2)) (by linarith)).1.2.2.2 h8)]
  exact (Lib.N9_4Fin.field_chord (by linarith) Lib.N36_2Fin.bare_legal.1).2

end MoT.S22G6A
