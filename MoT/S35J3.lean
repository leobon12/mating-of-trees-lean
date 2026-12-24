import MoT.S35J3E
import MoT.S34J1F

/-!
# Piece 35.J3: the records of the chord are functions of the decorated half-plane

`same_words`: if `x'` is another chart of the half-plane decorated by the chord, then forests, net paths, marks, exterior lists and the surfaces cut
at a quantum natural time are the same. The two charts differ by a dilation (part A), all the words follow a dilation if the sample is `Fine`
(parts B, C, D), and almost every sample is `Fine` (part E, with `S34J1.chord_nice` for the lengths of the disks in all charts).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint

namespace MoT.S35J3

open scoped ProbabilityTheory NNReal ENNReal Real Classical in
/-- **35.J3.** Almost surely, for every pair which is the same decorated surface as `(h,c)`: same forests, same process, same marks, same lists of
exterior beads, and the actual cuts at natural time `u` are the same surfaces. -/
theorem same_words : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c),
    ∀ᵐ ω ∂P, ∀ x' : HField × Curve, Zip.deco γ x' = Zip.deco γ (h ω, c ω) →
      (∀ e, Zip.forestOf γ x' e = Zip.forestOf γ (h ω, c ω) e ∧ Zip.netPath γ x' e = Zip.netPath γ (h ω, c ω) e ∧
        Zip.markAt γ x' e = Zip.markAt γ (h ω, c ω) e ∧
        ∀ d', Zip.IsExtList γ x' e d' → ∃ d, Zip.IsExtList γ (h ω, c ω) e d ∧ d.out = d'.out) ∧
      ∀ u, Zip.deco γ (Zip.cutNat γ x' u) = Zip.deco γ (Zip.cutNat γ (h ω, c ω) u) := by
  intro γ Ω _ P h c hγ H
  filter_upwards [ae_fine hγ H (S34J1.chord_nice hγ H)] with ω hω x' hx
  exact hω.words x' hx

end MoT.S35J3
