import MoT.S35Z2BB

/-!
# 31.B2a, part C: the disks of the chord have a Borel normal form

`RDisk γ` is a quotient by the affine maps, and is not known to be a standard Borel space. The normal form is that of 35.Z2b (`S35Z2B.exists_nf`: the chart
in which one third of the boundary length is on each side of `[0,1]`). Here: it is right on a *measurable* set `D` of disks, which contains all disks of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2A

open MoT.For MoT.Zip MoT.S34J1

variable {γ : ℝ}

/-- **The Borel normal form of the disks of the chord.** `D` is a measurable set of disks, `r` the normal form. -/
theorem exists_normal (hγ : Range γ) : ∃ (D : Set (RDisk γ)) (r : RDisk γ → HField), MeasurableSet D ∧ Measurable r ∧
    (∀ d ∈ D, RDisk.mk γ (r d) = d) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve), Setting γ P h c →
      ∀ᵐ ω ∂P, ∀ e U b, IsBubble (capOf (c ω)) e U b → RDisk.mk γ (bubbleField γ (h ω) b) ∈ D := by
  obtain ⟨A, N, a1, a2, b1, b2, a4, a5, n1, n2⟩ := S35Z2B.exists_nf hγ
  have hD : ∀ g, diskSet γ A a4 (RDisk.mk γ g) ↔ g ∈ A := fun g => Iff.rfl
  refine ⟨{d | diskSet γ A a4 d} ∪ {d | d = default}, N, MeasurableSet.union ?_ ?_, a2, ?_, fun Ω _ P h c H => ?_⟩
  · exact a1
  · have e : RDisk.mk γ ⁻¹' {d | d = default} = consts := by ext g; exact mk_default (Zrange hγ).1
    have h1 : MeasurableSet (RDisk.mk γ ⁻¹' {d | d = default}) := by rw [e]; exact measurableSet_consts
    exact h1
  · rintro d (hd | hd)
    · obtain ⟨g, rfl⟩ := Quot.exists_rep d
      exact n1 g ((hD g).1 hd)
    · rw [show d = default from hd]; exact n2
  · filter_upwards [S35Z2B.chord_in hγ H a1 b1 b2 a4 a5] with ω hω e U b hb
    exact (hω e U b hb).imp (fun h => (hD _).2 h) fun h => h

end MoT.S31B2A
