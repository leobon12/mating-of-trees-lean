import MoT.Pf.S19_N1p
import MoT.Pf.S18_N8
import MoT.Pf.S17_N1
import MoT.Pf.S17_N17_3
import MoT.Pf.S18_main

/-!
# 19.N19.1: the full length of the pieces on the walls

The two premises of the full length of the pieces are discharged: the halves are the closures of their
interiors (17.N17.1, carried from the curve to the quantum clock), and the walls are locally injective
(18.N18.8). The order of the pieces is `S19_N1z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1q

open MoT MoT.Sfc MoT.Anc MoT.S19 MoT.Pf.S19_N1 MoT.Pf.S19_N1o MoT.Pf.S19_N1p

variable {Ω : Type} [MeasurableSpace Ω]

lemma rootGood (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) : RootGood γ P h ξ := by
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0).1] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), hs⟩

lemma rootClock (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) : RootClock γ P h ξ := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.1⟩

lemma halvesRegular (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) : HalvesRegular γ P h ξ := by
  have h1 := MoT.Pf.S17_N1.n17_1_balls γ hγ
  rw [← hC.curve.2] at h1
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, ae_of_ae_map hC.curve.1 h1] with x hx hr
  intro η e
  obtain ⟨-, -, -, -, -, τ, -, hτ0, hτ⟩ := hx
  have key : halfImage (ξ x) 0 e = halfImage η 0 e := by
    rw [hτ]
    cases e
    · show (η.η ∘ τ) '' Iic 0 = η.η '' Iic 0
      rw [image_comp, τ.image_Iic, hτ0]
    · show (η.η ∘ τ) '' Ici 0 = η.η '' Ici 0
      rw [image_comp, τ.image_Ici, hτ0]
  rw [← key]
  exact hr.2.2 0 e

lemma wallsLocal (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) : WallsLocal γ P h ξ := by
  filter_upwards [MoT.Pf.S18_N8.n18_8 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  exact fun i a ha => hs 0 (Or.inl (Or.inr ⟨0, rfl⟩)) i a ha

/-- The time intervals of the pieces carry all the length of each wall. -/
theorem fullLength (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hA : PieceCharts γ P h ξ) : FullLength γ P h ξ :=
  fullLength_of γ P h ξ (rootGood γ hγ P h ξ hC) (rootClock γ hγ P h ξ hC) hA (halvesRegular γ hγ P h ξ hC)
    (wallsLocal γ hγ P h ξ hC)

end MoT.Pf.S19_N1q
