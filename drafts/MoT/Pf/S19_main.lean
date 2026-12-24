/-
Theorem 17.1, Lemma 18.1, Proposition 19.1, Lemma 19.2 (both forms) and Theorem 19.3, with the statements of
`MoT/SfcCone.lean`, assembled from the typed pieces.

* 17.1: `MoT.Pf.S17_main`; 18.1: `MoT.Pf.S18_main`; 19.1: `MoT.Pf.S19_mainA`.
* 19.2: the reading of 19.N19.5 (`MoT.Pf.S19_N5`).
* 19.3: `S19_N7.thm19_3`.
-/
import MoT.Pf.S17_main
import MoT.Pf.S18_main
import MoT.Pf.S19_mainA
import MoT.Pf.S19_N5
import MoT.Pf.S19_N7

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology

namespace MoT.Pf.S19_main

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### The halves at the time zero -/

theorem halvesZero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    type_of% (MoT.Pf.S19_mainA.halvesZero γ hγ P h ξ hC) :=
  MoT.Pf.S19_mainA.halvesZero γ hγ P h ξ hC

/-! ### Lemma 19.2 -/

theorem lemma19_2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    type_of% (MoT.Sfc.lemma19_2 γ hγ P h ξ hC a e u hu) :=
  MoT.Pf.S19_N5.lemma19_2 γ hγ P h ξ hC a e u hu

theorem lemma19_2_bead (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    type_of% (MoT.Sfc.lemma19_2_bead γ hγ P h ξ hC) :=
  MoT.Pf.S19_N5.lemma19_2_bead γ hγ P h ξ hC

/-! ### Theorem 19.3 -/

theorem thm19_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    type_of% (MoT.Sfc.thm19_3 γ hγ) :=
  MoT.Pf.S19_N7.thm19_3 γ hγ

/-! ### The statements are those of `MoT/SfcCone.lean` -/

example : type_of% @MoT.Sfc.lemma19_2 := @lemma19_2
example : type_of% @MoT.Sfc.lemma19_2_bead := @lemma19_2_bead
example : type_of% @MoT.Sfc.thm19_3 := @thm19_3

end MoT.Pf.S19_main
