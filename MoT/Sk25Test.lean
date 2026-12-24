import MoT.Sk25Def

/-!
# Section 25, truth tests. All proved -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk25

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp

/-- The projection of a curve to a target is unique, for every curve, without any condition. -/
theorem projectsTo_unique {A b b' : Curve} {x : Sph} (h : A.projectsTo half x b) (h' : A.projectsTo half x b') : b = b' := by
  by_cases h0 : x = A.start
  · have e := h.2
    have e' := h'.2
    rw [ite_eq_left h0] at e e'
    rw [e, e']
  · obtain ⟨Q, hQ⟩ := (Lib.N36_2Fin.projects_iff h.1 h0).1 h
    obtain ⟨Q', hQ'⟩ := (Lib.N36_2Fin.projects_iff h.1 h0).1 h'
    exact Lib.N49_2Fin.prj_unique hQ hQ'

/-- So `chordOf` is the chord whenever there is one: no choice is hidden in it. -/
theorem chordOf_eq {A b : Curve} (h : A.projectsTo half pole b) : chordOf A = b :=
  projectsTo_unique (Classical.epsilon_spec (p := fun b => A.projectsTo half pole b) ⟨b, h⟩) h

/-- Inwards and outwards: an involution. -/
theorem turnEnds_turnEnds (c : Curve) : turnEnds (turnEnds c) = c := by
  have h : exchange ∘ exchange = id := funext Lib.N3_2.exchange_exchange
  unfold turnEnds
  rw [Lib.N6_5.rev_map_exchange, Lib.N6_5.rev_rev,
    Lib.N73_1Fin.map_map_univ c Lib.N17_2Rev.continuous_exchange Lib.N17_2Rev.continuous_exchange, h, Curve.map, Function.id_comp]
  exact IGBlueprint.Lib.N42_1Fin.ofFun_run c

theorem readIn_turnEnds (h : HField) (A : Curve) : readIn (h, fun _ => turnEnds A) = A := turnEnds_turnEnds A

end MoT.Sk25
