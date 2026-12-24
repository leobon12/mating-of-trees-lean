import MoT.SfcCone

/-
18.N18.7t, deterministic against typical times: STATEMENT ONLY. The proof is `sorry`. New: not a node of the text by itself,
it is the part of 18.N18.7 which passes from typical to deterministic times.
Text: paper/proof.tex, Section 18; docs/reading/sections-17-20.md, node N18.7.

CONTENT. Fix a quantum time `t`. Almost surely, for Lebesgue almost every further time `u`, the two walks from `t` and the two
walks from `u` give each other no length: the clauses `other` and `same` of `MoT.Sfc.GoodWalks` (drafts/MoT/SfcCone.lean) for
the pair `(t, u)` and for the pair `(u, t)`, each measured by the length of the walk named first.
 * `n18_5` gives the two clauses at marks and typical times only; `t` here is deterministic.
 * `goodWalks` (the reduction of conjunct 1 of `lemma18_1`) derives from this, with 18.N18.4 to 18.N18.6, the two clauses for two
   deterministic times and for a deterministic time against a mark, by approximation with typical times.
 * Intended proof: under a small change of the field by a nonpositive bump the time `t` becomes a time which moves with the
   size of the change, so `n18_5` for two typical times applies for almost every size; 17.N17-W carries the statement back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- The walks at the time `s`, measured by their own length, give no length to their visits to the walks at the time `t` of
the other colour, nor, if `s ≠ t`, to their visits before the merger to the walk at the time `t` of the same colour. -/
def PairNull (γ : ℝ) (h : PlaneField) (c : Contour) (s t : ℝ) : Prop :=
  ∀ i, (let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i.opp
      wallLen γ h A {a ∈ Ioo 0 1 | A.run a ∈ B.trace} = 0) ∧
    (s ≠ t → let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
      wallLen γ h A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0)

/-- **18.N18.7t.** -/
theorem n18_7t {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ u : ℝ, PairNull γ (h x) (η x) t u ∧ PairNull γ (h x) (η x) u t := by
  sorry

end MoT.Sfc
