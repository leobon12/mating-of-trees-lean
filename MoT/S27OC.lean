import MoT.S27OCK
import MoT.S27OA
import MoT.S27OCDef

/-!
# 27.O2: singly and doubly forested wedges (40a-order.tex 114-226)

The set of full measure: the wedge is good (`Good`), the forests are rooted at inner points of the banks of
the beads (`Rooted`, by 33.P2), and they lie in the set of 27.O1. On it the proof is deterministic: by `same_of_glued` the glued surface determines the
chain and, on each side, the surface of the forested line; then 27.O1 gives the forest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6

variable {γ : ℝ} {s : Side}

open scoped ProbabilityTheory in
/-- **27.O2, forested wedges, intrinsic** (40a-order 114-226), positive weight, one or both banks forested: on a set of full measure two records with the
same surface have the same background chain and the same forests. -/
theorem n27_O2 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 < W),
    (∀ s, ∃ 𝒢 : Set (Chain (Bead γ) × Forest γ s), (∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), q ∈ 𝒢) ∧
      ∀ q ∈ 𝒢, ∀ q' ∈ 𝒢, SameRec γ (q.1, only s q.2) (q'.1, only s q'.2) → q = q') ∧
    ∃ 𝒢 : Set (Chain (Bead γ) × Forest γ .left × Forest γ .right),
      (∀ᵐ q ∂(wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right)), q ∈ 𝒢) ∧
      ∀ q ∈ 𝒢, ∀ q' ∈ 𝒢, SameRec γ (q.1, both fun | .left => q.2.1 | .right => q.2.2) (q'.1, both fun | .left => q'.2.1 | .right => q'.2.2) →
        q = q' := by
  intro γ hγ W hW
  choose 𝒜 h𝒜 h𝒜' using fun s => S27OA.n27_O1 hγ s
  constructor
  · intro s
    refine ⟨{q | (∃ r, plainBeads γ r = q.1 ∧ Good γ r ∧ Rooted γ r s q.2) ∧ q.2 ∈ 𝒜 s}, ?_, ?_⟩
    · filter_upwards [ae_rooted hγ hW s, Measure.quasiMeasurePreserving_snd.ae (h𝒜 s)] with q a b using ⟨a, b⟩
    · rintro ⟨x, G⟩ ⟨a, b⟩ ⟨x', G'⟩ ⟨a', b'⟩ h
      obtain ⟨h1, h2⟩ := record_of_same (of_only (p := fun t G => ∃ r, plainBeads γ r = x ∧ Good γ r ∧ Rooted γ r t G) a) ⟨s, G, only_self s G⟩
        (of_only (p := fun t G => ∃ r, plainBeads γ r = x' ∧ Good γ r ∧ Rooted γ r t G) a') ⟨s, G', only_self s G'⟩ h
      exact Prod.ext h1 (h𝒜' s G b G' b' (h2 s G G' (only_self s G) (only_self s G')))
  · refine ⟨{q | ((∃ r, plainBeads γ r = q.1 ∧ Good γ r ∧ Rooted γ r .left q.2.1) ∧ q.2.1 ∈ 𝒜 .left) ∧
      (∃ r, plainBeads γ r = q.1 ∧ Good γ r ∧ Rooted γ r .right q.2.2) ∧ q.2.2 ∈ 𝒜 .right}, ?_, ?_⟩
    · have m1 : MeasurePreserving (Prod.map id Prod.fst : Chain (Bead γ) × Forest γ .left × Forest γ .right → Chain (Bead γ) × Forest γ .left)
          ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ((wedge γ W).prod (forestLaw γ .left)) :=
        (MeasurePreserving.id _).prod measurePreserving_fst
      have m2 : MeasurePreserving (Prod.map id Prod.snd : Chain (Bead γ) × Forest γ .left × Forest γ .right → Chain (Bead γ) × Forest γ .right)
          ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ((wedge γ W).prod (forestLaw γ .right)) :=
        (MeasurePreserving.id _).prod measurePreserving_snd
      filter_upwards [m1.quasiMeasurePreserving.ae (ae_rooted hγ hW .left), m2.quasiMeasurePreserving.ae (ae_rooted hγ hW .right),
        m1.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (h𝒜 .left)),
        m2.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (h𝒜 .right))] with q a b c d using ⟨⟨a, c⟩, b, d⟩
    · rintro ⟨x, G, K⟩ ⟨⟨a, b⟩, c, d⟩ ⟨x', G', K'⟩ ⟨⟨a', b'⟩, c', d'⟩ h
      obtain ⟨h1, h2⟩ := record_of_same (x := x) (x' := x') (fun s T hT => by
          cases s
          · obtain rfl := Option.some.inj hT; exact a
          · obtain rfl := Option.some.inj hT; exact c) ⟨.left, G, rfl⟩ (fun s T hT => by
          cases s
          · obtain rfl := Option.some.inj hT; exact a'
          · obtain rfl := Option.some.inj hT; exact c') ⟨.left, G', rfl⟩ h
      exact Prod.ext h1 (Prod.ext (h𝒜' .left G b G' b' (h2 .left G G' rfl rfl)) (h𝒜' .right K d K' d' (h2 .right K K' rfl rfl)))

end MoT.S27OC
