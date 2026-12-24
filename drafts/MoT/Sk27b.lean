import MoT.ForItems

/-!
# Section 27, the open pieces of 27.4 (task SK27; proofs open)

Text `40a-order.tex` 1 to 272; report `docs/reading/sections-27-28.md`, O1 and O2. Each of the two rows is cut in two:
* `n27_O1`, `n27_O2`: the order is intrinsic. On a set of full measure two records with the same surface are equal.
* `n27_O1b`, `n27_O2b`: the reading is Borel. `FSurf` carries the invariant events of *all* well-formed records, so the reading must be a measurable
  function on records which is constant on the classes of `SameSurf`. This does not follow from the first part alone (`handoffs/SK27.md`).
  Changed on 24 December: before, `SameRec` for ALL records was asked, which is false (`S27OD.no_line`, `S27OD.no_wedge`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk27

open MoT.For

variable {γ : ℝ}

/-- **27.O1, the order is intrinsic** (`40a-order` 18-112; docs/reading/sections-27-28.md O1). On a set of full measure two forested lines of the same side with the same
surface have the same record: path, times and rooted disks.
Suppliers: 27.F2, 27.F3, 27.F6, 27.F8, 33.M1 (`S33M1.separation`, the stack property). -/
theorem n27_O1 (hγ : γ ∈ Ioo (√2) 2) (s : Side) :
    ∃ 𝒢 : Set (Forest γ s), (∀ᵐ F ∂forestLaw γ s, F ∈ 𝒢) ∧
      ∀ F ∈ 𝒢, ∀ F' ∈ 𝒢, SameRec γ (default, only s F) (default, only s F') → F = F' := by
  sorry

/-- **27.O1, the reading is Borel** (`40a-order` 227-272). A measurable function of records which depends on the surface only and gives back almost
every forested line. Other records can have the surface of a typical line: another clock, the other side, two forests on one line; the function has
the right value on them too. Suppliers: 27.O1, 27.F8, 33.M3 (the other side), 5.M1. -/
theorem n27_O1b (hγ : γ ∈ Ioo (√2) 2) (s : Side) :
    ∃ f : Rec γ → Forest γ s, Measurable f ∧ (∀ R R', SameSurf γ R R' → f R = f R') ∧
      ∀ᵐ F ∂forestLaw γ s, WellFormed (default, only s F) ∧ f (default, only s F) = F := by
  sorry

/-- **27.O2, forested wedges, intrinsic** (`40a-order` 114-226; docs/reading/sections-27-28.md O2), positive weight, one or both banks forested: on a set of full measure two
records with the same surface have the same background chain and the same forests.
Suppliers: 27.O1, 27.F2, 27.F6, 4.C2 (residual lengths of a thin bank are null). -/
theorem n27_O2 (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 < W) :
    (∀ s, ∃ 𝒢 : Set (Chain (Bead γ) × Forest γ s), (∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), q ∈ 𝒢) ∧
      ∀ q ∈ 𝒢, ∀ q' ∈ 𝒢, SameRec γ (q.1, only s q.2) (q'.1, only s q'.2) → q = q') ∧
    ∃ 𝒢 : Set (Chain (Bead γ) × Forest γ .left × Forest γ .right),
      (∀ᵐ q ∂(wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right)), q ∈ 𝒢) ∧
      ∀ q ∈ 𝒢, ∀ q' ∈ 𝒢, SameRec γ (q.1, both fun | .left => q.2.1 | .right => q.2.2) (q'.1, both fun | .left => q'.2.1 | .right => q'.2.2) →
        q = q' := by
  sorry

/-- **27.O2, the reading is Borel** (`40a-order` 227-272), for one or both banks forested. Suppliers: 27.O2, 27.O1b, 5.M1, 5.M5. -/
theorem n27_O2b (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 < W) :
    (∀ s, ∃ f : Rec γ → Chain (Bead γ) × Forest γ s, Measurable f ∧ (∀ R R', SameSurf γ R R' → f R = f R') ∧
      ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), WellFormed (q.1, only s q.2) ∧ f (q.1, only s q.2) = q) ∧
    ∃ f : Rec γ → Chain (Bead γ) × Forest γ .left × Forest γ .right, Measurable f ∧ (∀ R R', SameSurf γ R R' → f R = f R') ∧
      ∀ᵐ q ∂(wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right)),
        WellFormed (q.1, both fun | .left => q.2.1 | .right => q.2.2) ∧ f (q.1, both fun | .left => q.2.1 | .right => q.2.2) = q := by
  sorry

end MoT.Sk27
