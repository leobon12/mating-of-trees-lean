import MoT.S27UCJ
import MoT.S27UCL
import MoT.S27UDB

/-!
# 27.U3a, part O: a good sample and a good point of the model with the same half have the same lists

`same_lists`: the two lists of disks and the list of fillings of the sample are those of the model.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev MoT.Sfc MoT.Sk25 MoT.Sk26 MoT.Sk27

variable {γ : ℝ}

/-- **One sample against the model.** -/
theorem same_lists {h : PlaneField} {η : Contour} {κ : ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} {r : RawChain (Dec hWin 1)} {q : RawChain HField × (ℕ → HField)}
    (hr : IsHalf γ h η 0 .right r) (hm : ∀ r, IsHalf γ h η 0 .right r → ∃ lb, Match γ h η (slow κ ℓ) r lb)
    (hd : Distinct (halfForest γ h η (slow κ ℓ))) (hj : ∀ s, jumps (halfForest γ h η (slow κ ℓ) s).path ⊆ gapLabels (slow κ ℓ))
    {T : HField × Curve → TDisk} (hT : ∀ v ∈ gapLabels (slow κ ℓ), ∀ g c, IsFilled γ g c (gapDisk γ h η (slow κ ℓ) v) → T (g, c) = gapDisk γ h η (slow κ ℓ) v)
    {z : SeedList} {R : ℕ → Curve → Side × SphereMap} (hg : ∀ n, GoodN γ z R (q.2 n)) (hb : beads γ r = beads γ (modelHalf γ q)) :
    ((markMeasure (jumps (halfPair γ κ h η ℓ).1.path) (halfPair γ κ h η ℓ).1.disk, markMeasure (jumps (halfPair γ κ h η ℓ).2.path) (halfPair γ κ h η ℓ).2.disk),
        fillings γ κ h η ℓ) =
      ((listM z (Sk28.pairOf (halfPair γ κ h η ℓ)) R (q.1, modelChords γ q) .left, listM z (Sk28.pairOf (halfPair γ κ h η ℓ)) R (q.1, modelChords γ q) .right),
        listB z T (Sk28.pairOf (halfPair γ κ h η ℓ)) R (q.1, modelChords γ q) fun i => (modelComp γ q i.1 (z i.2)).unsigned) := by
  obtain ⟨t, ht⟩ := half_of_beads hb hr
  obtain ⟨lb, M⟩ := hm _ ht
  obtain ⟨l, hbij, hcell⟩ := cells M hg
  have h1 := lists_of (U := fun i => (modelComp γ q i.1 (z i.2)).unsigned) hbij (fun i hi => hcell i hi.1) hd hj hT
  rw [show Sk28.pairOf (halfPair γ κ h η ℓ) = halfForest γ h η (slow κ ℓ) from S27UD.pairOf_half κ h η ℓ, ← h1.1, ← h1.2, ← h1.2]
  rfl

end MoT.S27UC
