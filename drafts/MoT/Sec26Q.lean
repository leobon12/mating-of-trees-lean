import MoT.ForBase

/-!
# Two facts on the area of a disk of given perimeter, for 27.L1 (statements; proofs in `S26QA`)

Asked for by the readers of 27.L1 (`Sec27L.l1_areas`, `l1_areas_record`). Text: 39-transfer 558-574 (the area at perimeter `l`, "in particular the
`p/2` moment is finite", `p = 4/γ²`) and 40-forest 414-424 ("They are locally summable").
Proved with exactly these types: `MoT.S26QA.area_moment`, `MoT.S26QA.area_borel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec26Q

open MoT.For

/-- **Moments of the area at perimeter `l`** (39-transfer 558-574). For `0 < q < p = 4/γ²` the moment of order `q` of the total area of the disk of
perimeter `l` is at most `C l^{2q}`, with one finite constant `C` for all `l > 0`. The case for 27.L1 is `q = p/2 = 2/γ²`: bound `C l^p`. -/
theorem area_moment {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {q : ℝ} (hq : 0 < q) (hq' : q < 4 / γ ^ 2) :
    ∃ C : ℝ≥0, ∀ l : ℝ, 0 < l → ∫⁻ h, qArea γ h univ ^ q ∂diskAt γ 2 l ≤ C * ENNReal.ofReal (l ^ (2 * q)) := by
  sorry

/-- **The area of a rooted disk does not depend on the chart, and is Borel** (40-forest 414-424: "Use the component areas on the open disks").
There is one Borel set `G` of rooted disks, the same for all perimeters, on which the area read in the chosen embedding `d.rep` is a Borel function of
the disk (the function which is this area on `G` and `0` elsewhere is Borel). For every `l > 0`, almost every field `h` of the disk of perimeter `l` has
its rooted disk in `G`, and there the area in the chosen embedding is the area of `h`. -/
theorem area_borel {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) :
    ∃ G : Set (RDisk γ), MeasurableSet G ∧ Measurable (G.indicator fun d => qArea γ d.rep univ) ∧
      ∀ l : ℝ, 0 < l → ∀ᵐ h ∂diskAt γ 2 l, RDisk.mk γ h ∈ G ∧ qArea γ (RDisk.mk γ h).rep univ = qArea γ h univ := by
  sorry

end MoT.Sec26Q
