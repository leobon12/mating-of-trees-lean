import MoT.Sk24Def
import MoT.SfcLength

/-!
# Section 24, first part, the tagged bead: rows 24.N1b, 24.N6b and Lemma 24.3 (statements, proofs open)

Text 34-potential 42-64 and 278-340. `2 < k < 4`, `k = γ²`, `w = 2 - k/2`.
The setting is the future half at the time zero of the cone with its curve (`Sfc.Coupled`); `Z` is any version of the pair of the lengths on `[0,∞)` (the pair of
`Sfc.lengthPair` is measurable only up to null sets, and a filtration needs a measurable process: see `IsIncrFilt`).

`TagLaw` and `TagLong` are the two halves of Lemma 24.3; `Thm24_3`, proved in `Sk24Join.lean`, is their union for the actual beads.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Sk24

open MoT.Lev
open QuantumZipper.TV (tvDist)

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `Z` is a version of the pair of the boundary lengths after the time zero. -/
def IsFuture (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (Z : ℝ≥0 → Ω → ℝ × ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ t : ℝ≥0, Z t x = Sfc.lengthPair γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) t

/-- The chain before the tagged bead: the point measure of its labels and beads. -/
def chainPre (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (r : Ω → RawChain (Dec hWin 1)) (q : (Ω × ℝ≥0) × ℝ) : Measure (ℝ × Dec hWin 1) :=
  pointMeasure (between 0 (tagLab ℓ Z q) (r q.1.1))

/-- The chain after the tagged bead, up to the end of the prefix, labels counted from that of the tagged bead. -/
def chainPost (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (r : Ω → RawChain (Dec hWin 1)) (q : (Ω × ℝ≥0) × ℝ) : Measure (ℝ × Dec hWin 1) :=
  pointMeasure (between (tagLab ℓ Z q) (ℓ q.1.2 q.1.1) (r q.1.1))

/-- **Lemma 24.3, first half.** Under `ℙ°` with a uniform tag on the right bank of the prefix:
* `inside`: the tag lies in a single bead, inside its right bank, and this bead is closed before `T`;
* `law`: the tagged bead with its additional mark has the law `eq:taglaw`, and its filling is independent of them with the usual chordal law;
* `apart`, `indep`, `same`: the bead with its mark and filling and the two remaining chains are independent, the two chains have one law;
* `mean`: the total right length of the remaining beads has a finite mean. (Their total area is at most `T`, so it is finite.) -/
structure TagLaw (γ : ℝ) (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (r : Ω → RawChain (Dec hWin 1)) : Prop where
  prob : IsProbabilityMeasure (tagLaw P ℓ Z)
  inside : ∀ᵐ q ∂tagExp P ℓ Z, tagLab ℓ Z q ∈ gapLabels (path ℓ q.1.1) ∧ tagClose ℓ Z q ≤ q.1.2 ∧
    bankY Z (q.1.1, tagOpen ℓ Z q) < q.2 * bankY Z q.1 ∧ q.2 * bankY Z q.1 < bankY Z (q.1.1, tagClose ℓ Z q)
  law : HasLawOn (tagExp P ℓ Z) (fun q => (((tagEntry ℓ Z r q).1, tagPos γ ℓ Z r q), (tagEntry ℓ Z r q).2))
    ((tagBead γ).prod (Sfc.fillLaw γ))
  measPre : AEMeasurable (chainPre ℓ Z r) (tagExp P ℓ Z)
  measPost : AEMeasurable (chainPost ℓ Z r) (tagExp P ℓ Z)
  apart : IndepFun (fun q => (tagEntry ℓ Z r q, tagPos γ ℓ Z r q)) (fun q => (chainPre ℓ Z r q, chainPost ℓ Z r q)) (tagExp P ℓ Z)
  indep : IndepFun (chainPre ℓ Z r) (chainPost ℓ Z r) (tagExp P ℓ Z)
  same : (tagExp P ℓ Z).map (chainPre ℓ Z r) = (tagExp P ℓ Z).map (chainPost ℓ Z r)
  mean : ∫⁻ q, ENNReal.ofReal (bankY Z q.1 - tagY ℓ Z q) ∂tagExp P ℓ Z < ⊤

/-- **Lemma 24.3, second half**, `R → ∞`. `close`: the condition `Y > R` may be changed to `y > R`, the length of the right bank of the tagged bead, at a
cost `o(1)` in total variation; `area`, `length`: divided by `R²` and by `R` the total area and the total lengths of the other beads of the prefix tend to zero in
probability, under either condition. The events are given by numbers, the laws are on the whole experiment. -/
structure TagLong (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) : Prop where
  close : Tendsto (fun R : ℝ => tvDist (cond (tagExp P ℓ Z) {q | R < tagY ℓ Z q}) (cond (tagExp P ℓ Z) {q | R < bankY Z q.1})) atTop (𝓝 0)
  area : ∀ ε : ℝ, 0 < ε → ∀ S ∈ ({fun R => {q | R < tagY ℓ Z q}, fun R => {q | R < bankY Z q.1}} : Set (ℝ → Set ((Ω × ℝ≥0) × ℝ))),
    Tendsto (fun R : ℝ => cond (tagExp P ℓ Z) (S R) {q | ε * R ^ 2 < (q.1.2 : ℝ) - ((tagClose ℓ Z q : ℝ) - tagOpen ℓ Z q)}) atTop (𝓝 0)
  length : ∀ ε : ℝ, 0 < ε → ∀ S ∈ ({fun R => {q | R < tagY ℓ Z q}, fun R => {q | R < bankY Z q.1}} : Set (ℝ → Set ((Ω × ℝ≥0) × ℝ))),
    Tendsto (fun R : ℝ => cond (tagExp P ℓ Z) (S R) {q | ε * R < (bankX Z q.1 - tagX ℓ Z q) + (bankY Z q.1 - tagY ℓ Z q)}) atTop (𝓝 0)

end MoT.Sk24
