import MoT.Sk24Def
import MoT.SrfPoisson
import QuantumZipper.Proofs.Section5.TVLocal

/-!
# Section 24, first part, the tagged bead: rows 24.N1b, 24.N6b and Lemma 24.3 (statements, proofs open)

Text 34-potential 42-64 and 278-340; report docs/reading/section-24.md, nodes N1 (b), (c) and N6b. `2 < k < 4`, `k = γ²`, `w = 2 - k/2`.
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

/-- **24.N1b, first part: the beads are the gaps of the records.** Text 34-potential 42-64; report of Section 24 N1 (b), (c). Almost surely, for every list `r₀` of the future
half at the time zero: with the local time at the closing times as new labels the list has the properties `Lists` (one entry for each gap; areas are durations; bank
lengths are the decreases of the coordinates; sums over the entries up to a label) and `Blocks`, and the order of the entries is kept.
Suppliers: 22.C1 (`c22_1`, `c22_1_pinch`), 2.B6, 3.A4, 17.N17.1 (`Sfc.quantum_clock`), 19.N19.1, 19.N19.3. -/
theorem n24_N1b1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Sfc.Coupled γ P h ξ) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsFuture γ P h ξ Z) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P) :
    ∀ᵐ x ∂P, ∀ r₀, Sfc.IsHalf γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) 0 .right r₀ →
      ∃ f : ℕ → ℝ, Lists γ (path ℓ x) (path Z x) (fun n => (r₀ n).map fun p => (f n, p.2)) ∧
        Blocks γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) (path ℓ x) (fun n => (r₀ n).map fun p => (f n, p.2)) ∧
        ∀ n m, (r₀ n).isSome → (r₀ m).isSome → (lab r₀ n < lab r₀ m ↔ f n < f m) := by
  sorry

/-- **24.N1b, second part: the labels are those of a Poisson process.** Text 34-potential 48-52 (`ℓ_*(A_s) = c₀ s`); report of Section 24 N1 (b). There is a constant `C > 0` which
depends on `γ` only, and for each sample a measurable list `r` of the future half, in the charts of the bead measure (radial maximum on the unit circle), labelled by
the local time, whose points are a Poisson process of intensity `ds ⊗ C n_w(dB) ⊗ (law of the filling)`. The factor `c₀` between the two clocks is in `C`.
Proof: 19.1 gives the law of the chain of surfaces; the labels are a function of the chain by the count of the areas larger than `δ` (4.C2c, and `GapClock` for the
local time), the chart by the radial maximum; 4.J1. Suppliers: 24.N1b1, 24.N1, 19.N19.3, 4.C1, 4.C2, 4.J0, 4.J1. -/
theorem n24_N1b2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Sfc.Coupled γ P h ξ →
      ∀ {Z : ℝ≥0 → Ω → ℝ × ℝ}, IsFuture γ P h ξ Z → ∀ {𝓕 : Filtration ℝ≥0 mΩ}, IsIncrFilt 𝓕 Z P → ∀ {β : ℝ}, 0 < β ∧ β ≤ 1 →
      ∀ {ℓ : ℝ≥0 → Ω → ℝ≥0}, IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P →
      ∃ r : Ω → RawChain (Dec hWin 1), AEMeasurable r P ∧
        (∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x) ∧ Blocks γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) (path ℓ x) (r x)) ∧
        IsPoisson (fun x => pointMeasure (r x)) ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal C • beadFill γ)) P := by
  sorry

/-- **24.N6b, first part**: the law of the tagged bead. Text 34-potential 296-325; report of Section 24 N6b (a), (b), (c), (f). Nothing of the curve is used, only that `r` lists the
gaps of the records of `Z` and is Poisson. `Pf.S24_N6a.chain_prefix_tilt` for the marks (bead, filling) with `n = C n_w ⊗ fill`, `x` the left length and a test function
`F` which contains the sum over the right lengths; the factor `Y` of `ℙ°` cancels the normalization of the tag; `Φ₁ = n_w(y e^{-x}) < ∞` by 24.N4b.
Suppliers: 24.N6a, 24.N4b, 4.C1, 4.C2, 4.J0. -/
theorem n24_N6b1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1)
    {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P)
    {r : Ω → RawChain (Dec hWin 1)} (hr : AEMeasurable r P) (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x)) {C : ℝ} (hC : 0 < C)
    (hN : IsPoisson (fun x => pointMeasure (r x)) ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal C • beadFill γ)) P) :
    TagLaw γ P ℓ Z r := by
  sorry

/-- **24.N6b, second part**: a long bank is that of the tagged bead. Text 34-potential 327-340; report of Section 24 N6b (d), (e). `{y > R} ⊆ {Y > R}` and
`ℙ°(y > R) ≥ ℙ°(Y > (1+ε)R) - ℙ°(Y - y > εR)`; the last term is `O(1/R) = o(R^{1-p})` because `p < 2`, that is `k > 2`. The other lengths and areas are functions of
the two remaining chains (`Lists`), so under `y > R` they keep their law. Suppliers: 24.N6b1 (as hypothesis `hT`), 24.N4b. -/
theorem n24_N6b2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1)
    {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P)
    {r : Ω → RawChain (Dec hWin 1)} (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x)) (hT : TagLaw γ P ℓ Z r) :
    TagLong P ℓ Z := by
  sorry

end MoT.Sk24
