import MoT.Sec27
import MoT.ForCut

/-!
# Section 27: the exact statements of 27.F2, 27.F6 and 27.F8

Statements only, every proof is `sorry`. The words `levyUp`, `HasMarks`, `markedAfter`, `markedUpTo`, `IsMarkedFilt` are those of
`Sec27`; new are `stopBefore` and `For.closedDisk`.

Typed elsewhere: F2 (b) is also the clause `strict` of `IsGoodPath`; F4 is `ae_isGoodPath` (`LevGood`) and `f4_sup_by_jumps` (`Sec27`);
F6 (a), (b) are `IsGoodPath.core` and `IsGoodPath.disjoint` (`LevGood`); the compact stages of F6 (e) are `For.ae_filled` (`ForOpen`);
F8 is `jumpClock` and `recovery` (`LevGood`), an enumeration of the jumps exists by `bandJump_bij` (`LevTree`).

1. `f2_compensation` takes tests which are predictable for a filtration of the marked process; `f2_compensation_path` is the form of the
   text, a test of (time, path strictly before the time, size, mark).
2. F6 (e), (f) are stated on the filled forest `For.filled` with the product topology of the projections, almost surely under
   `For.forestLaw`.
3. In `f6_continuity_test` the condition on the diameters reads: for every bound of the line coordinate and every `ε > 0` only finitely
   many disks have an image of diameter above `ε`.
4. `f8_ordered_sizes`: the data are the sizes and the order of the jumps in an arbitrary enumeration; times and path are one Borel
   function of them, the same for every enumeration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec27

open MoT.Lev

universe u

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

/-! ## 27.F2 -/

/-- The path strictly before the time `t`: stopped at its left limit. -/
def stopBefore (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 → ℝ := fun s => if s < t then x s else Function.leftLim x t

/-- **F2(a), compensation formula** for nonnegative predictable tests of the size and the mark. -/
theorem f2_compensation (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P)
    {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsMarkedFilt 𝓕 X D P) (F : ℝ≥0 × Ω → ℝ × 𝓓 → ℝ≥0∞)
    (hF : Measurable[MeasurableSpace.prod 𝓕.predictable (inferInstance : MeasurableSpace (ℝ × 𝓓))] (Function.uncurry F)) :
    ∫⁻ ω, ∑' r : jumps (path X ω), F (r, ω) (jump (path X ω) r, D r ω) ∂P =
      ∫⁻ ω, ∫⁻ q : ℝ≥0 × ℝ × 𝓓, F (q.1, ω) q.2 ∂(leb.prod (levyUp p ⊗ₘ K)) ∂P := by
  sorry

/-- **F2(a)**, the form of the text: the test sees the time, the path strictly before the time, the size and the mark. -/
theorem f2_compensation_path (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P)
    (F : ℝ≥0 × (ℝ≥0 → ℝ) × ℝ × 𝓓 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, ∑' r : jumps (path X ω), F (r, stopBefore (path X ω) r, jump (path X ω) r, D r ω) ∂P =
      ∫⁻ ω, ∫⁻ q : ℝ≥0 × ℝ × 𝓓, F (q.1, stopBefore (path X ω) q.1, q.2) ∂(leb.prod (levyUp p ⊗ₘ K)) ∂P := by
  sorry

/-- **F2(b).** At every jump the value before the jump is above every earlier infimum. -/
theorem f2_strict (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), ∀ a, a < r → sInf (path X ω '' Ico a r) < Function.leftLim (path X ω) r := by
  sorry

/-! ## 27.F6, the looptree of a good path: deterministic -/

/-- **F6(c)**, the line coordinate is locally constant off the line. -/
theorem f6_local_line {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (t : ℝ≥0) (ht : ∀ y, 0 ≤ y → contour x t ≠ linePt x y) :
    ∀ᶠ z in 𝓝 (contour x t), ∀ t', contour x t' = z → lineCoord x t' = lineCoord x t := by
  sorry

/-- **F6(c)**, the projection to a circle is locally constant off the circle. -/
theorem f6_local_circle {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) (t : ℝ≥0)
    (ht : ∀ u ∈ Icc 0 (jump x r), contour x t ≠ circlePt x r u) :
    ∀ᶠ z in 𝓝 (contour x t), ∀ t', contour x t' = z →
      modLen (jump x r) (height x r t') = modLen (jump x r) (height x r t) := by
  sorry

/-- **F6(d)**, a continuum from a point to the line which meets the line only at the projection. -/
theorem f6_join_line {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (t : ℝ≥0) :
    ∃ C : Set (Looptree x), IsCompact C ∧ IsConnected C ∧ contour x t ∈ C ∧
      C ∩ linePt x '' Ici 0 = {linePt x (lineCoord x t)} := by
  sorry

/-- **F6(d)**, a continuum from a point to a circle which meets the circle only at the projection. -/
theorem f6_join_circle {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) (t : ℝ≥0) :
    ∃ C : Set (Looptree x), IsCompact C ∧ IsConnected C ∧ contour x t ∈ C ∧
      C ∩ circlePt x r '' Icc 0 (jump x r) = {circlePt x r (height x r t)} := by
  sorry

end MoT.Sec27

/-! ## 27.F6, the filled forest -/

namespace MoT.For

open IGBlueprint

open MoT.Lev

variable {γ : ℝ} {s : Side}

/-- The closed disk of the jump `v` in the filled forest. -/
def closedDisk (F : Forest γ s) (v : ℝ≥0) : Set Pos := diskPt γ bare F v '' closure (pt '' {z : ℂ | 0 < z.im})

/-- **F6(e).** Distinct disks shrink: points of distinct disks have the limit of the roots. -/
theorem f6_disks_shrink (F : Forest γ s) (v : ℕ → ℝ≥0) (hv : Function.Injective v) (w : ℕ → Pos)
    (hw : ∀ k, w k ∈ closedDisk F (v k)) (y : Pos) (hy : Tendsto (fun k => contourPt γ bare F (v k)) atTop (𝓝 y)) :
    Tendsto w atTop (𝓝 y) := by
  sorry

/-- **F6(e).** The looptree sits in the filled forest as a closed subset with its topology. -/
theorem f6_looptree_embeds (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ F : Forest γ s ∂forestLaw γ s,
    ∃ e : Lev.Looptree F.path → Pos, Topology.IsClosedEmbedding e ∧ ∀ t : ℝ≥0, e (Lev.contour F.path t) = contourPt γ bare F t := by
  sorry

/-- **F6(e).** The filled forest is closed; a closed disk meets the looptree in its circle; distinct closed disks are disjoint. -/
theorem f6_closed_disks (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ F : Forest γ s ∂forestLaw γ s,
    IsClosed (filled F) ∧
      (∀ v ∈ jumps F.path, closedDisk F v ⊆ filled F ∧ closedDisk F v ∩ range (contourPt γ bare F) =
        (fun u => contourPt γ bare F (circleTime F.path v u)) '' Icc 0 (jump F.path v)) ∧
      ∀ v ∈ jumps F.path, ∀ v' ∈ jumps F.path, v ≠ v' → Disjoint (closedDisk F v) (closedDisk F v') := by
  sorry

/-- **F6(f), continuity test.** -/
theorem f6_continuity_test (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ F : Forest γ s ∂forestLaw γ s,
    ∀ (E : Type) [MetricSpace E] (f : Pos → E), ContinuousOn f (range (contourPt γ bare F)) →
      (∀ v ∈ jumps F.path, ContinuousOn f (closedDisk F v)) →
      (∀ n ε : ℝ, 0 < ε → {v | v ∈ jumps F.path ∧ lineCoord F.path v ≤ n ∧
        ENNReal.ofReal ε < Metric.ediam (f '' closedDisk F v)}.Finite) →
      ContinuousOn f (filled F) := by
  sorry

end MoT.For

/-! ## 27.F8 -/

namespace MoT.Sec27

open MoT.Lev

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- **F8**, the clock from the jumps with sizes in `(δ, 2δ]`, locally uniformly. -/
theorem f8_band_clock (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly
      (fun (δ : ℝ) (t : ℝ≥0) => p / (cStable p * (1 - (2 : ℝ) ^ (-p))) * δ ^ p *
        ({r | r ≤ t ∧ δ < jump (path X ω) r ∧ jump (path X ω) r ≤ 2 * δ}.ncard : ℝ))
      (fun t => (t : ℝ)) (𝓝[>] 0) := by
  sorry

/-- **F8.** The sizes of the jumps and their order determine the times and the path, by one Borel function. -/
theorem f8_ordered_sizes (hp : 1 < p ∧ p < 2) :
    ∃ Φ : (ℕ → ℝ) × (ℕ → ℕ → Bool) → ℝ≥0 → ℝ, ∃ T : (ℕ → ℝ) × (ℕ → ℕ → Bool) → ℕ → ℝ≥0, Measurable Φ ∧ Measurable T ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → Ω → ℝ), IsPosStable p 1 X P →
        ∀ᵐ ω ∂P, ∀ e : ℕ → ℝ≥0, BijOn e univ (jumps (path X ω)) →
          path X ω = Φ (fun n => jump (path X ω) (e n), fun m n => decide (e m < e n)) ∧
            e = T (fun n => jump (path X ω) (e n), fun m n => decide (e m < e n)) := by
  sorry

end MoT.Sec27
