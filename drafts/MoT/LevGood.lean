import MoT.LevRegen
import MoT.LevTree
import MoT.LevOpen

/-!
# Probabilistic words, part 9: good paths, and the wider form of Lemma 2.2 (task LEV)

* `IsGoodPath`: the deterministic properties of a path from which the looptree facts of §27 follow (`docs/reading/sections-27-28.md`, 4.1). It also serves
  left and right paths, shifted paths and the reversed paths of §35.
* `lemma_2_2_cadlag`: Lemma 2.2 for observed processes with jumps (the text uses it in §32: "Repeat Lemma 2.2").
* `jumpClock`, `recovery`: the time and the path are read from the jumps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-! ## Good paths -/

/-- A good path: what the looptree needs from the path, without probability. -/
structure IsGoodPath (x : ℝ≥0 → ℝ) : Prop where
  cadlag : IsCadlag x
  zero : x 0 = 0
  up : ∀ t, 0 ≤ jump x t
  unbdd : ¬ BddBelow (range x)
  /-- the path goes below its value immediately after each jump -/
  fall : ∀ r ∈ jumps x, ∀ ε, 0 < ε → infOn x r (r + ε) < x r
  /-- strict pre-jump inequality: no jump starts at an infimum over a past interval -/
  strict : ∀ r ∈ jumps x, ∀ a, a < r → sInf (x '' Ico a r) < Function.leftLim x r
  /-- (vertical) -/
  vertical : ∀ t, HasSum (fun r : jumps x => height x r t) (x t - infOn x 0 t)

/-- Test: the path `-t` is good. Its looptree is the line alone. -/
theorem isGoodPath_neg : IsGoodPath fun t => -(t : ℝ) := by
  have hc : Continuous fun t : ℝ≥0 => -(t : ℝ) := by fun_prop
  have hj : ∀ t, jump (fun t : ℝ≥0 => -(t : ℝ)) t = 0 := fun t => by
    rw [jump, hc.continuousWithinAt.leftLim_eq, sub_self]
  have he : ∀ r, r ∉ jumps fun t : ℝ≥0 => -(t : ℝ) := fun r hr => by
    have : 0 < jump (fun t : ℝ≥0 => -(t : ℝ)) r := hr
    exact absurd this (by rw [hj]; exact lt_irrefl _)
  refine ⟨hc.isCadlag, by simp, fun t => (hj t).ge, ?_, fun r hr => (he r hr).elim, fun r hr => (he r hr).elim, fun t => ?_⟩
  · rintro ⟨m, hm⟩
    have := hm ⟨⟨|m| + 1, by positivity⟩, rfl⟩
    change m ≤ -(|m| + 1) at this
    linarith [neg_abs_le m]
  · have : IsEmpty (jumps fun t : ℝ≥0 => -(t : ℝ)) := ⟨fun r => he r r.2⟩
    have h : infOn (fun t : ℝ≥0 => -(t : ℝ)) 0 t = -(t : ℝ) := by
      refine IsLeast.csInf_eq ⟨⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact neg_le_neg (NNReal.coe_le_coe.2 hs.2)
    simp only [h, sub_self]
    exact hasSum_empty

/-- Almost every path of the spectrally positive stable process is good. -/
theorem ae_isGoodPath {P : Measure Ω} [IsProbabilityMeasure P] {p c : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c)
    (hX : IsPosStable p c X P) : ∀ᵐ ω ∂P, IsGoodPath (path X ω) := by
  sorry

/-- **Lemma 27.1**, the deterministic part. -/
theorem IsGoodPath.core {x : ℝ≥0 → ℝ} (h : IsGoodPath x) : IsLooptreeCore x := by
  sorry

/-- **Lemma 27.1**, the geodesics. No later number of the text uses them. -/
theorem IsGoodPath.geodesic {x : ℝ≥0 → ℝ} (h : IsGoodPath x) : IsGeodesic (Looptree x) := by
  sorry

/-- Circles of different jumps are disjoint, and no circle meets the line. -/
theorem IsGoodPath.disjoint {x : ℝ≥0 → ℝ} (h : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) :
    (∀ r' ∈ jumps x, r' ≠ r → ∀ u' ∈ Icc 0 (jump x r'), circlePt x r u ≠ circlePt x r' u') ∧
    ∀ y, 0 ≤ y → circlePt x r u ≠ linePt x y := by
  sorry

/-- A prescribed positive position of the line has just one contour time. -/
theorem line_single {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2)
    (hX : IsPosStable p 1 X P) {y : ℝ} (hy : 0 < y) :
    ∀ᵐ ω ∂P, ∀ s, contour (path X ω) s = linePt (path X ω) y → s = lineTime (path X ω) y := by
  sorry

/-- Lemma 27.1 from its parts. -/
theorem lemma_27_1_of_parts {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2)
    (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, IsLooptreePath (path X ω) := by
  filter_upwards [ae_isGoodPath hp one_pos hX] with ω h
  exact { h.core with geodesic := h.geodesic }

/-! ## The jumps determine time and path -/

/-- Formula (forestclock): `t = lim (p/c_p) δ^p #{r ≤ t : l_r > δ}`, locally uniformly. -/
theorem jumpClock {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2)
    (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly
      (fun (δ : ℝ) (t : ℝ≥0) => p / cStable p * δ ^ p * ({r | r ≤ t ∧ δ < jump (path X ω) r}.ncard : ℝ)) (fun t => (t : ℝ))
      (𝓝[>] 0) := by
  sorry

/-- The path is one measurable function of the point measure of its jumps. -/
theorem recovery {p c : ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c) :
    ∃ Φ : Measure (ℝ≥0 × ℝ) → ℝ≥0 → ℝ, Measurable Φ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → Ω → ℝ), IsPosStable p c X P →
        ∀ᵐ ω ∂P, path X ω = Φ (markMeasure {t | jump (path X ω) t ≠ 0} (jump (path X ω))) := by
  sorry

/-! ## Lemma 2.2 with jumps -/

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The mark of the gap `v` for an observed process with jumps: the increment path, with the value at the closing time, and the lifetime. -/
def gapMarkD (ℓ : ℝ≥0 → ℝ≥0) (x : ℝ≥0 → E) (v : ℝ≥0) : (ℝ≥0 → E) × ℝ≥0 :=
  (piece x (invL ℓ v) (invR ℓ v), invR ℓ v - invL ℓ v)

/-- **Lemma 2.2** for an observed process which is only right continuous with left limits. -/
theorem lemma_2_2_cadlag {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P)
    {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∃ n : Measure ((ℝ≥0 → E) × ℝ≥0), SigmaFinite n ∧ n {q | q.2 = 0} = 0 ∧
      (∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (t ^ (-β) / Real.Gamma (1 - β))) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMarkD (path ℓ ω) (path X ω))) (leb.prod n) P := by
  sorry

end MoT.Lev
