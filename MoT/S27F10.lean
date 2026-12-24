import MoT.S27F10A
import MoT.Sk27JoinC

/-!
# 27.F10: Lemma 27.2 with "the least closed relation"

The clauses other than minimality are `Sk27.join27_2`; minimality is
`contourRel_le` (`S27F10A`) with `ae_oneVisit`. The text excludes two visits to the infimum by the density of the increments; here the strong
Markov property at the dyadic times does it: after a visit to the level known at that time the path goes below the level at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27F10

open MoT.Lev MoT.Pf.S27_F5 MoT.Pf.S27_F7a MoT.Pf.S27_F7

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

lemma measurable_iInf_real {α ι : Type*} [Countable ι] {m : MeasurableSpace α} {f : ι → α → ℝ} (h : ∀ i, Measurable (f i)) :
    Measurable fun ω => ⨅ i, f i ω := Measurable.iInf h

/-- The infimum over `[a,q]` is an infimum over countably many times. -/
lemma infOn_eq_iInf {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {a q : ℝ≥0} (haq : a ≤ q) :
    ⨅ k : ℕ × ℕ, x (max a (min ((k.1 : ℝ≥0) / 2 ^ k.2) q)) = infOn x a q := by
  have hin : ∀ k : ℕ × ℕ, max a (min ((k.1 : ℝ≥0) / 2 ^ k.2) q) ∈ Icc a q := fun k =>
    ⟨le_max_left _ _, max_le haq (min_le_right _ _)⟩
  have hb : BddBelow (range fun k : ℕ × ℕ => x (max a (min ((k.1 : ℝ≥0) / 2 ^ k.2) q))) :=
    ⟨infOn x a q, forall_mem_range.2 fun k => infOn_le hx (hin k).1 (hin k).2⟩
  refine le_antisymm (le_infOn haq fun u hu => not_lt.1 fun hlt => ?_) (le_ciInf fun k => infOn_le hx (hin k).1 (hin k).2)
  rcases hu.2.eq_or_lt with e | e
  · obtain ⟨n, hn⟩ := exists_nat_ge q
    have h1 := ciInf_le hb (n, 0)
    simp only [pow_zero, div_one] at h1
    rw [min_eq_right hn, max_eq_right haq] at h1
    rw [e] at hlt
    exact absurd hlt (not_lt.2 h1)
  · obtain ⟨k, h1, h2, h3⟩ := exists_dyadic_near hx.cadlag e hlt
    have h4 := ciInf_le hb k
    rw [min_eq_left h2.le, max_eq_right (hu.1.trans h1)] at h4
    exact absurd h3 (not_lt.2 h4)

/-- Almost surely an infimum over an interval with dyadic ends is reached later only from above, and then passed at once. -/
theorem ae_oneVisit (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, OneVisit (path X ω) := by
  obtain ⟨Y, hm, hY, he⟩ := exists_measurable_version hX
  obtain ⟨𝓕, h𝓕⟩ := exists_filt hY hm
  have key : ∀ a q : ℝ≥0, a < q → ∀ᵐ ω ∂P, ∃ σ, Passage (path Y ω) q σ (infOn (path Y ω) a q) := by
    intro a q haq
    have hq : 0 < q := zero_le.trans_lt haq
    have hS := isStoppingTime_const 𝓕 q
    have hg : Measurable[hS.measurableSpace] fun ω => ⨅ k : ℕ × ℕ, Y (max a (min ((k.1 : ℝ≥0) / 2 ^ k.2) q)) ω := by
      have e : hS.measurableSpace = 𝓕 q := IsStoppingTime.measurableSpace_const 𝓕 q
      rw [e]
      exact measurable_iInf_real fun k => (h𝓕.adapted _).mono (𝓕.mono (max_le haq.le (min_le_right _ _))) le_rfl
    have hgood := MoT.S27F4.ae_isGoodPath hp one_pos hY
    have hlt : ∀ᵐ ω ∂P, (⨅ k : ℕ × ℕ, Y (max a (min ((k.1 : ℝ≥0) / 2 ^ k.2) q)) ω) < path Y ω q := by
      filter_upwards [ae_left_fall hp hY hm q hq, hgood] with ω h1 h2
      exact (infOn_eq_iInf h2 haq.le).trans_lt (h1 a haq)
    filter_upwards [ae_passage hp hY h𝓕 (fun _ => q) hS _ hg hlt, hgood] with ω h1 h2
    have e : (⨅ k : ℕ × ℕ, Y (max a (min ((k.1 : ℝ≥0) / 2 ^ k.2) q)) ω) = infOn (path Y ω) a q := infOn_eq_iInf h2 haq.le
    rwa [e] at h1
  have hall : ∀ᵐ ω ∂P, ∀ a q : ℕ × ℕ, (a.1 : ℝ≥0) / 2 ^ a.2 < (q.1 : ℝ≥0) / 2 ^ q.2 →
      ∃ σ, Passage (path Y ω) ((q.1 : ℝ≥0) / 2 ^ q.2) σ (infOn (path Y ω) ((a.1 : ℝ≥0) / 2 ^ a.2) ((q.1 : ℝ≥0) / 2 ^ q.2)) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun q => ?_
    by_cases h : (a.1 : ℝ≥0) / 2 ^ a.2 < (q.1 : ℝ≥0) / 2 ^ q.2
    · exact (key _ _ h).mono fun ω h1 _ => h1
    · exact Eventually.of_forall fun _ h1 => absurd h1 h
  filter_upwards [hall, he] with ω h1 h2
  rw [h2]
  exact h1

/-- **Lemma 27.2**, with the least closed relation. -/
theorem lemma_27_2 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P), ∀ᵐ ω ∂P,
    IsClosed {q : OnePoint ℝ≥0 × OnePoint ℝ≥0 | contourRel (path X ω) q.1 q.2} ∧
    (∀ R : Setoid (OnePoint ℝ≥0), IsClosed {q : OnePoint ℝ≥0 × OnePoint ℝ≥0 | R q.1 q.2} →
      (∀ r ∈ jumps (path X ω), R r (circleTime (path X ω) r 0)) → contourRel (path X ω) ≤ R) ∧
    (∀ r ∈ jumps (path X ω), r ≠ circleTime (path X ω) r 0 ∧
      {t | contourRel (path X ω) r t} = {(r : OnePoint ℝ≥0), (circleTime (path X ω) r 0 : OnePoint ℝ≥0)}) ∧
    ∀ r ∈ jumps (path X ω), ∀ᵐ h ∂(volume : Measure ℝ).restrict (Icc 0 (jump (path X ω) r)),
      ∀ t, contour (path X ω) t = circlePt (path X ω) r h → t = circleTime (path X ω) r h := by
  intro Ω _ P _ p X hp hX
  filter_upwards [Sk27.join27_2 hp hX, S27F4.ae_isGoodPath hp one_pos hX, ae_oneVisit hp hX, f7_roots hp hX] with ω h1 h2 h3 h4
  exact ⟨h1.1, fun R hR hr => contourRel_le h2 h3 (fun r hj => (h4 r hj).2) hR hr, h1.2⟩

end MoT.S27F10
