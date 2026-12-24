import MoT.Pf.S21_main

/-!
# Theorem 21.1 with the vertices of the seeds, and with the smaller constant

`MoT.Pf.S21_main.thm21_1` bounds, over each point of the plane, the number of the classes with at least two times. Here the vertices of the seeds (the
ends of the branches of the countable family) are counted too: `thm21_1_core`; and the bound is `N = ⌈k / (2 (4 - k))⌉` instead of `2 N - 1`:
`thm21_1_sharp`. `bound_eq`: the bound on `ℕ` is the number of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
namespace MoT.FullTA
open MoT MoT.Sfc

/-- `N = ⌈k / (2 (4 - k))⌉`, `k = γ²`. -/
def N (γ : ℝ) : ℕ := ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊

theorem ratio_pos {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : 0 < γ ^ 2 / (2 * (4 - γ ^ 2)) := by
  have h1 := hγ.1
  have h3 : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  positivity

/-- The natural-number bound is the number of the text, in ℤ with the ordinary ceiling: nothing is cut off. -/
theorem bound_eq {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ((2 * N γ - 1 : ℕ) : ℤ) = 2 * ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉ - 1 ∧ 1 ≤ 2 * N γ - 1 := by
  have hN : 0 < N γ := Nat.ceil_pos.2 (ratio_pos hγ)
  have h : ((N γ : ℕ) : ℤ) = ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉ := Int.natCast_ceil_eq_ceil (ratio_pos hγ).le
  refine ⟨?_, by omega⟩
  rw [← h]; omega

/-- For `k ≤ 8/3` the bound is one, also for `γ` near `0`. -/
theorem bound_one {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (h : γ ^ 2 ≤ 8 / 3) : 2 * N γ - 1 = 1 := by
  have h0 := Nat.ceil_pos.2 (ratio_pos hγ)
  have h1 : N γ ≤ 1 := Nat.ceil_le.2 (by
    rw [Nat.cast_one, div_le_one (by nlinarith)]; nlinarith)
  have h2 : 0 < N γ := h0
  omega

/-- The class of the time `u` in colour `i`. -/
def cls (z : ℝ → ℝ × ℝ) (i : Side) (u : ℝ) : Set ℝ := {v | (u, v) ∈ treeRel (fun r => coord i (z r))}

theorem cls_eq {z : ℝ → ℝ × ℝ} {i : Side} {u v : ℝ} (h : v ∈ cls z i u) : cls z i v = cls z i u := by
  have h : (u, v) ∈ treeRel (fun r => coord i (z r)) := h
  ext w
  exact ⟨fun hw => treeRel_trans h hw, fun hw => treeRel_trans (treeRel_symm h) hw⟩

/-- The vertices of the core of colour `i`: the classes with two times, and those of the seeds (the end points of the
branches). `S` is the set of the times of the countable family. -/
def core (z : ℝ → ℝ × ℝ) (i : Side) (S : Set ℝ) : Set (Set ℝ) := {C | (C.Nontrivial ∨ ∃ s ∈ S, s ∈ C) ∧ ∃ u, C = cls z i u}

/-- From the typed bound to the core with its seeds, for a curve which visits the seeds once. -/
theorem with_seeds {z : ℝ → ℝ × ℝ} {η : ℝ → ℂ} {i : Side} {S : Set ℝ} {n : ℕ} (hn : 1 ≤ n) (p : ℂ)
    (hS : ∀ t ∈ S, η ⁻¹' {η t} = {t})
    (h : {C : Set ℝ | C.Nontrivial ∧ (∃ u, C = cls z i u) ∧ ∃ u ∈ C, η u = p}.encard ≤ (n : ℕ∞)) :
    {C ∈ core z i S | ∃ u ∈ C, η u = p}.encard ≤ (n : ℕ∞) := by
  by_cases hp : ∃ t ∈ S, η t = p
  · obtain ⟨t, ht, rfl⟩ := hp
    refine (encard_le_encard (t := {cls z i t}) ?_).trans (by rw [encard_singleton]; exact_mod_cast hn)
    rintro C ⟨⟨-, u, rfl⟩, v, hv, hvt⟩
    have : v = t := by
      have h1 : v ∈ η ⁻¹' {η t} := hvt
      rwa [hS t ht] at h1
    subst this
    exact (cls_eq hv).symm
  · push Not at hp
    refine (encard_le_encard ?_).trans h
    rintro C ⟨⟨hC | ⟨s, hs, hsC⟩, u, rfl⟩, v, hv, hvp⟩
    · exact ⟨hC, ⟨u, rfl⟩, v, hv, hvp⟩
    · by_cases hn : (cls z i u).Nontrivial
      · exact ⟨hn, ⟨u, rfl⟩, v, hv, hvp⟩
      · have : v = s := (not_nontrivial_iff.1 hn) hv hsC
        exact absurd (this ▸ hvp) (hp s hs)

/-- **Theorem 21.1 with its seeds**: the core with the vertices of the seeds, for every countable list of marks and of times; the bound is `2 N - 1`. -/
theorem thm21_1_core {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ (i : Side) (p : ℂ),
      {C ∈ core (lengthPair γ (h x) (η x)) i (markTimes (η x) z ∪ range T) | ∃ u ∈ C, (η x).η u = p}.encard ≤
        ((2 * N γ - 1 : ℕ) : ℕ∞) := by
  intro η
  have : NeZero (volume : Measure (Fin 0 → ℝ)) := ⟨by
    rw [volume_pi, Measure.pi_of_empty]; exact IsProbabilityMeasure.ne_zero _⟩
  filter_upwards [MoT.Pf.S21_main.thm21_1 γ hγ P h ξ hC, (MoT.SkB.lemma18_1 γ hγ P h ξ hC z T 0).1] with x h1 h2 i p
  obtain ⟨s, hs⟩ := h2.exists
  exact with_seeds (bound_eq hγ).2 p (fun t ht => hs.single t (Or.inl ht)) (h1 i p)

/-- The same with the smaller bound `N`, from the node 21.O3. -/
theorem thm21_1_sharp {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ (i : Side) (p : ℂ),
      {C ∈ core (lengthPair γ (h x) (η x)) i (markTimes (η x) z ∪ range T) | ∃ u ∈ C, (η x).η u = p}.encard ≤
        (N γ : ℕ∞) := by
  intro η
  have : NeZero (volume : Measure (Fin 0 → ℝ)) := ⟨by
    rw [volume_pi, Measure.pi_of_empty]; exact IsProbabilityMeasure.ne_zero _⟩
  filter_upwards [MoT.Pf.S21_O3.n21_O3 γ hγ P h ξ hC, (MoT.SkB.lemma18_1 γ hγ P h ξ hC z T 0).1] with x h1 h2 i p
  obtain ⟨s, hs⟩ := h2.exists
  exact with_seeds (Nat.ceil_pos.2 (ratio_pos hγ)) p (fun t ht => hs.single t (Or.inl ht)) (h1 i p)

end MoT.FullTA
