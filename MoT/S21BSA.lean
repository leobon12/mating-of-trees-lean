import MoT.Pf.S21_F4

/-!
# S21BSA, 21.F4: the fibers of the curve in quantum time

It comes from `Pf.S21_F4.n21_F4`, which has the finite chains of
links and the bound `M` on the fibers. What is added is the bound on the length of the chains: a chain stays in one fiber, so the
increasing sets of times reached by at most `n` links stop growing after at most `M` steps (`chain_of_fibre`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Pf.S21_H4

namespace MoT.S21BS

/-- The times reached from `s` by at most `n` links. -/
def reach (z : C(ℝ, ℝ × ℝ)) (s : ℝ) (n : ℕ) : Set ℝ := {t | (s, t) ∈ chain z univ n}

theorem reach_mono (z : C(ℝ, ℝ × ℝ)) (s : ℝ) : Monotone (reach z s) :=
  monotone_nat_of_le_succ fun _ _ ht => Or.inl ht

/-- If one more link reaches nothing new, no number of links does. -/
theorem reach_stable {z : C(ℝ, ℝ × ℝ)} {s : ℝ} {n : ℕ} (h : reach z s (n + 1) = reach z s n) (m : ℕ) : reach z s m ⊆ reach z s n := by
  induction m with
  | zero => exact reach_mono z s (Nat.zero_le n)
  | succ m ih =>
    rintro t (ht | ⟨u, hu, hl⟩)
    · exact ih ht
    · rw [← h]
      exact Or.inr ⟨u, ih hu, hl⟩

/-- If at most `M` times are linked to `s`, then `M` links are enough. -/
theorem chain_of_fibre {z : C(ℝ, ℝ × ℝ)} {s : ℝ} {M : ℕ} (hM : {t | (s, t) ∈ linkRel z univ}.encard ≤ M) {t : ℝ}
    (ht : (s, t) ∈ linkRel z univ) : (s, t) ∈ chain z univ M := by
  have hsub : ∀ n, reach z s n ⊆ {t | (s, t) ∈ linkRel z univ} := fun n t ht => mem_iUnion.2 ⟨n, ht⟩
  have hfin : ∀ n, (reach z s n).Finite := fun n => (finite_of_encard_le_coe hM).subset (hsub n)
  have hcard : ∀ n, (reach z s n).ncard ≤ M := fun n => by
    have h1 := (encard_le_encard (hsub n)).trans hM
    rw [← (hfin n).cast_ncard_eq] at h1
    exact_mod_cast h1
  obtain ⟨n, hn, h⟩ : ∃ n ≤ M, reach z s (n + 1) = reach z s n := by
    by_contra hcon
    push Not at hcon
    have key : ∀ n ≤ M + 1, n ≤ (reach z s n).ncard := by
      intro n
      induction n with
      | zero => exact fun _ => Nat.zero_le _
      | succ n ih =>
        intro hn
        have h1 : reach z s n ⊂ reach z s (n + 1) :=
          (reach_mono z s (Nat.le_succ n)).ssubset_of_ne (hcon n (by omega)).symm
        exact (Nat.succ_le_succ (ih (by omega))).trans (ncard_lt_ncard h1 (hfin _))
    have := key (M + 1) le_rfl
    have := hcard (M + 1)
    omega
  obtain ⟨m, hm⟩ := mem_iUnion.1 ht
  exact reach_mono z s hn (reach_stable h m hm)

theorem n21_F4 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        (∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → ∀ s t,
          (η.η s = η.η t ↔ (s, t) ∈ linkRel z univ) ∧ (η.η s = η.η t ↔ (s, t) ∈ chain z univ M)) ∧
        ∀ p, (η.η ⁻¹' {p}).encard ≤ M := by
  refine ⟨6 * (2 * ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ - 1), fun P h ξ hC => ?_⟩
  filter_upwards [MoT.Pf.S21_F4.n21_F4 γ hγ P h ξ hC] with x hx
  obtain ⟨w, hw, hl, hf⟩ := hx
  refine ⟨fun z hz s t => ?_, hf⟩
  obtain rfl : z = w := DFunLike.coe_injective (hz.trans hw.symm)
  refine ⟨hl s t, fun hst => chain_of_fibre ?_ ((hl s t).1 hst), fun hst => (hl s t).2 (mem_iUnion.2 ⟨_, hst⟩)⟩
  have e : {t | (s, t) ∈ linkRel z univ} = (quantumCurve γ (h x) (ξ x)).η ⁻¹' {(quantumCurve γ (h x) (ξ x)).η s} := by
    ext t
    exact (hl s t).symm.trans eq_comm
  rw [e]
  exact hf _

end MoT.S21BS
