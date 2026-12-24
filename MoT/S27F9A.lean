import Mathlib

/-!
# Piece 27.F9, part A: Menger's theorem for proper spaces

In a proper metric space in which between two different points there is always a third one, any two points are joined by an isometric image of an
interval. Proof: a maximal set on which the distance from `a` is an isometry into `[0, dist a b]` is compact, and its image has no gap.
-/

set_option autoImplicit false
noncomputable section

open Set Metric

namespace MoT.S27F9

variable {M : Type*} [MetricSpace M]

/-- A set on which the distance from `a` is an isometry, containing `a` and `b`, with distances at most `dist a b`. -/
structure Straight (a b : M) (S : Set M) : Prop where
  left : a ∈ S
  right : b ∈ S
  le : ∀ p ∈ S, dist a p ≤ dist a b
  isom : ∀ p ∈ S, ∀ q ∈ S, dist p q = |dist a p - dist a q|

theorem Straight.closure {a b : M} {S : Set M} (h : Straight a b S) : Straight a b (closure S) where
  left := subset_closure h.left
  right := subset_closure h.right
  le := fun p hp => closure_minimal (t := {p | dist a p ≤ dist a b}) h.le (isClosed_le (by fun_prop) (by fun_prop)) hp
  isom := fun p hp q hq => by
    have h1 : ∀ p ∈ S, ∀ q ∈ _root_.closure S, dist p q = |dist a p - dist a q| := fun p hp q hq =>
      closure_minimal (t := {q | dist p q = |dist a p - dist a q|}) (h.isom p hp) (isClosed_eq (by fun_prop) (by fun_prop)) hq
    exact closure_minimal (t := {p | dist p q = |dist a p - dist a q|}) (fun p hp => h1 p hp q hq)
      (isClosed_eq (by fun_prop) (by fun_prop)) hp

/-- A point strictly inside a gap can be added. -/
theorem Straight.insert {a b c p₁ p₂ : M} {S : Set M} (h : Straight a b S) (h1 : p₁ ∈ S) (h2 : p₂ ∈ S)
    (hc : dist p₁ c + dist c p₂ = dist p₁ p₂) (h12 : dist a p₁ ≤ dist a p₂)
    (hgap : ∀ p ∈ S, dist a p ≤ dist a p₁ ∨ dist a p₂ ≤ dist a p) :
    Straight a b (insert c S) ∧ dist a c = dist a p₁ + dist p₁ c := by
  have e12 : dist p₁ p₂ = dist a p₂ - dist a p₁ := by
    rw [h.isom _ h1 _ h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12)]
  have hac : dist a c = dist a p₁ + dist p₁ c := by
    linarith [dist_triangle a p₁ c, dist_triangle a c p₂]
  have key : ∀ p ∈ S, dist p c = |dist a p - dist a c| := fun p hp => by
    have t1 := dist_triangle p p₁ c
    have t2 := dist_triangle p c p₂
    have t3 := dist_triangle p p₂ c
    have t4 := dist_triangle p₁ c p
    have t5 := h.isom p hp _ h1
    have t6 := h.isom p hp _ h2
    rw [dist_comm p₂ c] at t3
    rw [dist_comm c p, dist_comm p₁ p] at t4
    have := dist_nonneg (x := p₁) (y := c)
    have := dist_nonneg (x := c) (y := p₂)
    rcases hgap p hp with h3 | h3
    · rw [abs_of_nonpos (by linarith)] at t5 t6 ⊢
      linarith
    · rw [abs_of_nonneg (by linarith)] at t5 t6 ⊢
      linarith
  refine ⟨⟨Or.inr h.left, Or.inr h.right, ?_, ?_⟩, hac⟩
  · rintro p (rfl | hp)
    · linarith [h.le _ h2, dist_nonneg (x := p) (y := p₂)]
    · exact h.le p hp
  · rintro p (rfl | hp) q (rfl | hq)
    · simp
    · rw [dist_comm, key q hq, abs_sub_comm]
    · exact key p hp
    · exact h.isom p hp q hq

/-- **Menger's theorem** for proper spaces. -/
theorem exists_geodesic [ProperSpace M]
    (H : ∀ a b : M, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b ∧ dist a c + dist c b = dist a b) (a b : M) :
    ∃ g : ℝ → M, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t| := by
  have h0 : Straight a b {a, b} := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · rintro p (rfl | rfl) <;> simp
    · rintro p (rfl | rfl) q (rfl | rfl) <;> simp [dist_comm]
  obtain ⟨S, -, hS⟩ := zorn_subset_nonempty {S | Straight a b S} (fun C hC hch hne => by
    obtain ⟨S₀, hS₀⟩ := hne
    refine ⟨⋃₀ C, ⟨⟨S₀, hS₀, (hC hS₀).left⟩, ⟨S₀, hS₀, (hC hS₀).right⟩, ?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro p ⟨T, hT, hp⟩; exact (hC hT).le p hp
    · rintro p ⟨T, hT, hp⟩ q ⟨T', hT', hq⟩
      rcases hch.total hT hT' with h | h
      · exact (hC hT').isom p (h hp) q hq
      · exact (hC hT).isom p hp q (h hq)) _ h0
  have hs : Straight a b S := hS.prop
  have hcl : IsClosed S := closure_subset_iff_isClosed.1 (hS.le_of_ge hs.closure subset_closure)
  have hK : IsCompact S := (isCompact_closedBall a (dist a b)).of_isClosed_subset hcl fun p hp => by
    rw [mem_closedBall, dist_comm]; exact hs.le p hp
  have surj : ∀ l ∈ Icc 0 (dist a b), ∃ p ∈ S, dist a p = l := fun l hl => by
    by_contra hno
    push Not at hno
    have cd : Continuous (dist a) := by fun_prop
    obtain ⟨p₁, h1, m1⟩ := (hK.inter_right (isClosed_le cd continuous_const : IsClosed {p | dist a p ≤ l})).exists_isMaxOn
      ⟨a, hs.left, by simpa using hl.1⟩ cd.continuousOn
    obtain ⟨p₂, h2, m2⟩ := (hK.inter_right (isClosed_le continuous_const cd : IsClosed {p | l ≤ dist a p})).exists_isMinOn
      ⟨b, hs.right, hl.2⟩ cd.continuousOn
    have l1 : dist a p₁ < l := lt_of_le_of_ne h1.2 (hno _ h1.1)
    have l2 : l < dist a p₂ := lt_of_le_of_ne h2.2 (hno _ h2.1).symm
    obtain ⟨c, c1, c2, hc⟩ := H p₁ p₂ fun h => by rw [h] at l1; exact lt_asymm l1 l2
    have hgap : ∀ p ∈ S, dist a p ≤ dist a p₁ ∨ dist a p₂ ≤ dist a p := fun p hp =>
      (le_total (dist a p) l).imp (fun h => m1 ⟨hp, h⟩) fun h => m2 ⟨hp, h⟩
    obtain ⟨h3, h4⟩ := hs.insert h1.1 h2.1 hc (l1.trans l2).le hgap
    have h5 : c ∈ S := hS.le_of_ge h3 (subset_insert _ _) (mem_insert _ _)
    have h6 := dist_pos.2 c1.symm
    have h7 := dist_pos.2 c2
    have h8 := hs.isom _ h1.1 _ h2.1
    rw [abs_sub_comm, abs_of_pos (by linarith)] at h8
    rcases hgap c h5 with h | h <;> linarith
  have : Nonempty M := ⟨a⟩
  choose! g hg using surj
  have e0 : g 0 = a := (dist_eq_zero.1 (hg 0 ⟨le_rfl, dist_nonneg⟩).2).symm
  have e1 : g (dist a b) = b := by
    have h := hg (dist a b) ⟨dist_nonneg, le_rfl⟩
    rw [← dist_eq_zero, hs.isom _ h.1 _ hs.right, h.2, sub_self, abs_zero]
  exact ⟨g, e0, e1, fun s h t h' => by rw [hs.isom _ (hg s h).1 _ (hg t h').1, (hg s h).2, (hg t h').2]⟩

end MoT.S27F9
