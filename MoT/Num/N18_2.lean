import MoT.Num.N18_2Bank

/-!
# 18.2: real readings and sides at all passages

`paper/proof.tex`, lines 7513 to 7547 (label `l:visits`). The order and the merging come from the local rule at all meetings of the walks
(`MoT.Pf.S18_N1.n18_1`) and from the order of several visits of one point (`MoT.Pf.S21_O2.visits_order`), the offsets on the banks from
`N18_2.n18_2_bank`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open N18_2

variable {Ω : Type} [MeasurableSpace Ω]

/-- **18.2.** Almost surely, for all passages `(a q, s)` of all walks of both colours from the marks `z` (`s` is any real number: the clock is the logarithm
of the capacity, so all passages after the launch are there), with the one representative `h` of the field:
1. Every passage is a simple directed germ with a continuous lift of its secants. For every lift `A` on an arc there is one real offset `C`, in
   `∓χπ/2 + P ℤ`, which is read on both banks in every chart, and `C + χ A` is the height of the passage; if `A` is changed by `n` turns, `C`
   becomes `C - n P`. Two passages with a common forward germ have the same height along it (`matchedOut`), so `C` is the same for every representative.
2. For finitely many passages at one point with pairwise distinct forward germs there are distinct real heights, and for each pair the one with the higher height is on
   the closed right side of the other, which is on its closed left side, before and after; the real difference is in `Λ ∩ (0, kλ/2)`.
3. Every reading of a difference, from either side, is in `Λ ∩ (0, kλ/2)` with its sign; `2λ - πχ = kλ/2`.
`q = q'` with `s ≠ t` is allowed: two visits of one ray. -/
theorem n18_2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (z : ℕ → ℂ) (h : Ω → PlaneField) (X : Ω → ℕ × Side → Ray) (hX : WalkFamily (γ ^ 2) P z h X) :
    2 * lam (γ ^ 2) - π * chi (γ ^ 2) = γ ^ 2 * lam (γ ^ 2) / 2 ∧
    ∀ᵐ x ∂P,
      let k := γ ^ 2
      let a := fun q : ℕ × Side => walkPass k (z q.1) q.2 (X x q)
      ((∀ q s, (a q).localArc s) ∧
        (∀ (q : ℕ × Side) (s₁ s₂ : ℝ) (A : ℝ → ℝ → ℝ), s₁ < s₂ → liftedSecants (Icc s₁ s₂) (a q).pos (a q).arg → liftedSecants (Icc s₁ s₂) (a q).pos A →
          ∃ C : ℝ, (∃ m : ℤ, C = -(colourAngle q.2 * chi k) + m * period k) ∧
            (∀ p ∈ secantDomain (Icc s₁ s₂), C + chi k * A p.1 p.2 = (a q).offset + chi k * (a q).arg p.1 p.2) ∧
            ∀ (n : ℤ) (e : Side), BankOffset k (h x) (a q).pos (Icc s₁ s₂) (fun u v => A u v + 2 * π * n) e (C - n * period k)) ∧
        ∀ (q q' : ℕ × Side) (s t : ℝ), (a q).pos s = (a q').pos t → (a q).sameOut (a q') s t → (a q).matchedOut (a q') k s t) ∧
      (∀ (m : ℕ) (q : Fin m → ℕ × Side) (s : Fin m → ℝ) (p : ℂ), (∀ i, (a (q i)).pos (s i) = p) →
        (Pairwise fun i j => ¬ (a (q i)).sameOut (a (q j)) (s i) (s j)) →
        ∃ y : Fin m → ℝ, Function.Injective y ∧ ∀ i j, y i < y j →
          y j - y i ∈ gapLattice k (q i).2 (q j).2 ∩ Ioo 0 (k * lam k / 2) ∧ RightOf k (a (q i)) (a (q j)) (s i) (s j) (y j - y i)) ∧
      ∀ (q q' : ℕ × Side) (s t : ℝ), (a q).pos s = (a q').pos t → ¬ (a q).sameOut (a q') s t →
        (∃ e d, (a q).signed (a q') k s t e d) ∧
          ∀ e d, (a q).signed (a q') k s t e d → e.sign * d ∈ gapLattice k q.2 q'.2 ∩ Ioo 0 (k * lam k / 2) := by
  have hk : γ ^ 2 ∈ Ioo (0 : ℝ) 4 := ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩
  refine ⟨(window_eq hk).1, ?_⟩
  filter_upwards [Pf.S18_N1.n18_1 γ hγ P z h X hX, n18_2_bank γ hγ P z h X hX] with x ⟨h1, h2⟩ hbank
  intro k a
  have hnm : ∀ (q q' : ℕ × Side) (s t : ℝ), ¬ (a q).sameOut (a q') s t → ¬ (a q).matchedOut (a q') k s t :=
    fun q q' s t hn ⟨u, hu, v, hv, h3, h4, h5⟩ => hn ⟨u, hu, v, hv, h3, h4, h5.1⟩
  have hrule : ∀ (q q' : ℕ × Side) (s t : ℝ), (a q).pos s = (a q').pos t → ¬ (a q).matchedOut (a q') k s t → (a q).rule (a q') k s t :=
    fun q q' s t hst hm => ((h2 q q' s t hst).resolve_left hm).1
  refine ⟨⟨h1, fun q s₁ s₂ A hs ha hA => ?_, fun q q' s t hst hs => ?_⟩, fun m q s p hp hout => ?_, fun q q' s t hst hs => ?_⟩
  · obtain ⟨n, hn⟩ := lift_diff hs hA ha
    refine ⟨(a q).offset - n * period k, ⟨-n, ?_⟩, fun p hp => ?_, fun m e => ?_⟩
    · rw [walk_offset]; push_cast; ring
    · rw [hn p hp, period_eq]; ring
    · have h3 := (hbank q s₁ s₂ hs ha e).turn (n + m) (B := fun u v => A u v + 2 * π * m) fun p hp => by
        show A p.1 p.2 + 2 * π * m = _
        rw [hn p hp]; push_cast; ring
      have h4 : (a q).offset - n * period k - m * period k = (a q).offset - ((n + m : ℤ) : ℝ) * period k := by push_cast; ring
      rw [h4]; exact h3
  · by_contra hm
    exact hm (matched_of_sameOut hk (hrule q q' s t hst hm) (fun e d hd => gap_mem hd) hs)
  · obtain ⟨y, hy, h3⟩ := Pf.S21_O2.visits_order hk (fun i => a (q i)) s p hp (fun i => h1 _ _)
      (fun i j hij => hrule _ _ _ _ ((hp i).trans (hp j).symm) (hnm _ _ _ _ (hout hij))) (fun i j hij => hnm _ _ _ _ (hout hij))
      (fun i j hij e d hd => ((h2 _ _ _ _ ((hp i).trans (hp j).symm)).resolve_left (hnm _ _ _ _ (hout hij))).2.1 e d hd)
    refine ⟨y, hy, fun i j hij => ?_⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := h3 i j hij
    exact ⟨⟨gap_mem g2, sub_pos.2 hij, g1⟩, g3, g5, g2, by rw [neg_sub]; exact g4⟩
  · have hr := hrule q q' s t hst (hnm _ _ _ _ hs)
    refine ⟨hr.1, fun e d hd => ⟨?_, rule_pos hk hr hd (gap_mem hd) (hnm _ _ _ _ hs)⟩⟩
    have := gap_mem hd
    cases e
    · simpa [Side.sign] using lattice_neg this
    · simpa [Side.sign] using this

end MoT.Num
