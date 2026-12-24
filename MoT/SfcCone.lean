import MoT.SkBJoin

/-!
# The curve on the cone: Theorem 17.1, Lemma 18.1, Proposition 19.1, Lemma 19.2, Theorem 19.3 (statements)

`k = γ²`, `K = 16/k`, `w = 2 - k/2`, all `0 < γ < 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Section 17 -/

/-- **Theorem 17.1**, (1.10) of the paper: the law of the path-decorated surface is invariant under a shift by the
deterministic time `t` of the quantum clock and re-rooting there. -/
theorem thm17_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let X := fun x => onSphere₁ γ (h x) (η x)
    let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
    AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y :=
  MoT.SkB.thm17_1 γ hγ P h ξ hC t

/-! ### Section 18 -/

/-- **Lemma 18.1**: for a countable list `z` of prescribed points, a countable list `T` of deterministic quantum times, and
Lebesgue almost every further finite tuple of times, all together on one event. The length is Borel in the data. -/
theorem lemma18_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, GoodWalks γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s)) ∧
      (∀ t i, AEMeasurable (fun x => (walk (γ ^ 2) (η x) t i, wallLen γ (h x) (walk (γ ^ 2) (η x) t i))) P) ∧
      ∀ i, AEMeasurable (fun p : Ω × ℝ =>
        (walk (γ ^ 2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i))) (P.prod volume) :=
  MoT.SkB.lemma18_1 γ hγ P h ξ hC z T n

/-! ### Section 19 -/

/-- **Proposition 19.1.** At a fixed quantum time the intrinsic past and the intrinsic future, both directed outwards, are
independent with this law. Physical projection is part of `IsHalf`. -/
theorem prop19_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) :=
  MoT.SkB.prop19_1 γ hγ P h ξ hC t

/-- **Lemma 19.2.** For fixed `a` and fixed `t` in one half at `a`, this intrinsic half determines the two increments of
length between `a` and `t`. -/
theorem lemma19_2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) :=
  MoT.SkB.lemma19_2 γ hγ P h ξ hC a e u hu

/-- **Lemma 19.2 for one bead** (Section 27.6, "a local consequence of the proof of Lemma 19.2"). For each side one Borel function `g` of a decorated bead and a local time: at every fixed `a`, for all
beads of the half at once and almost every pair of times inside the bead, the increment of the lengths is the difference of
the two values of `g`. The lengths of the banks of the earlier beads cancel. -/
theorem lemma19_2_bead (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∃ g : Side → DBead γ 1 × ℝ → ℝ × ℝ, (∀ e, Measurable (g e)) ∧
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
          ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
            ∀ i, increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) =
              coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.2)) -
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1)) :=
  MoT.SkB.lemma19_2_bead γ hγ P h ξ hC

/-- **Theorem 19.3.** The increments of length have a continuous version, a two-sided Brownian motion with covariance
`σ² ((1, r), (r, 1))`, `σ > 0`, `-1 < r < 1`, where `σ` and `r` depend on `γ` only. Each half determines the path of its own
increments. -/
theorem thm19_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ σ r : ℝ, 0 < σ ∧ r ∈ Ioo (-1 : ℝ) 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        BrownianPair σ r (fun t x => Z x t) P ∧ (∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x)) ∧
          (∀ t, ∀ᵐ x ∂P, ∀ i, coord i (Z x t) = increment γ (h x) (η x) i 0 t) ∧
          ∀ (a : ℝ) (e : Side), ∃ g : Chain (DBead γ 1) → ℝ → ℝ × ℝ, Measurable g ∧
            ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
              ∀ u, 0 ≤ u → g (beads γ r) u = Z x (a + e.sign * u) - Z x a :=
  MoT.SkB.thm19_3 γ hγ

end MoT.Sfc
