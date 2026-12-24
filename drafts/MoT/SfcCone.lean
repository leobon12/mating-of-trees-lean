import MoT.SfcLength
import MoT.SrfLaws

/-!
# The curve on the cone: Theorem 17.1, Lemma 18.1, Proposition 19.1, Lemma 19.2, Theorem 19.3

`k = γ²`, `K = 16/k`, `w = 2 - k/2`, all `0 < γ < 2`. The bodies are open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- The setting of Theorem 1.9: a `γ`-quantum cone (weight `4 - γ²`) in `(ℂ; 0, ∞)` and, independent of it, the whole-plane
space-filling `SLE_K` from `∞` to `∞`, `ξ` in Lebesgue area time. The curve of the theorem is `quantumCurve γ (h x) (ξ x)`. -/
structure Coupled (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop where
  prob : IsProbabilityMeasure P
  field : HasLawOn P h (coneField γ (4 - γ ^ 2))
  curve : HasLawOn P ξ (curveLaw γ)
  indep : IndepFun h ξ P

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Section 17 -/

/-- (17.2): the reparametrization by quantum area exists, it is a change of clock of the same curve. In the text this is part
of the conventions of Section 17; all statements below use it. -/
theorem quantum_clock (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ := by
  sorry

/-- **Theorem 17.1**, (1.10) of the paper: the law of the path-decorated surface is invariant under a shift by the
deterministic time `t` of the quantum clock and re-rooting there. -/
theorem thm17_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let X := fun x => onSphere₁ γ (h x) (η x)
    let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
    AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y := by
  sorry

/-! ### Section 18 -/

/-- The conclusions of Lemma 18.1 for the walks of both colours at the times of a set `S`. The clock of `c` is arbitrary. -/
structure GoodWalks (γ : ℝ) (h : PlaneField) (c : Contour) (S : Set ℝ) : Prop where
  /-- unique visits at the cuts -/
  single : ∀ t ∈ S, c.η ⁻¹' {c.η t} = {t}
  /-- each walk goes from the tip to `∞`, which it reaches only at its end -/
  ends : ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c t i
    A.start = pt (c.η t) ∧ A.finish = pole ∧ A.times pole = {1}
  /-- the two walks are the common boundary of past and future -/
  frontier : ∀ t ∈ S, cut c t = (walk (γ ^ 2) c t .left).finiteTrace ∪ (walk (γ ^ 2) c t .right).finiteTrace
  /-- two walks of one colour have a first permanent merger -/
  merge : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    IsLeast (A.tailPairs B) (A.merger B)
  /-- the image of an interval is bounded by the two joining walks -/
  between : ∀ s ∈ S, ∀ t ∈ S, s < t → _root_.frontier (c.interval s t) ⊆
    ⋃ i, ((walk (γ ^ 2) c s i).joinPath (walk (γ ^ 2) c t i)).finiteTrace
  /-- a common length of both banks: diffuse, of full support, finite on prefixes, infinite in total -/
  common : ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c t i; let ν := wallLen γ h A
    IsCommonLength γ h A ν ∧ (∀ a, ν {a} = 0) ∧ (∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) ∧
      (∀ b < 1, ν (Iic b) < ⊤) ∧ ν univ = ⊤
  /-- repeated visits have no length -/
  simple : ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c t i
    wallLen γ h A {a ∈ unitInterval | A.run a ∈ A.multiple} = 0
  /-- neither have visits to a walk of the other colour -/
  other : ∀ s ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i.opp
    wallLen γ h A {a ∈ Ioo 0 1 | A.run a ∈ B.trace} = 0
  /-- nor visits, before the merger, to a walk of the same colour, its common tail included -/
  same : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    wallLen γ h A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0
  /-- the lengths agree on the identified tails -/
  tails : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    ∀ p ∈ A.tailPairs B, wallLen γ h A (Icc (A.merger B).1 p.1) = wallLen γ h B (Icc (A.merger B).2 p.2)
  /-- for `k ≤ 2` the walks are simple, walks of different colours meet only at the ends -/
  low : γ ^ 2 ≤ 2 → ∀ s ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c s i
    A.Simple ∧ Disjoint A.openTrace (walk (γ ^ 2) c t i.opp).openTrace
  /-- and walks of the same colour merge at the first contact -/
  lowMerge : γ ^ 2 ≤ 2 → ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    Disjoint (A.run '' Ico 0 (A.merger B).1) (B.run '' Ico 0 (A.merger B).2)
  /-- the Weyl rule for a smooth change of the field, at the same visits -/
  weyl : ∀ f : ℂ → ℝ, smooth f → ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c t i
    IsCommonLength γ (h + regular ⊤ f) A
      ((wallLen γ h A).withDensity fun a => ENNReal.ofReal (Real.exp (γ / 2 * f (value (A.run a)))))

/-- The visits of a list of prescribed points. -/
def markTimes (c : Contour) (z : ℕ → ℂ) : Set ℝ := range fun n => c.through (z n)

/-- **Lemma 18.1**: for a countable list `z` of prescribed points, a countable list `T` of deterministic quantum times, and
Lebesgue almost every further finite tuple of times, all together on one event. The length is Borel in the data. -/
theorem lemma18_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, GoodWalks γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s)) ∧
      (∀ t i, AEMeasurable (fun x => (walk (γ ^ 2) (η x) t i, wallLen γ (h x) (walk (γ ^ 2) (η x) t i))) P) ∧
      ∀ i, AEMeasurable (fun p : Ω × ℝ =>
        (walk (γ ^ 2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i))) (P.prod volume) := by
  sorry

/-! ### Section 19 -/

/-- The law of one half: the wedge of weight `w = 2 - k/2` decorated by independent chordal space-filling `SLE_K(0;0)` in its
components. -/
def halfLaw (γ : ℝ) : Measure (Chain (DBead γ 1)) :=
  (rawDecorated γ (2 - γ ^ 2 / 2) (fillLaw γ)).map (beads γ)

/-- **Proposition 19.1.** At a fixed quantum time the intrinsic past and the intrinsic future, both directed outwards, are
independent with this law. Physical projection is part of `IsHalf`. -/
theorem prop19_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  sorry

/-- **Lemma 19.2.** For fixed `a` and fixed `t` in one half at `a`, this intrinsic half determines the two increments of
length between `a` and `t`. -/
theorem lemma19_2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) := by
  sorry

/-- The quantum area of the part of the component `V` which the half of side `e` at `a` has filled at the outward time `u`: the
local time of the bead `V`. -/
def filledIn (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (e : Side) (V : Region) (u : ℝ) : ℝ :=
  (planeArea γ h (pt ⁻¹' V ∩ (fun s => c.η (a + e.sign * s)) '' Icc 0 u)).toReal

/-- **Lemma 19.2 for one bead** (Section 27.6, "a local consequence of the proof of Lemma 19.2"; `docs/reading/sections-17-20.md`, N19.5 (a),
`docs/reading/sections-27-28.md`, GapB). For each side one Borel function `g` of a decorated bead and a local time: at every fixed `a`, for all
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
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1)) := by
  sorry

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
              ∀ u, 0 ≤ u → g (beads γ r) u = Z x (a + e.sign * u) - Z x a := by
  sorry

end MoT.Sfc
