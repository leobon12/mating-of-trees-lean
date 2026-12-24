import MoT.SkBDef

/-!
# Border pieces of Sections 18, 19 and 20: contacts, walls, arms, one bead, the tree

The bodies are open. `S = markTimes η z ∪ range T` are the visits of countably many prescribed points and countably many fixed times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.SkB

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## Section 18 -/

/-- **18.N18.5.** Almost surely, for prescribed points and prescribed times: the repeated visits of a walk, its contacts with a walk of the other
colour, and its contacts before the merger with a walk of the same colour have no quantum length (the clauses `simple`, `other`, `same` of
`GoodWalks`, all pairs of times on one event). Text: 24-ray 600–723, 37–48. Report: docs/reading/sections-17-20.md N18.5. Suppliers: 18.N18.1, 18.N18.4, 17.N17.4,
17.N17.7, 3.A4, 3.A5. -/
theorem n18_5 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (z : ℕ → ℂ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ s ∈ markTimes η z ∪ range T, ∀ i, let A := walk (γ ^ 2) η s i
        wallLen γ (h x) A {a ∈ unitInterval | A.run a ∈ A.multiple} = 0 ∧
          ∀ t ∈ markTimes η z ∪ range T,
            wallLen γ (h x) A {a ∈ Ioo 0 1 | A.run a ∈ (walk (γ ^ 2) η t i.opp).trace} = 0 ∧
              (s ≠ t → let B := walk (γ ^ 2) η t i
                wallLen γ (h x) A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0) := by
  sorry

/-- **18.N18.7 = Lemma 18.1.** Text: 24-ray 15–35, 550–723. Report: docs/reading/sections-17-20.md N18.7. Suppliers: 17.N17.7, 18.N18.4, 18.N18.5, 18.N18.6, 3.A2, 3.A4,
5.M2, 17.N17.W. -/
theorem n18_7 : type_of% @Sfc.lemma18_1 := by
  sorry

/-! ## 19.N19.1: two walls, two wedges -/

/-- **19.N19.1.** At a fixed `a` there are, for both sides, a list `r` of the fields of the components of the open half in charts, in the order of
the outward curve, measurable, with the walls along the banks (`WallRead`); the two chains of beads are independent wedges of weight
`2 - γ²/2`. Text: 25-halves 19–60. Report: docs/reading/sections-17-20.md N19.1. Suppliers: 15.4 (also at the critical weight, `k = 2`), 16.1, 16.2, 17.N17.2, 17.N17.6,
18.N18.5. -/
theorem n19_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∃ r : Side → Ω → RawChain HField, (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, let η := quantumCurve γ (h x) (ξ x)
        ∃ (V : ℕ → Region) (F : ℕ → SphereMap),
          (∀ n l g, r e x n = some (l, g) → IsComp (openHalf η a e) (V n) ∧ l = (outward η a e).firstIn (V n) ∧
            (∃ y y', ChordChart (F n) (V n) y y') ∧ g = chg γ hWin (localCoord (F n)) (h x)) ∧
          (∀ U, IsComp (openHalf η a e) U → ∃! n, (r e x n).isSome ∧ V n = U) ∧
          ∀ i, WallRead γ (h x) (r e x) F (walk (γ ^ 2) η a i) (bankOf e i)) ∧
      P.map (fun x => (plainBeads γ (r .left x), plainBeads γ (r .right x))) =
        (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) := by
  sorry

/-- **19.N19.1, the walls for every timed list.** At a fixed `a`, almost surely, for every timed list of the half: the wall of colour `i` from `η a` runs
along the banks `bankOf e i` of the beads, in their order, and its length is the bank length. From `n19_1`: charts of one component are equal up
to a dilation, and lengths follow it. Sources as `n19_1`; suppliers: 19.N19.1, 19.N19.3, 3.1. -/
theorem n19_1_walls (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ r V F b, HalfLift γ (h x) η a e r V F b →
        ∀ i, WallRead γ (h x) (forget r) F (walk (γ ^ 2) η a i) (bankOf e i) := by
  sorry

/-! ## 19.N19.4, 19.N19.5: the increments inside one bead -/

/-- **19.N19.4.** At a fixed `a`, almost surely, for every timed list, every bead and almost every time `u` of its interval: the walks of both colours from
the time `a + e.sign * u` up to their mergers with the walks from `a` are, in the chart of the bead, arcs `α i` from the present point to the
extreme points of the covered part on the two banks (`ArmAt`); and these two arcs are exactly the points covered both before and after `u`. Text:
25-halves 133–253. Report: docs/reading/sections-17-20.md N19.4. Suppliers: 17.N17.1, 17.N17.3, 18.N18.1, 19.N19.1, 19.N19.2, 19.N19.3. -/
theorem n19_4 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ n, (r n).isSome → ∀ᵐ u, u ∈ beadTimes η a e (V n) →
        ∃ α : Side → ℝ → Sph, (∀ i, ArmAt γ (h x) η a e r V F b n u i (α i)) ∧
          coveredUpTo η a e (V n) (b n) u ∩ coveredFrom η a e (V n) (b n) u =
            ⋃ i, α i '' Icc 0 ((walk (γ ^ 2) η (a + e.sign * u) i).merger (walk (γ ^ 2) η a i)).1 := by
  sorry

/-- **19.N19.5.** For each side one Borel function `g` of a decorated bead and a local time, chosen before the coupling (it is the length of the arc `α i`
minus the bank length up to the extreme point). At every fixed `a`, almost surely: (a) for all beads at once and almost every pair of times inside
the bead the increment is a difference of two values of `g` (this is `lemma19_2_bead`); (b) for every timed list, every bead and almost every time in
it, the increment from `a` is the value of `g` minus the lengths of the banks of the beads before. Text: 25-halves 133–253. Report: docs/reading/sections-17-20.md
N19.5 (a), (b), (d). Suppliers: 17.N17.6, 17.N17.7, 18.N18.5, 18.N18.6, 18.N18.7, 19.N19.4, 19.N19.U, 3.A4, 5.M1. -/
theorem n19_5 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ g : Side → DBead γ 1 × ℝ → ℝ × ℝ, (∀ e, Measurable (g e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          (∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
            ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
              ∀ i, increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) =
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.2)) -
                  coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1))) ∧
          ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ n l p, r n = some (l, p) → ∀ᵐ u, u ∈ beadTimes η a e (V n) →
            ∀ i, Anc.prefixLen γ (forget r) (bankOf e i) n < ⊤ ∧ increment γ (h x) η i a (a + e.sign * u) =
              coord i (g e (DBead.mk γ p, u - sInf (beadTimes η a e (V n)))) -
                (Anc.prefixLen γ (forget r) (bankOf e i) n).toReal := by
  sorry

/-- **19.N19.5 (c) = Lemma 19.2**, at every fixed time. From `n19_5` for almost every time, then `n17_7`. -/
theorem n19_5_fixed : type_of% @Sfc.lemma19_2 := by
  sorry

/-! ## Section 20 -/

/-- **20.N20.4, the minimum formula** (eq. treeheight). Almost surely, for two of the prescribed points and times, `s < t`, and both colours: the walks
from `s` and `t` have finite length up to their merger, and the minimum of `Z^i` over `[s, t]` is `Z^i_s` minus the length from `s`, and `Z^i_t`
minus the length from `t`. Text: 26-tree 168–180. Report: docs/reading/sections-17-20.md N20.4. Suppliers: 18.N18.6, 19.N19.7, 20.N20.3. -/
theorem n20_4 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (z : ℕ → ℂ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let S := markTimes η z ∪ range T
      ∀ s ∈ S, ∀ t ∈ S, s < t → ∀ i, let A := walk (γ ^ 2) η s i; let B := walk (γ ^ 2) η t i
        let Z := fun u => coord i (lengthPair γ (h x) η u)
        wallLen γ (h x) A (Icc 0 (A.merger B).1) < ⊤ ∧ wallLen γ (h x) B (Icc 0 (A.merger B).2) < ⊤ ∧
          sInf (Z '' Icc s t) = Z s - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal ∧
          sInf (Z '' Icc s t) = Z t - (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal := by
  sorry

/-- **20.N20.5, the tree of one colour.** Almost surely, for both colours: `Z^i` is continuous with infimum `-∞` on both sides; at the prescribed points and
times the tree distance is the length of the arc through the merger, and net lengths are differences of `Z^i`; related times have equal images;
the map from the tree to the plane is continuous; and at the prescribed points and times the walk is read off as the last time at a level.
These are the clauses `cont`, `low`, `dist`, `net`, `glue`, `contMap`, `ray` of `Sfc.TreeOf`, here also for fixed times. Text: 26-tree 180–235.
Report: docs/reading/sections-17-20.md N20.5. Suppliers: 17.N17.1, 18.N18.4, 19.N19.7, 20.N20.1, 20.N20.2, 20.N20.4. -/
theorem n20_5 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (z : ℕ → ℂ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let S := markTimes η z ∪ range T
      ∀ i, let Z := fun u => coord i (lengthPair γ (h x) η u)
        Continuous Z ∧
        (Tendsto (fun t => sInf (Z '' Icc 0 t)) atTop atBot ∧ Tendsto (fun t => sInf (Z '' Icc t 0)) atBot atBot) ∧
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → let A := walk (γ ^ 2) η s i; let B := walk (γ ^ 2) η t i
          treeDist Z s t =
            (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal + (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal) ∧
        (∀ s ∈ S, ∀ t ∈ S, increment γ (h x) η i s t = Z t - Z s) ∧
        (∀ s t, (s, t) ∈ treeRel Z → η.η s = η.η t) ∧
        (∀ a b, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, treeDist Z s t < δ → ‖η.η s - η.η t‖ < ε) ∧
        ∀ t ∈ S, ∀ a ∈ Ico (0 : ℝ) 1, let A := walk (γ ^ 2) η t i
          A.run a = pt (lengthWalk η.η Z t (wallLen γ (h x) A (Icc 0 a)).toReal) := by
  sorry

end MoT.SkB
