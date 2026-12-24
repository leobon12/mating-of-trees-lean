import MoT.SkBDef

/-!
# Border pieces of Section 21, and 23.T2: links, records and banks, topology of the intervals

The path is given as a continuous function: `z : C(ℝ, ℝ × ℝ)` with `⇑z = lengthPair γ (h x) η`; it exists almost surely and is unique
(`SkB.n21_path`). 21.H4 (`linkRel` and `chain` are Borel), 21.O1, 21.O2, 21.T1 are proved in `Pf`. The bodies are open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Pf.S21_H4

namespace MoT.SkB

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## 21.H2: records are the banks -/

/-- **21.H2, records.** At a fixed `a`, almost surely, for both sides, every timed list of the half and both colours: at every record time `u` of
the path of the half (`Z^i` at `a + e.sign * u` is the minimum over the times between), the intrinsic half is at the point of its bank
`bankOf e i` at length `-(Z^i - Z^i_a)` from the start. In the future this is the bank `i`, in the past, read outwards, the bank `i.opp`
("colours exchanged"). Text: 29-records 1–28, 28-fibers 164–217. Report of Sections 21, 22 H2. Suppliers: 21.H1, 17.N17.2, 17.N17.6, 18.N18.7, 19.N19.1,
20.N20.4, 20.N20.5, 4.C2. -/
theorem n21_H2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ i u, IsRecord (halfZ Z a e i) u →
        OnBank γ η a e r V b (bankOf e i) u (-halfZ Z a e i u) := by
  sorry

/-- **21.H2, onto.** In the same setting every level `y ≥ 0` is reached at a record time, and every point of a bank, at distance `X` from `0` in the
chart of the bead `n`, is the point of the half at a record time inside the interval of this bead, with the level of its bank length, which is
finite. (Other visits of the same point, which are not records of this colour, exist for `2 < k`; by 21.H3 they are linked to this one.) Same
sources and suppliers as `n21_H2`. -/
theorem n21_H2_onto (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ i,
        (∀ y ≥ 0, ∃ u, IsRecord (halfZ Z a e i) u ∧ halfZ Z a e i u = -y) ∧
          ∀ n, (r n).isSome → ∀ X > 0, bankPos γ (forget r) (bankOf e i) n X < ⊤ ∧
            ∃ u ∈ interior (beadTimes η a e (V n)), IsRecord (halfZ Z a e i) u ∧ b n u = realPt ((bankOf e i).sign * X) ∧
              halfZ Z a e i u = -(bankPos γ (forget r) (bankOf e i) n X).toReal := by
  sorry

/-! ## 21.H1, 21.H3: links and the points of the half -/

/-- **21.H1.** At a fixed `a`, almost surely, for both sides and every timed list: two times of the half which are related for one colour have the same
point of the intrinsic half. Text: 28-fibers 164–217. Report of Sections 21, 22 H1. Suppliers: 21.F0, 17.N17.2, 17.N17.6, 18.N18.5, 19.N19.3, 19.N19.U, 20.N20.4,
20.N20.5. -/
theorem n21_H1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ i, ∀ u ≥ 0, ∀ v ≥ 0,
        (a + e.sign * u, a + e.sign * v) ∈ treeRel (fun t => coord i (Z t)) → SameHat η a e r V b u v := by
  sorry

/-- **21.H3, Theorem 21.2 in a half.** For each `γ` one number `M`: at a fixed `a`, almost surely, for both sides and every timed list, two times of the
half have the same point of the intrinsic half exactly when they are joined by a chain of links with all times on that side of `a`; at most `M`
links are needed. Text: 28-fibers 164–261. Report of Sections 21, 22 H3. Suppliers: 21.F1, 21.F2, 21.F3, 21.F4, 21.H1, 21.T1, 19.N19.3. -/
theorem n21_H3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ u ≥ 0, ∀ v ≥ 0,
          (SameHat η a e r V b u v ↔ (a + e.sign * u, a + e.sign * v) ∈ linkRel z (sideTimes a e)) ∧
            (SameHat η a e r V b u v → (a + e.sign * u, a + e.sign * v) ∈ chain z (sideTimes a e) M) := by
  sorry

/-! ## 21.F0, 21.O3, 21.F4: the plane -/

/-- **21.F0, for every correlated Brownian pair.** Almost surely, for both coordinates: a class of `treeRel` has at most three times; the minima over
two closed rational intervals, one before the other, are different; below the value at `t` each level `y` cuts out an interval around `t` whose
ends are related. (The relation is closed: `Sfc.isClosed_treeRel`, proved.) Text: 28-fibers 1–30. Report of Sections 21, 22 F0. Suppliers: 1.A5, 2.C0; with
19.N19.7 it applies to `Z`. -/
theorem n21_F0 {σ r : ℝ} (hσ : 0 < σ) (hr : r ∈ Ioo (-1 : ℝ) 1) {P : Measure Ω} {Z : ℝ → Ω → ℝ × ℝ} (hZ : BrownianPair σ r Z P) :
    ∀ᵐ x ∂P, ∀ i : Side, let z := fun t => coord i (Z t x)
      (∀ t, {s | (t, s) ∈ treeRel z}.encard ≤ 3) ∧
        (∀ p p' q q' : ℚ, p < p' → p' < q → q < q' → sInf (z '' Icc (p : ℝ) p') ≠ sInf (z '' Icc (q : ℝ) q')) ∧
          ∀ t, ∀ y < z t, ∃ s s', s < t ∧ t < s' ∧ z s = y ∧ z s' = y ∧ (∀ v ∈ Ioo s s', y < z v) ∧ (s, s') ∈ treeRel z := by
  sorry

/-- **21.O3, contains Proposition 21.1.** For each `γ` one number `N`: almost surely over every point `p` there are at most `N` vertices of the core
of the tree of colour `i`, that is classes of `treeRel` with more than one time. (All classes over `p`, leaves included, are finitely many by
`n21_F4`.) Text: 27-offsets 1–37, 130–136. Report of Sections 21, 22 O3, table 1.1. Suppliers: 21.O2 (`Pf.S21_O2.visits_order`), 18.N18.1, 18.N18.6, 20.N20.4,
20.N20.5. -/
theorem n21_O3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ N : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ (i : Side) (p : ℂ), {C : Set ℝ | C.Nontrivial ∧ ∃ t, η.η t = p ∧
          C = {s | (t, s) ∈ treeRel fun v => coord i (lengthPair γ (h x) η v)}}.encard ≤ N := by
  sorry

/-- **21.F4, Theorem 21.2 in the plane.** For each `γ` one number `M`: almost surely two times have the same image exactly when they are joined by a
finite chain of links, at most `M`; and no point has more than `M` visits. Text: 28-fibers 136–163. Report of Sections 21, 22 F4. Suppliers: 21.F0, 21.F1, 21.F3,
21.O3, 17.N17.1, 20.N20.5. -/
theorem n21_F4 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        (∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → ∀ s t,
          (η.η s = η.η t ↔ (s, t) ∈ linkRel z univ) ∧ (η.η s = η.η t ↔ (s, t) ∈ chain z univ M)) ∧
        ∀ p, (η.η ⁻¹' {p}).encard ≤ M := by
  sorry

end MoT.SkB
