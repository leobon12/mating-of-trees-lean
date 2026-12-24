import MoT.SkBDef

/-!
# Border pieces of Sections 17 and 19: re-rooting, typical times, the half read by the curve, the pair

Not repeated here because they are proved: 17.N17.1 (`Pf.S17_N1`), 17.N17.2 (`Pf.S17_N17_2`), 17.N17.3 (`Pf.S17_N17_3`), 19.N19.2
(`Pf.S19_N19_2`). See `docs/map.tsv`. The bodies are open.

In all statements about a half the time `a` is fixed and stands before "almost surely"; countably many cuts at once follow by
`ae_all_iff`, a random time independent of the pair, or Lebesgue almost every time, by `n17_6`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.SkB

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## 17.N17.6, 17.N17.7: re-rooting -/

/-- **17.N17.6, Theorem 17.1 with the pair itself.** Re-rooted at a time `τ x` which is independent of field and curve (in particular at a
constant time), the pair of field and curve in the quantum clock is, sample by sample, the similarity by a factor `s x > 0` of the pair of
a new coupling `(h', ξ')` on the same space; and `τ` is independent of the new pair. So everything that holds almost surely at the time zero
for every coupling, and does not see a similarity, holds at each fixed time, and at Lebesgue almost every time (take `Ω × ℝ`); see
`SkB.at_time`, `SkB.at_ae_time`. Text: 23-clock 142–243. Report: docs/reading/sections-17-20.md N17.6. Suppliers: 17.N17.2, 17.N17.3, 17.N17.4, 17.N17.5, 3.A4. -/
theorem n17_6 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (τ : Ω → ℝ) (hτ : AEMeasurable τ P) (hi : IndepFun τ (fun x => (h x, ξ x)) P) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (s : Ω → ℝ), Coupled γ P h' ξ' ∧ AEMeasurable s P ∧ (∀ x, 0 < s x) ∧
      IndepFun τ (fun x => (h' x, ξ' x)) P ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        (rerootField γ (h x) η (τ x), reroot η (τ x)) = similar γ (s x : ℂ) (h' x, quantumCurve γ (h' x) (ξ' x)) := by
  sorry

/-- **17.N17.6, measurability.** For almost every pair of field and curve the curve in the quantum clock, and the decorated surface, are Borel functions of the
pair. With `n17_6` this gives `thm17_1` (`SkBJoin`), whose statement contains the measurability. The model is the choice of Borel versions in the proof of
`Pf.S17_N17_3.quantum_clock`. Suppliers: 17.N17.3, 3.A2. -/
theorem n17_6_meas (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    AEMeasurable (fun p : PlaneField × Contour => quantumCurve γ p.1 p.2) ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) ∧
      AEMeasurable (fun p : PlaneField × Contour => onSphere₁ γ p.1 (quantumCurve γ p.1 p.2))
        ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) := by
  sorry

/-- **17.N17.6, the curve at the new root.** In area time the curve re-rooted at an independent (or fixed) quantum time has no property which a
curve of the law `curveLaw γ` has with probability zero. So the Borel versions chosen for almost every curve, `rootWalks` and `walk`, may be
used at these times, whatever the similarity `s` of `n17_6` depends on. From the same proof: at a point drawn by the area the curve re-rooted
there has exactly the law `curveLaw γ`, independent of field and point (17.N17.2); then the scaling of `n17_7` for a fixed time. Report: docs/reading/sections-17-20.md
2.1, N17.2, N17.7. Suppliers: 17.N17.2, 17.N17.3, 17.N17.6. -/
theorem n17_6_curve (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (τ : Ω → ℝ) (hτ : AEMeasurable τ P) (hi : IndepFun τ (fun x => (h x, ξ x)) P)
    (N : Contour → Prop) (hN : ∀ᵐ c ∂curveLaw γ, N c) :
    ∀ᵐ x ∂P, N (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) (τ x))) := by
  sorry

/-- **17.N17.7, the scaling behind "typical times".** Adding the number `b x`, independent of field and curve, to the field multiplies the
quantum clock by `e^{γ b}`, and gives a similarity of the pair of a new coupling, independent of `b`. With a random `b` which has a density,
the fixed time `t ≠ 0` becomes the time `e^{γ b} t`, whose law has a density: a property which does not see similarities and constants, and
holds at almost every time, holds at each fixed `t ≠ 0`; see `SkB.at_fixed_time`. Text: 24-ray 550–600. Report: docs/reading/sections-17-20.md N17.7. Suppliers: 17.N17.2,
17.N17.3, 17.N17.6, 4.L4 (`cone_shift`). -/
theorem n17_7 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (b : Ω → ℝ) (hb : AEMeasurable b P) (hi : IndepFun b (fun x => (h x, ξ x)) P) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (s : Ω → ℝ), Coupled γ P h' ξ' ∧ AEMeasurable s P ∧ (∀ x, 0 < s x) ∧
      IndepFun b (fun x => (h' x, ξ' x)) P ∧
      ∀ᵐ x ∂P, quantumCurve γ (shift (h x) (b x)) (ξ x) =
          retime (quantumCurve γ (h x) (ξ x)) (fun t => Real.exp (-(γ * b x)) * t) ∧
        (shift (h x) (b x), quantumCurve γ (shift (h x) (b x)) (ξ x)) =
          similar γ (s x : ℂ) (h' x, quantumCurve γ (h' x) (ξ' x)) := by
  sorry

/-! ## 19.N19.3: the half -/

/-- **19.N19.3, first part = Proposition 19.1.** Text: 25-halves 1–108. Report: docs/reading/sections-17-20.md N19.3. Suppliers: 17.N17.3, 17.N17.6, 19.N19.1, 19.N19.2,
5.M2. -/
theorem n19_3 : type_of% @Sfc.prop19_1 := by
  sorry

/-- **19.N19.3, second part: every block has a timed lift.** At a fixed `a`, almost surely, for both sides: the half has a list; for each
component `V` and each block `p` of it there are a chart `F` and the curve `b` of this chart in the quantum clock, continuous on the closed
traversal interval. With `exists_halfLift` every list of the half becomes a `HalfLift`. Report: docs/reading/sections-17-20.md N19.3 ("read from the chain by a landing
map"); report of Sections 21, 22, section 4. Suppliers as for `n19_3`. -/
theorem n19_3_lift (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∃ r, IsHalf γ (h x) η a e r) ∧
        ∀ V p, IsComp (openHalf η a e) V → IsBlock γ (h x) (outward η a e) V p → ∃ F b, BeadLift γ (h x) η a e V p F b := by
  sorry

/-- **19.N19.3, third part: the reading of the half.** At a fixed `a`, almost surely, for both sides and every timed list of the half: the outward
curve visits the blocks in the order of the labels, stays in the closed block during its time interval, the intervals are disjoint, the
times outside the open ones are null, the clock is the area in the block (`HalfRead`). Text: 25-halves 1–108. Report: docs/reading/sections-17-20.md N19.3. Suppliers:
17.N17.1, 17.N17.3, 17.N17.6, 19.N19.1, 19.N19.2 (`n34_3`, `n34_4`: each bead has one interval). -/
theorem n19_3_read (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, ∀ r V F b, HalfLift γ (h x) (quantumCurve γ (h x) (ξ x)) a e r V F b →
      HalfRead γ (h x) (quantumCurve γ (h x) (ξ x)) a e r V b := by
  sorry

/-! ## 19.N19.7: the pair of lengths -/

/-- **19.N19.7 = Theorem 19.3.** Text: 25-halves 258–331. Report: docs/reading/sections-17-20.md N19.7. Suppliers: 17.N17.2, 17.N17.6, 17.N17.7, 17.N17.W, 18.N18.5, 18.N18.7,
19.N19.3, 19.N19.5, 19.N19.6, 3.F4. -/
theorem n19_7 : type_of% @Sfc.thm19_3 := by
  sorry

/-- **19.N19.7, re-rooting the pair.** At a time `τ x` independent of field and curve (in particular at a fixed time, or on `Ω × ℝ` at almost every time):
the net length between `τ` and `τ + t` is the difference of the path, and the path *of the re-rooted field and curve* is the path of the increments from
`τ`. Report: docs/reading/sections-17-20.md N19.7 (proof) and 1.4; used in 23.T8, 26.Tr1. Suppliers: as for `n19_7`, 18.N18.6. -/
theorem n19_7_reroot (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (τ : Ω → ℝ) (hτ : AEMeasurable τ P) (hi : IndepFun τ (fun x => (h x, ξ x)) P) (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      (∀ i, increment γ (h x) η i (τ x) (τ x + t) = coord i (Z (τ x + t) - Z (τ x))) ∧
        lengthPair γ (rerootField γ (h x) η (τ x)) (reroot η (τ x)) = fun u => Z (τ x + u) - Z (τ x) := by
  sorry

/-- **19.N19.7, the pair under the other moves of the setting.** Almost surely: the path is a continuous function, zero at zero; adding `b` to the field gives
`e^{γb/2} Z(e^{-γb} ·)`; reversing the curve gives `Z(-·)` with the colours exchanged; a similarity changes nothing. Report: docs/reading/sections-17-20.md N19.7 (proof) and
1.4; used in Section 22 (reversal), 26. Suppliers: as for `n19_7`, 17.N17.2, 3.A4. -/
theorem n19_7_moves (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (b : ℝ) (m : ℂ) (hm : m ≠ 0) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      Continuous Z ∧ Z 0 = 0 ∧
        lengthPair γ (shift (h x) b) (quantumCurve γ (shift (h x) b) (ξ x)) =
          (fun u => Real.exp (γ * b / 2) • Z (Real.exp (-(γ * b)) * u)) ∧
        lengthPair γ (h x) (retime η fun u => -u) = (fun u => (Z (-u)).swap) ∧
        lengthPair γ (similar γ m (h x, η)).1 (similar γ m (h x, η)).2 = Z := by
  sorry

end MoT.SkB
