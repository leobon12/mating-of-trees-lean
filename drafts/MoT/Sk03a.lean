import MoT.Sk03Def

/-!
# Section 3, open pieces: the class of fields (3.S2) and the good event (3.A2)

Statements to be proved. Report `docs/reading/sections-03-06.md` (nodes F1 to A12), text `paper/parts/05-field.tex`. Suppliers are named by the ids of the
table `reader/SK03.tsv`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

open MoT.Anc

/-! ## 3.S2. The class of fields -/

/-- **3.S2, cells in cells** (05-field 134-148, "a harmonic function smooth on smaller disks, by even reflection at the free diameter").
A law which is dominated by zero boundary field plus continuous function on a disk is so on every smaller disk; a law dominated by
the mixed field plus continuous function on a half-disk is so on every smaller half-disk, and on every disk inside it.
Suppliers: 3.F2 (the Markov property in `S03F2B`, `S03F2C`; `InteractingSLE.GFF.exists_markovMap`). For the last clause the two disks `B`
and `B̄` in the double are disjoint, so `(Z₁ + Z₂ ∘ conj)/√2` is again a zero boundary field. -/
theorem n3_S2a :
    (∀ (z : ℂ) (r : ℝ) (μ : Measure (Fld (ballW z r))), DomGFF (ballW z r) μ → ∀ (z' : ℂ) (r' : ℝ), 0 < r' →
      Metric.closedBall z' r' ⊆ Metric.ball z r → DomGFF (ballW z' r') (μ.map (restrictField (ballW z' r')))) ∧
    (∀ (x r : ℝ) (μ : Measure (Fld (halfBallW x r))), DomMixed x r μ → ∀ x' r' : ℝ, 0 < r' →
      Metric.closedBall (x' : ℂ) r' ⊆ Metric.ball (x : ℂ) r →
        DomMixed x' r' (μ.map (restrictField (halfBallW x' r')))) ∧
    ∀ (x r : ℝ) (μ : Measure (Fld (halfBallW x r))), DomMixed x r μ → ∀ (z' : ℂ) (r' : ℝ), 0 < r' →
      Metric.closedBall z' r' ⊆ points (halfBallW x r) → DomGFF (ballW z' r') (μ.map (restrictField (ballW z' r'))) := by
  sorry

/-- **3.S2, the free and the lateral fields** belong to the class: the first five clauses of `Anc.anc_3_text_fields`
(05-field 87-148, 169-171 "fixed compact parts of lateral fields can be treated as the corresponding GFF minus its continuous average
function"). Suppliers: 3.F1, 3.F2 (`split_free`), 3.F3 (`radial_half`, `radial_plane`), 3.S2c, 3.S2d (disk = half-plane by a Möbius map). -/
theorem n3_S2b :
    (∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ →
      LocGFF U (gaussField U (S03F1.pinKer K σ))) ∧
    (∀ σ : Measure ℂ, S03F1.IsPin hWin σ → LocGFFEdge hWin univ (gaussField hWin (S03F1.pinKer S03F1.kerH σ))) ∧
    (∀ (ρ : Test dWin) (μ : Measure (Fld dWin)), ∫ z, ρ z = 1 → IsGaussField dWin (S03F1.pinT S03F1.kerD ρ) μ → LocGFF dWin μ) ∧
    (LocGFF hWin (gaussField hWin latH) ∧ LocGFFEdge hWin {0}ᶜ (gaussField hWin latH)) ∧
    MarkedGFF ![0] (gaussField ⊤ latC) := by
  sorry

/-- **3.S2, additions**: the class is stable under random continuous additions with any dependence (first clause of
`Anc.anc_3_text_closed`; 05-field 204-207 "including random additions"). Proof: couple the given field on a cell with the addition by the
conditional law of `u` given `h`; near an edge first pass to half-disks with diameter in `J`. Suppliers: 3.S2a. -/
theorem n3_S2c {U : Window} (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U) (u : Ω → ℂ → ℝ) (_ : SFinite P)
    (hh : AEMeasurable h P) (hu : ∀ z, Measurable fun ω => u ω z) :
    ((∀ ω, ContinuousOn (u ω) (points U)) → LocGFF U (P.map h) → LocGFF U (P.map fun ω => h ω + regular U (u ω))) ∧
    ∀ J : Set ℝ, FlatEdge U J → (∀ ω, ContinuousOn (u ω) (points U ∪ onLine J)) → LocGFFEdge U J (P.map h) →
      LocGFFEdge U J (P.map fun ω => h ω + regular U (u ω)) := by
  sorry

/-- **3.S2, charts in the interior**: second clause of `Anc.anc_3_text_closed`; and the marked fields on the plane are stable under
similarities (05-field 121-125 "conformal pullbacks preserve the Gaussian energy construction"). With `ψ = id` this contains the
restriction to a smaller window. Suppliers: 3.S2a; conformal invariance of the zero boundary field from the library. -/
theorem n3_S2d (γ : ℝ) :
    (∀ (U V : Window) (μ : Measure (Fld U)) (ψ : ℂ → ℂ), Conf ψ V U → LocGFF U μ → LocGFF V (μ.map (chg γ V ψ))) ∧
    ∀ (n : ℕ) (p : Fin n → ℂ) (μ : Measure PlaneField) (a b : ℂ), a ≠ 0 → MarkedGFF p μ →
      MarkedGFF (backMarks a b p) (μ.map (chg γ ⊤ (simil a b))) := by
  sorry

/-- **3.S2, charts at the edge**: third clause of `Anc.anc_3_text_closed` (05-field 207-210 "edges related by analytic boundary
diffeomorphisms"). By reflection `ψ` is analytic across `I`, commutes with conjugation there and carries the zero boundary field of the
double. Suppliers: 3.S2a, 3.S2d. -/
theorem n3_S2e (γ : ℝ) {U V : Window} {μ : Measure (Fld U)} (ψ : ℂ → ℂ) (I J : Set ℝ) (g : ℝ → ℝ) (hJ : FlatEdge U J)
    (hψ : EdgeChart ψ V U I J g) (hμ : LocGFFEdge U J μ) : LocGFFEdge V I (μ.map (chg γ V ψ)) := by
  sorry

/-- **3.S2, wedges, beads, cones, spheres** belong to the class: the last three clauses of `Anc.anc_3_text_fields`
(06-levels 164-169 "there is a distribution in the original plane through the marked point, since the radial addition grows at most
linearly in |x| near -∞"). Suppliers: 3.S2b, 3.S2c, 4.L1 (growth of the radial process), 4.S4 (the field maps are measurable). For the
infinite measures `beadMeasure`, `sphereField` use that they are s-finite. -/
theorem n3_S2f {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ W, γ ^ 2 / 2 ≤ W → LocGFF hWin (thickField γ W) ∧ LocGFFEdge hWin {0}ᶜ (thickField γ W)) ∧
    (∀ c, 0 < c → LocGFF hWin (beadMeasure γ c) ∧ LocGFFEdge hWin {0}ᶜ (beadMeasure γ c)) ∧
    ∀ W, 0 < W → MarkedGFF ![0] (coneField γ W) ∧ MarkedGFF ![0] (sphereField γ W) := by
  sorry

/-! ## 3.A2. The good event and the Weyl rule -/

/-- **3.A2, the choice is Borel** (05-field 207-208 "one Borel choice made from the distribution"). Also the events that the limits
exist are Borel. No probability: the averaged densities are measurable in `(h, z, s)` and locally bounded, countably many tests decide.
Suppliers: none open; `S06P2C.measurable_dens'` (the density is jointly Borel); pattern `QuantumZipper.measurable_bdryApprox`, `QuantumZipper.isVagueLimitOn_unique`. -/
theorem n3_A2m (γ : ℝ) :
    (∀ U : Window, Measurable (qArea γ : Fld U → Measure ℂ) ∧
      MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)}) ∧
    ∀ (U : Window) (J : Set ℝ), FlatEdge U J → Measurable (edgeLen γ J : Fld U → Measure ℝ) ∧
      MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h)} := by
  sorry

/-- **3.A2, the event for the area** (05-field 315-334, 336-350): almost every field of the class is good, and its area is the limit along
dyadic circle averages, DMS (1.1). Cell by cell from the zero boundary field (3.A1b `fields_area`, 3.A3 `uniform_test`), with the rule
3.A2c on the cell, then a countable partition of unity. Suppliers: 3.A1b, 3.A3, 3.A2m, 3.A2c. -/
theorem n3_A2a {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) :
    ∀ᵐ h ∂μ, AreaGood γ h ∧ dyadicVague (points U) (localArea γ h) (qArea γ h) := by
  sorry

/-- **3.A2, the event for the length.** Suppliers: 3.A1b (`fields_edge`), 3.A3 (`uniform_test_cell`), 3.A2m, 3.A2d. -/
theorem n3_A2b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} {μ : Measure (Fld U)} (hJ : FlatEdge U J)
    (hμ : LocGFFEdge U J μ) : ∀ᵐ h ∂μ, EdgeGood γ J h := by
  sorry

/-- **3.A2, the Weyl rule for the area** (05-field 332-334 "these assertions are unchanged by continuous additions"), without probability:
for ONE good field and EVERY continuous `u`. The averages of `u` converge locally uniformly. Suppliers: none open (`S03A2B.Sch.den_add`, `S03A2.Vg.weyl`). -/
theorem n3_A2c {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {h : Fld U} (H : AreaGood γ h) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) :
    AreaGood γ (h + regular U u) ∧
      qArea γ (h + regular U u) = (qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) := by
  sorry

/-- **3.A2, the Weyl rule for the length**, for every `u` which is continuous up to the edge. Suppliers: none open (`S03A2B.Sch.den_add`, `S03A2.Vg.weyl`). -/
theorem n3_A2d {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) :
    EdgeGood γ J (h + regular U u) ∧
      edgeLen γ J (h + regular U u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  sorry

end MoT.Sk03
