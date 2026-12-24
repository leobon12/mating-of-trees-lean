import MoT.Sk26Exp

/-!
# Section 26, open pieces 2, on the sample: existence of the timed disks, fibres, Tr1, Tr5, Tr6, Tr7 (task Sk26)

Text `39-transfer.tex` 1-92, 235-304; report `reader/R10.md`, part 3. `γ ∈ (√2, 2)`; `Coupled`: the cone with its curve; `z = futPath`, the pair
of lengths after time zero; the gaps are those of `ancFree z`, the beads those of `simMin z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26

open MoT.Sfc MoT.Lev
open MoT.S02C9 (Mk)

/-- **26.D** (new; `39-transfer` 11-15, 94-109). Almost surely every gap of the ancestor-free set has its timed disk: the component with its field,
its root and its filling. Both ends of the filling are the root, and almost every time is the only visit of its point. The component is the plane image
of a face of the inward chord; it is the interior of `η [a,b]`, because its boundary is visited after `b` too (25.Fl4 (d)).
Suppliers: 25.Fl2, 25.Fl3, 25.Fl4, 25.Fl10, 23.T2, 24.N10 (existence of the centred chart; `S24_N10b` for the area), 17.N17.1. -/
theorem n26_D (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b →
        ∃ q, IsTimedDisk γ (h x) η a b q ∧ q.2 (b - a) = pole ∧ DiskCurve (b - a) 0 (b - a) q.curve := by
  sorry

/-- **26.B** (new; `39-transfer` 107-109). The same for the beads of the future half, that is the gaps of the simultaneous running minima, read in both
orders and at all scales. The root is the first point, the last point is on the boundary.
Suppliers: 19.N19.1, 19.N19.3, 22.C1, 23.T2, 24.N10, 17.N17.1, 3.A4 (scaling of the area). -/
theorem n26_B (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ a b : ℝ≥0, IsGap (simMin (futPath γ (h x) η)) a b → ∀ (e : Side) (c : ℝ), 0 < c →
        ∃ q, IsTimedDisk γ (scaleF γ c (h x)) (turnC e c η) (e.select (-(c ^ 2 * b)) (c ^ 2 * a)) (e.select (-(c ^ 2 * a)) (c ^ 2 * b)) q ∧
          DiskCurve (c ^ 2 * (b - a)) 0 (c ^ 2 * (b - a)) q.curve := by
  sorry

/-- **26.F, fibres of the closed-disk curves** (new; needed for 24.L3 in Tr7 and in 26.TrH, which can take it from here). One number `M` for all gaps
and all beads, the beads in both orders and at all scales: (F) of 24.L3; and in a gap a point of the circle other than the root is visited finitely often, (N) of 24.L3.
Suppliers: 21.O3, 21.F4, 21.H3, 25.Fl4, 2.C5. -/
theorem n26_F (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        let Z := lengthPair γ (h x) η
        (∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b → ∀ q, IsTimedDisk γ (h x) η a b q →
          FibreBound M (fun v => Z (a + v)) 0 (b - a) q.curve ∧
            ∀ y : ℂ, ‖y‖ = 1 → y ≠ 1 → {t ∈ Icc (0 : ℝ) (b - a) | q.curve t = y}.Finite) ∧
        ∀ a b : ℝ≥0, IsGap (simMin (futPath γ (h x) η)) a b → ∀ (e : Side) (c : ℝ), 0 < c →
          ∀ q, IsTimedDisk γ (scaleF γ c (h x)) (turnC e c η) (e.select (-(c ^ 2 * b)) (c ^ 2 * a)) (e.select (-(c ^ 2 * a)) (c ^ 2 * b)) q →
            FibreBound M (fun v => turnZ e c Z (e.select (-(c ^ 2 * b)) (c ^ 2 * a) + v)) 0 (c ^ 2 * (b - a)) q.curve := by
  sorry

/-- **26.Tr1, the decoder** (`39-transfer` 61-92; R10 Tr1). For each rational duration `d` one Borel map gives the record on `[s,s+d]`, labels `s + q`,
from the increments, for almost every pair (sample, start `s`), for all `d` at once. The same maps serve the reversed order with exchanged colours
and all scales. Laws which are absolutely continuous and random starts with an independent uniform offset: `Sk26JoinB.decoder_offset`.
Suppliers: 23.T8 (free label set), 17.N17.2, 17.N17.6, 17.N17.7, 19.N19.7. -/
theorem n26_Tr1 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ Φ : ℚ → C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ), (∀ d, Measurable (Φ d)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (e : Side) (c : ℝ), 0 < c → ∀ᵐ p ∂P.prod volume, let η := quantumCurve γ (h p.1) (ξ p.1)
          ∀ d : ℚ, 0 < d → ∀ Z : C(ℝ, ℝ × ℝ), (∀ t, Z t = turnZ e c (lengthPair γ (h p.1) η) t) →
            SkB.recAt p.2 d (turnC e c η).η = Φ d (SkB.incAt p.2 d Z) := by
  sorry

/-- **26.Tr5, the suffix minimum** (`39-transfer` 235-250; R10 Tr5). Almost surely every gap has a jumping colour `j`; the other coordinate returns;
inside the gap both coordinates are above their values at the opening; and after every interior time the coordinate `j` goes below its value at the
end of the gap. What follows for `r(h)`: `Sk26JoinB.lastAt_spec`.
Suppliers: 2.C0, 2.C4, 2.C5, 2.C7, 26.Tr5a (`S26_Tr5a.depths_miss`). -/
theorem n26_Tr5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ)
    (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ a b, IsGap (ancFree (path Z ω)) a b → ∃ j, IsJumpGap (path Z ω) j a b ∧ coord j.opp (Z b ω) = coord j.opp (Z a ω) ∧
      (∀ i, ∀ s ∈ Ioo a b, coord i (Z a ω) < coord i (Z s ω)) ∧ ∀ s ∈ Ioo a b, ∃ u ∈ Icc s b, coord j (Z u ω) < coord j (Z b ω) := by
  sorry

/-- **26.Tr6, the selected jump** (`39-transfer` 51-59, 255-268; R10 Tr6). For every clock of the ancestor-free set, colour `j`, size `δ > 0` and label
`m > 0`: the weighted sums are measurable, the total weight is positive and finite, the law `ℚ_{m,δ}` exists, and under it the size with the mark of the
selected gap has the limit law of 24.2, which does not depend on `m`. Consequences in `Sk26JoinB`: absolute continuity, all gaps covered.
Suppliers: 2.B1b, 2.B7, 2.C9, 2.C10. -/
theorem n26_Tr6 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ)
    (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hm : ∀ t, AEMeasurable (ℓ t) P)
    (hc : ∀ᵐ ω ∂P, IsClock (ancFree (path Z ω)) (path ℓ ω)) (hg : ∀ᵐ ω ∂P, GapClock (expo ρ / 2) (ancFree (path Z ω)) (path ℓ ω))
    (j : Side) {δ : ℝ} (hδ : 0 < δ) {m : ℝ≥0} (hm0 : 0 < m) :
    (∀ Φ : Ω × ℝ≥0 → ℝ≥0∞, Measurable Φ → AEMeasurable (fun ω => ∑' v : selLabels (path ℓ ω) (path Z ω) j δ m,
      ENNReal.ofReal (jumpSize (path ℓ ω) (path Z ω) j v) * Φ (ω, v)) P) ∧
    0 < selInt P ℓ Z j δ m 1 ∧ selInt P ℓ Z j δ m 1 < ⊤ ∧ (∃ N, IsSelected P ℓ Z j δ m N) ∧
    ∀ N, IsSelected P ℓ Z j δ m N →
      AEMeasurable (fun q : Ω × ℝ≥0 => (jumpSize (path ℓ q.1) (path Z q.1) j q.2, gapMark (path ℓ q.1) (path Z q.1) q.2)) N ∧
      ∀ Φ : ℝ × Mk → ℝ≥0∞, Measurable Φ →
        ∫⁻ q, Φ (jumpSize (path ℓ q.1) (path Z q.1) j q.2, gapMark (path ℓ q.1) (path Z q.1) q.2) ∂N = limInt σ ρ j δ Φ := by
  sorry

/-- **26.Tr7, the rooted disk is a function of the gap** (`39-transfer` 26, 270-304; R10 Tr7). One Borel map `Ψ` gives, almost surely for all gaps of
either colour, the timed disk: field and filling in the centred chart. For the mark with exchanged colours it gives the mirror image.
Suppliers: 26.D, 26.D2, 26.F, 26.Tr1, 26.Tr2, 26.Tr4, 26.Tr5, 26.Tr6, `Sk26Join.same_curve` (24.L3 for a constant sequence, with 26.J1), 24.N11 (field from
area), 5.M1, 5.M2; second clause `Sfc.curveLaw_reflect` (17.N17.2). -/
theorem n26_Tr7 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ Ψ : Mk → TDisk, Measurable Ψ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          let z := futPath γ (h x) η
          ∀ a b : ℝ≥0, IsGap (ancFree z) a b → IsTimedDisk γ (h x) η a b (Ψ (gapExc z a b)) ∧
            Ψ (Sk02x.swapMark (gapExc z a b)) = (Ψ (gapExc z a b)).flip := by
  sorry

end MoT.Sk26
