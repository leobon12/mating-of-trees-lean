import MoT.SkBDef

/-!
# Border pieces of Section 23: topology of the intervals, the record from the increments

Records: `Sec23.intervalRec`, `Sec23.xRec`; relative labels: `SkB.recAt`, `SkB.incAt`. 23.T3 to T7 are proved in `Pf`; 23.T10 is
`Sfc.T10_half_decoder`. The bodies are open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Sec23

namespace MoT.SkB

variable {Ω : Type} [MeasurableSpace Ω]

/-- **23.T2, for all intervals at once.** Almost surely, for all `a < b`: the images of `[a, b]`, of the past of `a` and of the future of `b` are the
closures of their interiors; these interiors are disjoint; the interior of `η[a, b]` is what past and future leave; its components are
simply connected and not the plane; the interior of a half is the increasing union of the interiors of its intervals of length `n + 1`. Text:
33-inverse 38–52, 104–108. Report of Section 23 T2. Suppliers: 17.N17.1, 17.N17.3, 17.N17.7; `Sec23.interior_eq_compl`, `Sec23.exists_chart` are models in area
time. -/
theorem n23_T2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ a b, a < b →
        closure (interior (η.interval a b)) = η.interval a b ∧
        Disjoint (interior (past η a)) (interior (η.interval a b)) ∧ Disjoint (interior (η.interval a b)) (interior (future η b)) ∧
        Disjoint (interior (past η a)) (interior (future η b)) ∧
        interior (η.interval a b) = (past η a ∪ future η b)ᶜ ∧
        ∀ w ∈ interior (η.interval a b), IsSimplyConnected (connectedComponentIn (interior (η.interval a b)) w) ∧
          connectedComponentIn (interior (η.interval a b)) w ≠ univ) ∧
      ∀ a, closure (interior (past η a)) = past η a ∧ closure (interior (future η a)) = future η a ∧
        interior (past η a) = (future η a)ᶜ ∧ interior (future η a) = (past η a)ᶜ ∧
        interior (past η a) = ⋃ n : ℕ, interior (η.interval (a - (n + 1)) a) ∧
        interior (future η a) = ⋃ n : ℕ, interior (η.interval a (a + (n + 1))) := by
  sorry

/-- **23.T2, the labels.** For a prescribed countable family `q` of times, dense in the line, almost surely: each `η (q i)` is visited once; it is in the
interior of `η[a, b]` when `a < q i < b`; and these points are dense in that interior. Sources and suppliers as `n23_T2`. -/
theorem n23_T2_labels (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    {ι : Type} [Countable ι] (q : ι → ℝ) (hq : DenseRange q) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ i, η.η ⁻¹' {η.η (q i)} = {q i}) ∧
        ∀ a b, a < b → (∀ i, q i ∈ Ioo a b → η.η (q i) ∈ interior (η.interval a b)) ∧
          interior (η.interval a b) ⊆ closure ((fun i => η.η (q i)) '' {i | q i ∈ Ioo a b}) := by
  sorry

/-- **23.T8.** For fixed `a < b` and a prescribed countable dense family `q` of labels, one Borel function `Φ` gives, for every coupling, the record of the
curve on `[a, b]` from the increments of the pair on `[a, b]`. The labels are arbitrary (GAP of the map: with the absolute rational labels
the reduction to `[-T, T]` by 17.1 fails). Text: 33-inverse 150–160, 189–236. Report of Section 23 T8. Suppliers: 23.T1, 23.T2, 23.T3, 23.T5a, 23.T5b, 23.T6,
23.T7, 23.C4, 17.N17.1, 17.N17.6, 5.M1. -/
theorem n23_T8 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {ι : Type} [Countable ι] (q : ι → ℝ) (hq : DenseRange q) (a b : ℝ) (hab : a < b) :
    ∃ Φ : C(ℝ, ℝ × ℝ) → (ι × ι × ι → OnePoint ℂ), Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → intervalRec q a b η.η = Φ (incr a b z) := by
  sorry

/-- **23.T8 with relative labels and times, for all starts** (the word 23.recAt): one Borel function for each duration `d > 0` serves every start
`τ` independent of field and curve: every fixed start, and on `Ω × ℝ` almost every start (`SkBJoin`, `decoder_ae`). This is the decoder of 26.Tr1. From
`n23_T8` on `[0, d]` with the labels `q : ℚ`, and `n17_6` at `τ`: the record does not see similarities or translations, and the path of the re-rooted
pair is `Z (τ + ·) - Z τ` (`n19_7_reroot`). -/
theorem n23_T8_at (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (d : ℝ) (hd : 0 < d) :
    ∃ Φ : C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ), Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ τ : Ω → ℝ, AEMeasurable τ P → IndepFun τ (fun x => (h x, ξ x)) P → ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → recAt (τ x) d η.η = Φ (incAt (τ x) d z) := by
  sorry

end MoT.SkB
