import MoT.Sk13Def
import MoT.S12GDef
import MoT.S12E1
import MoT.Anc3Def
import MoT.Anc_12_2

/-!
# Skeleton of Section 12 (12.N, 12.E2, 12.E3), and of the general part of Section 13 (13.C, 13.R, 13.W)

12.E1 (`S12E1.arcs_match`), 12.G, 12.R1 to 12.R4, 13.C0, 13.F are proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk13

open MoT.Anc

/-! ## Section 12 -/

/-- **12.N, null sets** (`16-inverse.tex` 135 to 146; docs/reading/sections-11-13.md 12-N). Suppliers: 3.A5 (only the last two clauses), 12.G.
1. A given interior point, and a given real point other than `0`, is almost surely not on the chord.
2. Hence, by Fubini, for EVERY law `ρ` of a labelled chain of fields with independent chords in the beads: the chord has no area and its
   contacts have no length. Nothing is asked of the fields: `qArea` and `qLen` are σ-finite for every field. (Shorter than the text, which
   uses that the mean of the area is absolutely continuous.) The law `ρ` and the charts are arbitrary, so "the independence is kept after a
   normalizing dilation read from the field" is contained in it, with `n13_R`.
3. For a fixed null set `N`, hence by Fubini for any independent random null set: if the field is locally a GFF plus a continuous function,
   `N` has no area, and no length on a free edge. -/
theorem n12_N {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ l r : ℝ, -2 < l → -2 < r →
      (∀ z ∈ H, ∀ᵐ c ∂adjLaw (γ ^ 2) l r, z ∉ c.finiteTrace) ∧ ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂adjLaw (γ ^ 2) l r, x ∉ c.realTrace) ∧
    (∀ l r : ℝ, -2 < l → -2 < r → ∀ (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ],
      ∀ᵐ q ∂decorate ρ (oneCurve (adjLaw (γ ^ 2) l r)), ∀ i l' h c, q i = some (l', h, c) →
        qArea γ h (c 0).finiteTrace = 0 ∧ qLen γ h (c 0).realTrace = 0) ∧
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ N : Set ℂ, volume N = 0 → ∀ᵐ h ∂μ, qArea γ h N = 0) ∧
    ∀ (J : Set ℝ) (μ : Measure HField), FlatEdge hWin J → LocGFFEdge hWin J μ → ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ h ∂μ, qLenOn γ J h N = 0 := by
  sorry

/-- **12.E2, rigidity** (`16-inverse.tex` 175 to 240; docs/reading/sections-11-13.md 12-E2). This is clause 2 of `anc_12_2`. Suppliers: `S12E1.arcs_match` (12.E1), D12.L.
Two configurations with the same two ordered chains are the same up to one positive dilation, if the *first* chord is locally removable. -/
theorem n12_E2 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (R : Measure ℂ → HField) (x y : Weld) (hx : Weldable γ R x) (hy : Weldable γ R y)
    (hr : LocRemHomeo H x.c.finiteTrace) (h : x.sides γ = y.sides γ) : ∃! a : ℝ, 0 < a ∧ y = x.dilate γ a := by
  sorry

/-- **12.E3, the measurable inverse** (`16-inverse.tex` 175 to 182, 227 to 240; docs/reading/sections-11-13.md 12-E3). This is clause 3 of `anc_12_2`. Suppliers: 12.E2, 5.M1,
`n13_V1` or 5.M5 (Borel labels for the two chains). The second configuration `Y` need not be removable. -/
theorem n12_E3 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (R : Measure ℂ → HField) (hR : Measurable R) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Weld) (h1 : AEMeasurable (fun ω => (X ω).data) P) (h2 : AEMeasurable (fun ω => (X ω).sides γ) P)
    (h3 : ∀ᵐ ω ∂P, Weldable γ R (X ω) ∧ (X ω).normalized ∧ LocRemHomeo H (X ω).c.finiteTrace) :
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → (HField × Curve) × Measure ℝ × Measure ℂ,
      Measurable f ∧ (∀ᵐ ω ∂P, f ((X ω).sides γ) = (X ω).data) ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → Weld),
        AEMeasurable (fun ω => (Y ω).data) P' →
        HasLawOn P' (fun ω => (Y ω).sides γ) (P.map fun ω => (X ω).sides γ) →
        (∀ᵐ ω ∂P', Weldable γ R (Y ω) ∧ (Y ω).normalized) →
        ∀ᵐ ω ∂P', f ((Y ω).sides γ) = (Y ω).data := by
  sorry

/-! ## 13.C: the pieces of a fan -/

/-- **13.C, first half: geometry of the walls** (`17-splits.tex` 4 to 15, 17 to 65; `16-inverse.tex` 148 to 173). Suppliers: 12.G, 13.F, 13.C0.
For almost every fan with positive weights: (1) the two walls of each sector are good, so 13.C0 applies (the list of the pieces exists and `sector` does
not depend on it: `cut_eq` in `Sk13JoinA`); (2) for each single ray, every component of its complement is a piece of exactly one of the two sides;
(3) these pieces are the components (`Pocket`) of 12.G, with the same side and the same two times. -/
theorem n13_C1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) :
    ∀ᵐ c ∂fanLaw γ v, (∀ i, S13C0.GoodWalls (walls i c)) ∧
      ∀ j, (∀ U, IsComp (half \ (c j).trace) U → ∃! s : Side, ∃ p, IsPiece half (walls (sideOf s) fun _ : Fin 1 => c j) p ∧ p.U = U) ∧
        (∀ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ : Fin 1 => c j) p →
          ∃ q : Pocket, q.ofChord (c j) ∧ q.side = s ∧ onSphere q.dom = p.U ∧ q.first = p.a s.opp ∧ q.last = p.b s.opp) ∧
        ∀ q : Pocket, q.ofChord (c j) → ∃ p : Piece, IsPiece half (walls (sideOf q.side) fun _ : Fin 1 => c j) p ∧ p.U = onSphere q.dom ∧
          p.a q.side.opp = q.first ∧ p.b q.side.opp = q.last := by
  sorry

/-- **13.C, second half: the sectors are measurable** (`17-splits.tex` 4 to 15). Suppliers: `n13_C1`, 13.C0, 5.M2, 5.M6. There is a Borel set `G` of fans of full measure
such that on the chains with different labels and with fans in `G` every sector is a Borel function. Hence `sector` is almost everywhere measurable for
every law of the labelled chain (`aemeasurable_sector` in `Sk13JoinA`). -/
theorem n13_C2 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ G : Set (Fin n → Curve), MeasurableSet G ∧ (∀ᵐ c ∂fanLaw γ v, c ∈ G) ∧ (∀ c ∈ G, ∀ i, S13C0.GoodWalls (walls i c)) ∧
      ∀ i, Measurable fun r : {r : RawChain (Dec hWin n) // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G} =>
        sector γ i r.1 := by
  sorry

/-! ## 13.R: labels and charts do not matter -/

/-- **13.R, the law** (`17-splits.tex` 51 to 65; `21-thin.tex` 232). Suppliers: `n13_C2`, 5.M1, 5.M4, 3.A11. `ρ`, `ρ'` are laws of labelled fields with the
same law of the ordered chain of surfaces, and `ρ'` lives on regular chains. Then
1. `ρ` lives on regular chains, and whatever holds almost surely for `ρ'` holds almost surely for *some* labelled version of a chain with law `ρ`;
2. with an independent fan of positive weights in each bead, the joint law of the ambient chain with its curves and of all sectors is the same for both;
3. whatever holds almost surely for `ρ'` with its fans holds for some version of almost every chain of law `ρ` with its fans.
The laws of the fan are invariant under dilations, which is why the charts do not matter. `Q` need not be measurable. -/
theorem n13_R1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {ρ ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (h : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ)) (hreg : ∀ᵐ r ∂ρ', RegChain γ r) :
    ((∀ᵐ r ∂ρ, RegChain γ r) ∧
      ∀ Q : RawChain HField → Prop, (∀ᵐ r ∂ρ', Q r) → ∀ᵐ r ∂ρ, ∃ r', Q r' ∧ plainBeads γ r' = plainBeads γ r) ∧
    ∀ {n : ℕ} (v : Fin (n + 1) → ℝ), (∀ i, 0 < v i) →
      HasLawOn (decorate ρ (fanLaw γ v)) (fun r => (beads γ r, fun i => sector γ i r))
        ((decorate ρ' (fanLaw γ v)).map fun r => (beads γ r, fun i => sector γ i r)) ∧
      ∀ Q : RawChain (Dec hWin n) → Prop, (∀ᵐ r ∂decorate ρ' (fanLaw γ v), Q r) →
        ∀ᵐ r ∂decorate ρ (fanLaw γ v), ∃ r', Q r' ∧ beads γ r' = beads γ r := by
  sorry

/-- **13.R, matching** (same lines). Suppliers: `n13_R1` (clause 3), 4.S5. If the cut matches for one regular representation, it matches for every one. The deterministic
content: if `beads γ r = beads γ r'` and `r'` is regular, every cut of `r` is a cut of `r'` with the same output fields and times, the charts being
multiplied by the dilations of the beads. -/
theorem n13_R2 {γ x y : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ρ'] (h : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ)) (hreg : ∀ᵐ r ∂ρ', RegChain γ r)
    (hm : CutMatches γ (cutAux γ x y ρ')) : CutMatches γ (cutAux γ x y ρ) := by
  sorry

/-- **13.R, properties of the beads**: `ThinChain`, infinite banks. Deterministic. Supplier: `chg_comp`. -/
theorem n13_R3 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {r r' : RawChain HField} (h : plainBeads γ r = plainBeads γ r') (hr : RegChain γ r') :
    (ThinChain γ r' → ThinChain γ r) ∧ (InfBanks γ r' → InfBanks γ r) := by
  sorry

/-! ## 13.W: continuity of the wedges at the critical weight -/

/-- **13.W** (`15-critical.tex` 160 to 179; R04B, section 3). Suppliers: 4.L1, 4.L5a, 4.L5, 3.A5, 3.A6 (`anc_4_text_cont`), 5.M4. As `W` decreases to `k/2`, the wedge `W_W` in the chart
in which the left length of `[-1, 0]` is one converges in law, on finitely many test functions, to the critical wedge in the same chart. That the chart is a
random variable is part of the statement (else `unitWedge` would be a point mass). -/
theorem n13_W {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ W, γ ^ 2 / 2 ≤ W → AEMeasurable (unitChart γ (.len .left)) (thickField γ W)) ∧
    ∀ (n : ℕ) (φ : Fin n → HTest) (f : BoundedContinuousFunction (Fin n → ℝ) ℝ),
      Tendsto (fun W => ∫ h, f (fun i => h (φ i)) ∂unitWedge γ W (.len .left)) (𝓝[≥] (γ ^ 2 / 2))
        (𝓝 (∫ h, f (fun i => h (φ i)) ∂unitWedge γ (γ ^ 2 / 2) (.len .left))) := by
  sorry

end MoT.Sk13
