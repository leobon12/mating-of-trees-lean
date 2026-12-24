import MoT.Sk13Def
import MoT.S13ODef
import MoT.Anc3Def

/-!
# Skeleton of Section 13: the pieces from which 13.A, 13.B, 13.I, 13.U, 13.T, 13.V, 13.1 to 13.4 are derived in `Sk13JoinB`, `Sk13Join`

One chain with two rays (`fan3 γ x y z ρ`); `A, B, C` are its sectors `0, 1, 2`, `U` the part left of the second ray, `V` the part right of the first.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk13

open MoT.Anc

/-! ## Cutting one after the other -/

/-- **13.S1, sectors of a sector** (`17-splits.tex` 84 to 96, 178 to 186; `18-cyclic.tex` 172 to 184). Suppliers: 12.G, 13.F(a), `n13_C1`, 13.C0. For almost every chain with two rays:
let `e` list the pieces of `V` (of `U`), and `d` those of `B, C` (of `A, B`). Cut each piece of `e` by the part of the other ray in it: this gives the lists `d`,
with the same fields in the same order, and the charts are composed. (Between two contacts of the rays the pieces of `B` are one and the same Jordan domain
seen from `U` and from `V`.) -/
theorem n13_S1 {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, S13C0.Labelled r) :
    ∀ᵐ r ∂fan3 γ x y z ρ, ∀ d : Fin 3 → CutData, (∀ i, (d i).Of γ half (walls i) r) →
      (∀ e : CutData, e.Of γ half (walls 1) (keep 0 r) →
        ∃ f, NestedCut γ e (inner e r 1) (fun s => s.select (d 1) (d 2)) f) ∧
      ∀ e : CutData, e.Of γ half (walls 0) (keep 1 r) →
        ∃ f, NestedCut γ e (inner e r 0) (fun s => s.select (d 0) (d 1)) f := by
  sorry

/-- **13.S2, the law of the inner cut** (`17-splits.tex` 17 to 65, 84 to 90, 132 to 150). Suppliers: `n13_S1`, 13.F (`fan_chosen`: clauses (b), (c), (d)), 13.C, 13.R. A chain of law `ρ`, any two rays.
1. If `V` has the law of the regular chain `ρV`, then `V` with its cut `(B, C)` has the law of `ρV` cut by an independent chord with the weights `(y-2; z-2)`; if
   moreover `A` is independent of `V`, then `A` is independent of `(V, B, C)`.
2. The mirror statement for `U` and `(A, B)`, with the weights `(x-2; y-2)`. -/
theorem n13_S2 {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r) :
    (∀ (ρV : Measure (RawChain HField)) [IsProbabilityMeasure ρV], (∀ᵐ r ∂ρV, RegChain γ r) →
      (HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ)) →
        HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 1 (keep 0 r), sector γ 1 r, sector γ 2 r)) ((cutAux γ y z ρV).map (withSides γ))) ∧
      ∀ (α : Measure (Chain (Bead γ))) [IsProbabilityMeasure α],
        HasLawOn (cutAux γ x (y + z) ρ) (sides γ) (α.prod (ρV.map (plainBeads γ))) →
        HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 0 r, sector γ 1 (keep 0 r), sector γ 1 r, sector γ 2 r))
          (α.prod ((cutAux γ y z ρV).map (withSides γ)))) ∧
    ∀ (ρU : Measure (RawChain HField)) [IsProbabilityMeasure ρU], (∀ᵐ r ∂ρU, RegChain γ r) →
      (HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ)) →
        HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 0 (keep 1 r), sector γ 0 r, sector γ 1 r)) ((cutAux γ x y ρU).map (withSides γ))) ∧
      ∀ (β : Measure (Chain (Bead γ))) [IsProbabilityMeasure β],
        HasLawOn (cutAux γ (x + y) z ρ) (sides γ) ((ρU.map (plainBeads γ)).prod β) →
        HasLawOn (fan3 γ x y z ρ) (fun r => ((sector γ 0 (keep 1 r), sector γ 0 r, sector γ 1 r), sector γ 2 r))
          (((cutAux γ x y ρU).map (withSides γ)).prod β) := by
  sorry

/-- **13.S2r, the inner cut with its ray** (same lines). It follows from `S13M.inner_law` (`S13MH.lean`, proved). `n13_S2` gives the surfaces `(V, B, C)` only; here the second ray stays in
the pieces of `V` (`inner e r 1`, `e` a list of these pieces). If `V` has the law of the regular chain `ρV`, there is a regular law `ρ'` with the same chain of surfaces, such that the inner
chains are `ρ'` cut by independent chords with the weights `(y-2; z-2)`: what holds almost surely for this cut holds almost surely for `inner e r 1` with some list `e`, and what
holds almost surely for `inner e r 1` with all lists `e` holds almost surely for this cut. `Φ` need not be measurable. From `ρ'` to `ρV`: `n13_R1`, `n13_R2`.
The second half is the mirror statement for `U` with the first ray in it and the weights `(x-2; y-2)`. -/
theorem n13_S2r {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r) :
    (∀ (ρV : Measure (RawChain HField)) [IsProbabilityMeasure ρV], (∀ᵐ r ∂ρV, RegChain γ r) →
      HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ)) →
      ∃ ρ' : Measure (RawChain HField), IsProbabilityMeasure ρ' ∧ (∀ᵐ r ∂ρ', RegChain γ r) ∧ ρ'.map (plainBeads γ) = ρV.map (plainBeads γ) ∧
        (∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ q ∂cutAux γ y z ρ', Φ q) →
          ∀ᵐ r ∂fan3 γ x y z ρ, ∃ e : CutData, e.Of γ half (walls 1) (keep 0 r) ∧ Φ (inner e r 1)) ∧
        ∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ r ∂fan3 γ x y z ρ, ∀ e : CutData, e.Of γ half (walls 1) (keep 0 r) → Φ (inner e r 1)) →
          ∀ᵐ q ∂cutAux γ y z ρ', Φ q) ∧
    ∀ (ρU : Measure (RawChain HField)) [IsProbabilityMeasure ρU], (∀ᵐ r ∂ρU, RegChain γ r) →
      HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ)) →
      ∃ ρ' : Measure (RawChain HField), IsProbabilityMeasure ρ' ∧ (∀ᵐ r ∂ρ', RegChain γ r) ∧ ρ'.map (plainBeads γ) = ρU.map (plainBeads γ) ∧
        (∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ q ∂cutAux γ x y ρ', Φ q) →
          ∀ᵐ r ∂fan3 γ x y z ρ, ∃ e : CutData, e.Of γ half (walls 0) (keep 1 r) ∧ Φ (inner e r 0)) ∧
        ∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ r ∂fan3 γ x y z ρ, ∀ e : CutData, e.Of γ half (walls 0) (keep 1 r) → Φ (inner e r 0)) →
          ∀ᵐ q ∂cutAux γ x y ρ', Φ q := by
  sorry

/-! ## Lengths -/

/-- **13.O, every independent chord** (`17-splits.tex` 100 to 125; `16-inverse.tex` 135 to 146). Proved: `S13O.n13_O` (same type). Suppliers: `n12_N` (clause 2), 13.C0; the rules `AreaReadings.chart`,
`LengthReadings.chart` with the charts of the pieces. In a regular chain cut by independent chords the lists of the pieces exist; the outer lengths, read on the outer ray alone, and the areas are the
ambient ones, contacts have no length, the curve has no area (`S13O.OuterReads`).
Not `OuterMatches`: its `bankLen` of a piece is `0` unless the piece also has a length along the chord, which a regular chain does not give. With `SeamOK` one has `Matches`
(`S13O.OuterReads.matches`), with `S13O.InnerLimits` one has `OuterMatches` (`S13O.OuterReads.outerMatches`). -/
theorem n13_O {γ x y : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r) :
    ∀ᵐ r ∂cutAux γ x y ρ, (∃ d, IsCut γ r d) ∧ ∀ d, IsCut γ r d → S13O.OuterReads γ r d := by
  sorry

/-- **13.M, the length on the first ray does not depend on the cut in which it is read** (`17-splits.tex` 100 to 125, 188 to 204; `18-cyclic.tex` 86 to 108). Suppliers: `n13_O`, `n13_S1`, `n13_S2r`, `n13_R1`, `n13_R2`.
In a regular chain with two rays the lengths of `A` and `B` agree along the first ray exactly if
1. the cut of the ambient chain at this ray matches, provided `V` is a regular chain; for "=>" (from the cut to the seam) also `B` has to have the law of a regular chain `ρB`, because `SeamAt`
   reads `bankLen` of the pieces of `B`, which is `0` unless they have a length on the second ray too;
2. the cut of `U` at this ray matches (provided `U` is a regular chain).
Reason: the left bank of `B` is the left bank of `V` off the contacts with the second ray, which are null by `n13_O` in `V`; the right bank of `A` is the same. -/
theorem n13_M1 {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r) :
    (∀ (ρV : Measure (RawChain HField)) [IsProbabilityMeasure ρV], (∀ᵐ r ∂ρV, RegChain γ r) →
      HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ)) →
      ((∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 0 r) → CutMatches γ (cutAux γ x (y + z) ρ)) ∧
      ∀ (ρB : Measure (RawChain HField)) [IsProbabilityMeasure ρB], (∀ᵐ r ∂ρB, RegChain γ r) →
        HasLawOn (fan3 γ x y z ρ) (sector γ 1) (ρB.map (plainBeads γ)) →
        CutMatches γ (cutAux γ x (y + z) ρ) → ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 0 r) ∧
    ∀ (ρU : Measure (RawChain HField)) [IsProbabilityMeasure ρU], (∀ᵐ r ∂ρU, RegChain γ r) →
      HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ)) →
      (CutMatches γ (cutAux γ x y ρU) ↔ ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 0 r) := by
  sorry

/-- **13.M, the second ray**: the mirror statement of `n13_M1`. Suppliers: those of `n13_M1`; the same proof with the sides exchanged (or `n13_X`). For "=>" in clause 1 the sector `B` has the law of a
regular chain. -/
theorem n13_M2 {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r) :
    (∀ (ρU : Measure (RawChain HField)) [IsProbabilityMeasure ρU], (∀ᵐ r ∂ρU, RegChain γ r) →
      HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ)) →
      ((∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 1 r) → CutMatches γ (cutAux γ (x + y) z ρ)) ∧
      ∀ (ρB : Measure (RawChain HField)) [IsProbabilityMeasure ρB], (∀ᵐ r ∂ρB, RegChain γ r) →
        HasLawOn (fan3 γ x y z ρ) (sector γ 1) (ρB.map (plainBeads γ)) →
        CutMatches γ (cutAux γ (x + y) z ρ) → ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 1 r) ∧
    ∀ (ρV : Measure (RawChain HField)) [IsProbabilityMeasure ρV], (∀ᵐ r ∂ρV, RegChain γ r) →
      HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ)) →
      (CutMatches γ (cutAux γ y z ρV) ↔ ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 1 r) := by
  sorry

/-! ## The laws `P_w` -/

/-- **13.P1, the middle sector is a regular chain** (`17-splits.tex` 90 to 131). Suppliers: 11.C (`anc_11_6`), 12.G, `n13_S1`, `n13_O`, 13.C, 4.S1 (`ae_wedge_area_length`, `ae_thick_bank`), 3.A4, 5.M3. For `0 < w ≤ k/2` take the fan with the widths
`2, w, 2` in the wedge of weight `4 + w`. The middle sector is the right part of the cut `(2, w)` of `U ~ W_{2+w}`, so it has the law `P_w`; its right bank is read in `U`, its left bank in `V`,
both wedges. So `P_w` is represented by a regular chain with infinite banks; for `w < k/2` it is a chain of finite disks (`ThinChain`), for `w = k/2` one bead. -/
theorem n13_P1 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w ≤ γ ^ 2 / 2) :
    ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ Represents γ w ρ ∧ (∀ᵐ r ∂ρ, RegChain γ r ∧ InfBanks γ r) ∧
      (w < γ ^ 2 / 2 → ∀ᵐ r ∂ρ, ThinChain γ r) := by
  sorry

/-- **13.P2, the area determines the field, also for the beads of `P_w`** (`18-cyclic.tex` 110 to 118, 236 to 240; `17-splits.tex` 215 to 221). Suppliers: 3.A10, 3.A11 (`anc_3_3`), 13.F (given the rays the ambient field is independent), `n13_P1`, `n13_R1`,
`anc_3_text_closed`. One Borel rule `R` which gives back every field that is locally a GFF plus a continuous function, and almost surely every bead of every `P_w`, in all dilated charts. -/
theorem n13_P2 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ R : Measure ℂ → HField, Measurable R ∧
      (∀ μ : Measure HField, LocGFF hWin μ → ∀ᵐ h ∂μ, ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h) ∧
      ∀ w > 0, ∀ ρ, Represents γ w ρ → ∀ᵐ r ∂ρ, ∀ i l h, r i = some (l, h) → ∀ a : ℝ, 0 < a →
        R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h := by
  sorry

/-- **13.X, reflection** (`17-splits.tex` 126 to 131). Suppliers: 13.C, 4.C1 and 3.F3 (`anc_3_text_symm`, `anc_4_text_beadSymm`), mirror image of `adjLaw`. The reflection `z ↦ -z̄` of all beads exchanges the two sides of a cut and the two weights, keeps matching, and
keeps the laws of the wedges. -/
theorem n13_X {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    Measurable flip ∧
    (∀ W > 0, HasLawOn (rawWedge γ W) (fun r => plainBeads γ (r.map flip)) (wedge γ W)) ∧
    ∀ (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ], (∀ᵐ r ∂ρ, RegChain γ r) →
      (∀ᵐ r ∂ρ.map (RawChain.map flip), RegChain γ r) ∧
      ∀ x > 0, ∀ y > 0,
        (∀ (ρA ρB : Measure (RawChain HField)) [IsProbabilityMeasure ρA] [IsProbabilityMeasure ρB],
          HasLawOn (cutAux γ x y ρ) (sides γ) ((ρA.map (plainBeads γ)).prod (ρB.map (plainBeads γ))) →
          HasLawOn (cutAux γ y x (ρ.map (RawChain.map flip))) (sides γ)
            (((ρB.map (RawChain.map flip)).map (plainBeads γ)).prod ((ρA.map (RawChain.map flip)).map (plainBeads γ)))) ∧
        (CutMatches γ (cutAux γ x y ρ) → CutMatches γ (cutAux γ y x (ρ.map (RawChain.map flip)))) := by
  sorry

/-! ## Gluing -/

/-- **13.G, gluing by rigidity, left form** (`18-cyclic.tex` 137 to 154). Suppliers: 12.E3, 12.R3, 12.G, 12.N, `n13_S1`, `n13_O`, `n13_C2`, 3.A10 (`anc_3_3`), `n13_P1`. In a wedge of weight `x + y + z` with rays at `x`, `x + y`, let `A, B` be independent with the laws
`P_x`, `P_y` and let their lengths agree along the first ray. Suppose that the cut `(x, y)` of the wedge `W_{x+y}` is known (law and matching), `x + y > k/2`. Then `U`, a single
Jordan domain, is a function of `(A, B)`, the same as in the known cut, and has the law of `W_{x+y}`.
In the comparison 12.2 the known cut is the first configuration (removable chord); `U` with the first ray is only "weldable": its field is read from its area because the ambient field is
locally a GFF given the rays, and its right bank measure is *defined* by the pieces of `B`. No law and no regularity of `U` or `C` is assumed. -/
theorem n13_G {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk : γ ^ 2 / 2 < x + y)
    (hl : HasLawOn (cutWedge γ x y) (sides γ) ((auxLaw γ x).prod (auxLaw γ y))) (hm : CutMatches γ (cutWedge γ x y))
    (hAB : HasLawOn (fan3 γ x y z (rawWedge γ (x + y + z))) (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ x).prod (auxLaw γ y)))
    (hs : ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), SeamAt γ 0 r) :
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → Chain (Bead γ), Measurable f ∧
      ((auxLaw γ x).prod (auxLaw γ y)).map f = wedge γ (x + y) ∧
      ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), sector γ 0 (keep 1 r) = f (sector γ 0 r, sector γ 1 r) := by
  sorry

/-- **13.G, right form**: the mirror statement, for `V` and `(B, C)`. Suppliers: those of `n13_G`; the same proof with the sides exchanged. -/
theorem n13_G' {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk : γ ^ 2 / 2 < y + z)
    (hl : HasLawOn (cutWedge γ y z) (sides γ) ((auxLaw γ y).prod (auxLaw γ z))) (hm : CutMatches γ (cutWedge γ y z))
    (hBC : HasLawOn (fan3 γ x y z (rawWedge γ (x + y + z))) (fun r => (sector γ 1 r, sector γ 2 r)) ((auxLaw γ y).prod (auxLaw γ z)))
    (hs : ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), SeamAt γ 1 r) :
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → Chain (Bead γ), Measurable f ∧
      ((auxLaw γ y).prod (auxLaw γ z)).map f = wedge γ (y + z) ∧
      ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), sector γ 1 (keep 0 r) = f (sector γ 1 r, sector γ 2 r) := by
  sorry

/-! ## The remaining clauses of 13.1, 13.3, 13.4 -/

/-- **13.K, the critical weight** (`15-critical.tex`; docs/reading/sections-11-13.md 13-K with R04B, section 3). Suppliers: 13.T (`n13_T` in `Sk13JoinB`), 13.W, 13.F(a) (countably many rays), 5.M2, `n13_P1`, 4.S1. `P_{k/2} = W_{k/2}`: in one wedge `W_T` the sectors `[y, y+x_n]`, `x_n ↓ k/2`, have the laws
`W_{x_n}` and decrease to `[y, y+k/2]` for almost every `y`; their unit left charts converge. (The hypothesis `hT` is 13.3 for all weights, proved in the join without 13.K.) -/
theorem n13_K {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hT : ∀ x > 0, ∀ y > 0, Cut γ x y) : auxLaw γ (γ ^ 2 / 2) = wedge γ (γ ^ 2 / 2) := by
  sorry

/-- **13.T2, the lengths of the beads on the concatenated chord** (`18-cyclic.tex` 186 to 202). Suppliers: `n13_P1`, `n13_R3`, 12.G, 13.C. Clause 2 of 13.3 from its clause 1: the pieces of `A` in one bead have a positive total
length, their sums are the prefixes of the thin chain `A`, whose total is infinite; intervals of a pure jump process leave a null set. -/
theorem n13_T2 {γ a b : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hab : a + b < γ ^ 2 / 2) (hT : Cut γ a b)
    {ρ : Measure (RawChain HField)} (hρ : Represents γ (a + b) ρ) : ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d → ThinSeam γ r d := by
  sorry

/-- **13.V1, observation for chains** (`07-charts.tex` 69 to 83, 138 to 163; `18-cyclic.tex` 240 to 252). Suppliers: 5.M1 (`S03A11.determination`), 5.M4, 5.M5 (Borel labels), 3.A11. If on a set of full measure the two sides determine the decorated ambient chain, there is a
Borel map which does it. The three chains have regular representations, so they can be labelled by Borel functions. -/
theorem n13_V1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure (RawChain (Dec hWin 1))} [IsProbabilityMeasure P] {ρA ρB : Measure (RawChain HField)}
    [IsProbabilityMeasure ρA] [IsProbabilityMeasure ρB] (hA : ∀ᵐ r ∂ρA, RegChain γ r) (hB : ∀ᵐ r ∂ρB, RegChain γ r)
    (hP : ∀ᵐ r ∂P, RegChain γ (forget r)) (hS : HasLawOn P (sides γ) ((ρA.map (plainBeads γ)).prod (ρB.map (plainBeads γ))))
    {G : Set (RawChain (Dec hWin 1))} (hG : ∀ᵐ r ∂P, r ∈ G) (hdet : ∀ r ∈ G, ∀ r' ∈ G, sides γ r = sides γ r' → beads γ r = beads γ r') :
    Recovers P (sides γ) (beads γ) := by
  sorry

/-- **13.V2, the two sides determine the chain** (`18-cyclic.tex` 212 to 240). Suppliers: 12.E2, 12.R3, 12.G, 12.N, `n13_P2`, `n13_V3`, `n13_C1`. On a set of full measure two chains with the same sides are the same: the ambient beads are the components of
`O_L ∪ O_R` (`n13_V3`), and in each bead 12.E2 applies, with finite total lengths if there are several beads. -/
theorem n13_V2 {γ a b : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hT : Cut γ a b) {ρ : Measure (RawChain HField)}
    (hρ : Represents γ (a + b) ρ) :
    ∃ G : Set (RawChain (Dec hWin 1)), (∀ᵐ r ∂cutAux γ a b ρ, r ∈ G) ∧
      ∀ r ∈ G, ∀ r' ∈ G, sides γ r = sides γ r' → beads γ r = beads γ r' := by
  sorry

/-- **13.V3, the beads are the components of `O_L ∪ O_R`** (`18-cyclic.tex` 222 to 234). Suppliers: `n13_T2`, 12.G, 13.C. Clause 2 of 13.4. An output interval lies in one ambient interval; inside a bead a point of the chord is not on both
real rays, so it is in `O_L` or in `O_R`; the pinches are in neither. -/
theorem n13_V3 {γ a b : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hT : Cut γ a b) {ρ : Measure (RawChain HField)}
    (hρ : Represents γ (a + b) ρ) : ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d → BeadsAreComps γ r d := by
  sorry

end MoT.Sk13
