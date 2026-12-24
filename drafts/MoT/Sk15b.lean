import MoT.Sk15Def
import MoT.SrfOpen

/-!
# Section 15, skeleton: the pieces 15.B2 to 15.B5 and 15.O3

15.B1 has no statement here: it is proved in `Sk15Join` from 15.A and the anchors 13.1, 13.3, 13.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

/-- **15.J1 (new): every component is a piece of exactly one side** (`21-thin` 223-246; part of row 13.C, "the ordered components of 12.G").
Supplier: 12.G (proved). Deterministic, one bead.
`Sk13.n13_C1` (2) is the almost sure form for the rays of a fan: prove this one first and use it there. -/
theorem n15_J1 {k : ℝ} {ws : Side → ℝ} {c : Curve} (hc : S12G.ChordGeom k ws c) {U : Region} (hU : IsComp (half \ c.trace) U) :
    ∃! s : Side, ∃ p : Piece, IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) p ∧ p.U = U := by
  sorry

/-- **15.B2: the common length clock of the interface** (`21-thin` 247-285; docs/reading/sections-14-16.md B2). Suppliers: 15.B1, 15.J1, 12.G, 13.T2, 13.V3, 4.C2a, 4.S1.
There is a clock which is a homeomorphism in each bead and reads the length from both sides; the beads have different labels, their length
intervals follow each other in the order of the labels, and are dense in `[0,∞]`. That the sample in this clock is a realization of the
quotient is proved in `Sk15Join`. The topological quotient of the report is not needed: competitors are compared by lengths. -/
theorem n15_B2 {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, S13C0.Labelled r ∧ ∀ d, IsCut γ r d → ∃ ℓ : ℕ → ℝ → ℝ≥0∞, InterfaceClock γ r d ℓ ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i < lab r j → ℓ i 1 ≤ ℓ j 0) ∧
      Dense (⋃ i ∈ {i | (r i).isSome}, Ioo (ℓ i 0) (ℓ i 1)) := by
  sorry

/-- **15.B3: a map which is conformal off the interface is a dilation** (`21-thin` 303-319; docs/reading/sections-14-16.md B3). Suppliers: 12.R3, 12.G (both proved).
One bead. `Φ` is only continuous on the closed half-plane, not a homeomorphism, and is holomorphic and injective off the chord: this is the
form which 15.B5 uses, and it contains the report's. Off the chord `Φ` does not take the value `∞`; on the chord it may, so the removal is
to be done in the disk. -/
theorem n15_B3 {k l r : ℝ} (hk : flowing k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw k l r, ∀ Φ : SphereMap, ContinuousOn Φ (closure half) → MapsTo Φ (closure half) (closure half) →
      MapsTo Φ (frontier half) (frontier half) → MapsTo Φ (half \ c.trace) half → InjOn Φ (half \ c.trace) →
      (∀ z, pt z ∈ half \ c.trace → DifferentiableAt ℂ (localCoord Φ) z) →
      BijOn Φ half half ∧ (Φ (pt 0) = pt 0 → Φ pole = pole → ∃ x : ℝ, 0 < x ∧ EqOn Φ (dilation x) (closure half)) := by
  sorry

/-- **15.B51, each ambient bead goes into one target disk** (`21-thin` 321-345; `reader/ANR-D.md` 3, step 1). Suppliers: 15.B2, 12.G. `(I, a, b, t, p, G)` is
any realization of the length quotient. Only lengths are used: a time in `(0,1)` of the chord is not on both rays, so the open arcs of the inner banks
of the two sides cover the length interval of the bead, and this interval is connected. -/
theorem n15_B51 {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d, IsCut γ r d → ∀ ℓ, InterfaceClock γ r d ℓ →
      ∀ I a b t p G, LenRealization γ (fun s => (d s).out) I a b t p G → ∀ i, (r i).isSome → ∃ n ∈ I,
        Ioo (ℓ i 0) (ℓ i 1) ⊆ Ioo (a n) (b n) ∧ ∀ s m, ((d s).out m).isSome → (d s).idx m = i → t s m = n := by
  sorry

/-- **15.B52, a competitor extends over the interface** (`21-thin` 321-379, `22-zip` 817-861 in the half-plane; row 15.B5). Suppliers: 15.J1, 12.G, 5.M7
(all but 15.J1 proved). Let the ambient bead `i` go into the target disk `n`. The maps `G ∘ F⁻¹` of its components have a common continuous extension
`Φ` to the closed half-plane, which is `p` on the interface, takes the boundary to the boundary, and is holomorphic and injective off the interface.
(Not in the conclusion: that the target holds one ambient bead only. This follows with 15.B3, see `target_inj` in `Sk15JoinC`.) -/
theorem n15_B52 {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d, IsCut γ r d → ∀ ℓ, InterfaceClock γ r d ℓ →
      ∀ I a b t p G, LenRealization γ (fun s => (d s).out) I a b t p G → ∀ i l h c, r i = some (l, h, c) → ∀ n ∈ I,
        Ioo (ℓ i 0) (ℓ i 1) ⊆ Ioo (a n) (b n) → (∀ s m, ((d s).out m).isSome → (d s).idx m = i → t s m = n) →
        ∃ Φ : SphereMap, ContinuousOn Φ (closure half) ∧ MapsTo Φ (closure half) (closure half) ∧
          MapsTo Φ (frontier half) (frontier half) ∧ MapsTo Φ (half \ (c 0).trace) half ∧ InjOn Φ (half \ (c 0).trace) ∧
          (∀ z, pt z ∈ half \ (c 0).trace → DifferentiableAt ℂ (localCoord Φ) z) ∧
          (∀ u ∈ unitInterval, Φ ((c 0).run u) = p n (ℓ i u)) ∧
          ∀ s m, ((d s).out m).isSome → (d s).idx m = i → EqOn (G s m) (Φ ∘ ((d s).piece m).F) half := by
  sorry

/-- **15.B4: finitely many cuts at once** (`21-thin` 237-253, 409-436; docs/reading/sections-14-16.md B4). Suppliers: 15.B1, 13.F, 13.C1, 13.C2, 13.S1, 13.S2, 13.R1, 13.P2, 12.E3. The statement of
`anc_15_text_fan`: laws, matching along each curve, Borel inverse. Induction on the number of curves. -/
theorem n15_B4 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    let P := rawDecorated γ (∑ i, w i) (fanLaw γ w)
    HasLawOn P (fun r i => sector γ i r) (Measure.pi fun i => wedge γ (w i)) ∧
    (∀ᵐ r ∂P, (∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
        ∀ i : Fin n, Matched γ (d i.castSucc) .right (d i.succ) .left) ∧
    Recovers P (fun r i => sector γ i r) (beads γ) := by
  sorry

/-- **15.O3: the sampled fields are in `H^{-1/8}_loc`** (`21-thin` 385-391, `22-zip` 868-873; R12B 2.f). Suppliers: 3.F2, 3.F3 (proved), 4.L4.
1. All beads of a wedge; 2. almost every field of a bead measure (disks); 3. the cone on the whole plane, `0` included;
4., 5. the class is kept by conformal charts and by adding a continuous function (used in 31.B5). -/
theorem n15_O3 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ W, 0 < W → ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = some (l, h) → NegSobolev (1 / 8) h) ∧
    (∀ c, 0 < c → ∀ᵐ h ∂beadMeasure γ c, NegSobolev (1 / 8) h) ∧
    (∀ W, 0 < W → ∀ᵐ h ∂coneField γ W, NegSobolev (1 / 8) h) ∧
    (∀ (U V : Window) (f : ℂ → ℂ) (h : Fld U), Conf f V U → NegSobolev (1 / 8) h → NegSobolev (1 / 8) (chg γ V f h)) ∧
    ∀ (U : Window) (u : ℂ → ℝ) (h : Fld U), ContinuousOn u (points U) → NegSobolev (1 / 8) h → NegSobolev (1 / 8) (h + regular U u) := by
  sorry

end MoT.Sk15
