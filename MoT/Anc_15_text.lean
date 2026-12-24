import MoT.Sk15Join

/-! # Section 15: what later sections take from the proof of Theorem 15.4 (`paper/parts/21-thin.tex`, lines 223 to 330) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **The two sides contain all components.** In each ambient bead every component of the complement of the interface is a piece of exactly one
of the two sides, and is listed once. (That the outer banks have the ambient lengths and that contacts have length zero is `CutMatches` in
`anc_15_4`.) Used in 16.1 and 19.1 ("They are exactly the two bands"). -/
theorem anc_15_text_pieces (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d, IsCut γ r d → ∀ i l h c, r i = some (l, h, c) → ∀ U, IsComp (half \ (c 0).trace) U →
      ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U :=
  MoT.Sk15.join_15_text_pieces γ W₁ W₂ hγ h₁ h₂

/-- **Theorem 15.4 as a kernel on chains** (repair P6). Used in 16.1, 19.1, 28.1, 28.2, where the ambient wedge is itself a
cut surface: its beads come with some labels, order of enumeration and charts, and the curves are independent chords *given these data*.

Let `X` be any random labelled collection of fields whose ordered chain of surfaces has the law of the wedge of weight `W₁ + W₂`, and let
the curves `c` be independent of `X`, independent `SLE_k(W₁-2; W₂-2)`. Then the decorated chain with its two sides has the same joint law
as in Theorem 15.4, the cut matches, and the pieces of the two sides are all the components of the complement of the curve in each bead
(used in 19.1). So 15.4 holds for it. -/
theorem anc_15_text_kernel (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve)
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)))
    (hc : HasLawOn P (fun ω => (X ω, c ω))
      ((P.map X).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))))) :
    let F := fun r : RawChain (Dec hWin 1) => (beads γ r, sector γ 0 r, sector γ 1 r)
    HasLawOn P (fun ω => F (attach (X ω, c ω))) ((cutWedge γ W₁ W₂).map F) ∧
    ∀ᵐ ω ∂P, (∃ d, IsCut γ (attach (X ω, c ω)) d) ∧ ∀ d, IsCut γ (attach (X ω, c ω)) d → Matches γ (attach (X ω, c ω)) d ∧
      ∀ i l h e, attach (X ω, c ω) i = some (l, h, e) → ∀ U, IsComp (half \ (e 0).trace) U →
        ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U :=
  MoT.Sk15.join_15_text_kernel γ W₁ W₂ hγ h₁ h₂ P X c hX hc

/-- **Finitely many cuts** ("Adding any finite number of cuts in the conditional order of (eq:fan) likewise gives independent actual sectors
by induction"; DMS 1.3). Used in 28.1 and 28.2. The `n` curves are the flow lines of one field, independent of the wedge.
1. The `n+1` sectors are independent wedges of the weights `w i`.
2. Neighbouring sectors are matched by length along their common curve.
3. The ordered family of sectors determines the ambient wedge with all curves. -/
theorem anc_15_text_fan (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    let P := rawDecorated γ (∑ i, w i) (fanLaw γ w)
    HasLawOn P (fun r i => sector γ i r) (Measure.pi fun i => wedge γ (w i)) ∧
    (∀ᵐ r ∂P, (∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
        ∀ i : Fin n, Matched γ (d i.castSucc) .right (d i.succ) .left) ∧
    Recovers P (fun r i => sector γ i r) (beads γ) :=
  MoT.Sk15.join_15_text_fan γ hγ n w hw

end MoT.Anc
