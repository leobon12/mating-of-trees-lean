import MoT.Sk25Def

/-!
# 25.Fl2, exact statements. **Row of group A**; written here because everything in Section 25 needs its form

Text `38-flats.tex` 15 to 98, Lemma 25.1 (`l:criticalchord`); report docs/reading/sections-25-26.md, Fl2. The piece is cut: one bead in the half-plane
(`_kernel`, `_chord`), the chain (`_law`, `_chain`), the actual half (`_transfer`, `_beads`, `_read`).

The field of `pairedFill` (`noise γ`) is an auxiliary variable, not the quantum field. "Given the wedge and `Γ`" is a statement about laws: it
is stated for the model `modelLaw`, whose half has the law of the actual half (`n25_Fl2_law`, 19.1). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk25

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp

/-! ## One bead -/

/-- **25.Fl2, one bead** (`38-flats` 28-33; report of Sections 25, 26 Fl2 (iv), G3). Root, side and closed chart of the component of a point are a Borel function of the
chord; given the chord the fields of the different components are independent, each with the law of its side.
Suppliers: 25.Fl1 (`cells_product`, `targetBranch_eq_through`), `n51_1`, `n49_4`. -/
theorem n25_Fl2_kernel (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    let w := criticalPair K
    (∀ q ∈ H, Recovers (w.field K) (graphPath K w) (fun g => (fusedAt K w g q).code)) ∧
    Conditional (w.field K) (graphPath K w) id (fun c L => ∃ s : ℕ → Side,
      (∀ᵐ g ∂L, ∀ i, (fusedAt K w g (z i)).side = s i ∧ (fusedAt K w g (z i)).cell = c.offCell (z i) ∧
        ∃ t, c.born (c.offCell (z i)) t ∧ c.part 0 t = (fusedAt K w g (z i)).past) ∧
      (∀ i, HasLawOn L (fun g => (fusedAt K w g (z i)).unsigned) ((s i).rootLaw K)) ∧
      ∀ (m : ℕ) (l : Fin m → ℕ), Function.Injective (fun j => c.offCell (z (l j))) →
        iIndepFun (fun j g => (fusedAt K w g (z (l j))).unsigned) L) := by
  sorry

/-- **25.Fl2, the chord is the projection** (`38-flats` 6-9). `chordOf` of the paired filling is the critical chord of the same field, in all
charts at once. Suppliers: `n48_3` (`projectsTo`), uniqueness of the projection (deterministic). -/
theorem n25_Fl2_chord (K : ℝ) (hK : narrow K) :
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c) := by
  sorry

/-! ## The chain -/

/-- **25.Fl2, laws** (`38-flats` 16-18, 47-56). The wedge with independent paired fillings, read outwards, is the half of 19.1; with the chords
instead of the fillings it is the wedge with independent `SLE_K(δ_K;δ_K)` from the closing to the opening point of each bead (`critWedge`).
Suppliers: `n48_5`, `n35_3` (law of `graphPath`), the definitions of `halfLaw`, `critWedge`. -/
theorem n25_Fl2_law (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    HasLawOn (modelLaw γ) (fun q => beads γ (modelHalf γ q)) (halfLaw γ) ∧
    HasLawOn (modelLaw γ) (fun q => beads γ (attach (q.1, fun n _ => (modelChords γ q n).map exchange)))
      ((critWedge γ).map (beads γ)) ∧
    ∀ᵐ q ∂modelLaw γ, chorded (modelHalf γ q) = attach (q.1, fun n _ => (modelChords γ q n).map exchange) := by
  sorry

/-- **25.Fl2, the conditional law** (`38-flats` 28-33): given the wedge and all chords the insertions of all beads are independent rooted
fillings whose kernels use only root and side. Suppliers: `n25_Fl2_kernel`, product measures. -/
theorem n25_Fl2_chain (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (z : SeedList) (hz : inHalf z) :
    Conditional (modelLaw γ) (fun q => (q.1, modelChords γ q)) id (fun c L => KernelBySide γ z c.2 L) := by
  sorry

/-! ## The actual half -/

section Actual

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- **25.Fl2, transfer.** What holds for almost every auxiliary field holds in all beads of the actual half at the time `a`, in all charts: the
filling of a bead, read inwards, is up to a dilation the paired filling of a field with this property.
Suppliers: 19.1, `Sfc.isHalf_unique`, `n25_Fl2_law`. -/
theorem n25_Fl2_transfer (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ)
    (Q : HField → Prop) (hQ : ∀ᵐ g ∂noise γ, Q g) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ c : ℝ, 0 < c ∧ ∃ g, Q g ∧ readIn p = (pairedFill (bigK γ) g).map (dilation c) := by
  sorry

/-- **25.Fl2, the beads** (`38-flats` 19-23, 57-80; report of Sections 25, 26 Fl2 (i)-(iii), GapA of docs/reading/sections-27-28.md). Almost surely for every bead of the future half at `a`:
it has a chart; in every chart the curve lifts to the closed bead in quantum time; the chord `Γ` visits the whole boundary, its components are
born at different times; the filling collapses to `Γ` by a clock which stops exactly on the blocks; each component has one filling interval of
positive length with both ends at its root, a closed chart, and the block is a rooted filling in this chart.
Suppliers: `n25_Fl2_transfer`, `n25_Fl2_chord`, 25.Fl1 (`chordInsertions_pairedFill`), `n60_3`, 19.1, 22.C1, 19.N19.3. -/
theorem n25_Fl2_beads (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ D, IsComp (openHalf η a) D → ∃ p, Sfc.IsBlock γ (h x) (outward η a .right) D p) ∧
      (∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ F o e β, BeadPath γ (h x) η a D p F o e β) ∧
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β →
        let A := readIn p
        let Γ := inChord p
        Γ.start = pt 0 ∧ Γ.finish = pole ∧ Γ.singleBirths ∧ frontier half ⊆ Γ.trace ∧ A.projectsTo half pole Γ ∧
        (∃ T, A.collapse half pole Γ T ∧ ∀ V ∈ Γ.faces, ∃ t, Γ.born V t ∧
          ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (A.firstIn V) (A.lastIn V)) ∧
        ∀ V ∈ Γ.faces, Sec25Comp.IsBlock β V ∧
          ∃ s φ u, IsSwallowed (bigK γ) Γ A V s φ u ∧ fillRoot β V = φ pole := by
  sorry

/-- **25.Fl2, the chord is read from the half** (needed for 27.U3, 31.B1): one Borel map of ordered chains puts the critical chords into the half,
in the model and in the actual half at every time. Suppliers: `n25_Fl2_law`, `n25_Fl2_transfer`, `n48_3`. -/
theorem n25_Fl2_read (hγ : γ ∈ Ioo (√2) 2) :
    ∃ C : Chain (DBead γ 1) → Chain (DBead γ 1), Measurable C ∧ (halfLaw γ).map C = (critWedge γ).map (beads γ) ∧
      (∀ᵐ q ∂modelLaw γ, C (beads γ (modelHalf γ q)) = beads γ (chorded (modelHalf γ q))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ → ∀ a : ℝ,
        ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a .right r → C (beads γ r) = beads γ (chorded r) := by
  sorry

end Actual

end MoT.Sk25
