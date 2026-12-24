import MoT.Sk25Def

/-!
# Section 25, open pieces 25.Fl3, Fl4, Fl6, Fl7, Fl9, Fl10, Fl11

Text `38-flats.tex`; report docs/reading/sections-25-26.md, part 3. Setting: `2 < k < 4`, the cone with its curve `η` in quantum time (`Coupled`), the future
half at a fixed time `a`, `z = Z(a + ·) - Z(a)`, `F = ancFree z`. "For all beads" is: for all `D p F o e β` with `BeadPath`; the components `V`
are the faces of the inward chord `inChord p`; the filling interval of `V` is `[fillStart β V, fillEnd β V]` in outward time from `a`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk25

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- **25.Fl3** (`38-flats` 88-97; report of Sections 25, 26 Fl3). The chord, with the boundary of its bead, has quantum area zero; the filling interval of a component
lasts the quantum area of the component, which is positive; the occupation of the block is the quantum area on the component.
Suppliers: 25.Fl2, 17.N17.3, 3.A5, `n35_4`. -/
theorem n25_Fl3 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β →
        planeArea γ (h x) (pt ⁻¹' (F '' (inChord p).trace)) = 0 ∧
        ∀ V ∈ (inChord p).faces, fillStart β V < fillEnd β V ∧
          planeArea γ (h x) (pt ⁻¹' (F '' V)) = ENNReal.ofReal (fillEnd β V - fillStart β V) ∧
          (volume.restrict (Icc (fillStart β V) (fillEnd β V))).map (fun u => η.η (a + u)) =
            (planeArea γ (h x)).restrict (pt ⁻¹' (F '' V)) := by
  sorry

/-- **25.Fl4** (`39-transfer` 94-109, `41-unforest` 123-143; report of Sections 25, 26 Fl4, GapC of docs/reading/sections-27-28.md). Who visits a component `V`.
(a) The interior only during its block. (b) The block is onto the closure. (c) Every boundary point has a visit after the block which lies in no
filling interval. (d) In the plane: the bead chart is injective and open on `V`; the plane curve is in the image of `V` at no other time, the past
included; every boundary point of the image is visited at or after the end of the block.
Suppliers: 25.Fl2, 19.N19.1, 19.N19.3. -/
theorem n25_Fl4 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        (∀ u, β u ∈ V → u ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
        β '' Icc (fillStart β V) (fillEnd β V) = closure V ∧
        (∀ y ∈ frontier V, ∃ u ∈ Icc (fillEnd β V) e, β u = y ∧ ∀ W ∈ (inChord p).faces, u ∉ Ioo (fillStart β W) (fillEnd β W)) ∧
        InjOn F V ∧ IsOpen (F '' V) ∧
        (∀ t, pt (η.η t) ∈ F '' V → t - a ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
        ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (η.η (a + u)) = y := by
  sorry

/-- **25.Fl6** (`38-flats` 131-153; report of Sections 25, 26 Fl6), half-plane. A prescribed point is visited once by the paired filling and by the rooted filling; so
is almost every point of a measure fixed before the filling. (Not all points of the open half-plane at once: that is false.)
Suppliers: `n36_2`, `n48_5`, `n49_2`, Tonelli. -/
theorem n25_Fl6 (K : ℝ) (hK : narrow K) :
    (∀ w ∈ H, ∀ᵐ g ∂(criticalPair K).field K, ∃! t, t ∈ (pairedFill K g).times (pt w)) ∧
    (∀ s : Side, ∀ w ∈ H, ∀ᵐ g ∂s.rootLaw K, ∃! t, t ∈ (rootFill K s g).times (pt w)) ∧
    ∀ m : Measure ℂ, IsFiniteMeasure m → m Hᶜ = 0 →
      (∀ᵐ g ∂(criticalPair K).field K, ∀ᵐ w ∂m, ∃! t, t ∈ (pairedFill K g).times (pt w)) ∧
      ∀ s : Side, ∀ᵐ g ∂s.rootLaw K, ∀ᵐ w ∂m, ∃! t, t ∈ (rootFill K s g).times (pt w) := by
  sorry

/-- **25.Fl6** for the quantum area (`38-flats` 145-150): almost every point of a component is visited once by the curve in the closed bead.
Suppliers: 17.N17.1, 17.N17.3, 25.Fl2, 25.Fl4. -/
theorem n25_Fl6_area (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        planeArea γ (h x) {w | pt w ∈ F '' V ∧ ¬∃! u, F (β u) = pt w} = 0 := by
  sorry

/-- **25.J1, flats** (`38-flats` 23-27; `n48_3`, `fillsBefore`). The filling intervals are exactly the interiors of the nondegenerate intervals of
constancy of the domain left over, said in the closed bead (report of Sections 25, 26 G2; not with the plane component `U_t`).
Suppliers: 25.Fl2, `n48_3`. -/
theorem n25_J1 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ u ∈ Ioo (o : ℝ) e,
        (∃ c d, (o : ℝ) ≤ c ∧ c < u ∧ u < d ∧ d ≤ e ∧ leftOver β c = leftOver β d) ↔
          ∃ V ∈ (inChord p).faces, u ∈ Ioo (fillStart β V) (fillEnd β V) := by
  sorry

/-- **25.Fl7** (`38-flats` 163-191; report of Sections 25, 26 Fl7, G7). Every positive time outside `F` lies in a filling interval.
Suppliers: 25.Fl2, 25.J1, 1.A5, 2.C4, 2.C5, 21.H3, 22.C1. -/
theorem n25_Fl7 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ t : ℝ≥0, 0 < t → t ∉ ancFree (incrZ (lengthPair γ (h x) η) a) →
        ∃ D p F o e β, BeadPath γ (h x) η a D p F o e β ∧ ∃ V ∈ (inChord p).faces, (t : ℝ) ∈ Ioo (fillStart β V) (fillEnd β V) := by
  sorry

/-- **25.Fl9** (`38-flats` 213-238; report of Sections 25, 26 Fl9). Filling intervals do not meet `F`.
Suppliers: 25.Fl4, 25.Fl8 (`Sec25Fl8.fl8_a`, `fl8_b`, `fl8_c`), 17.N17.1, 17.N17.7, 19.N19.7, 22.C1 for the past at all rational cuts. -/
theorem n25_Fl9 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        ∀ t ∈ ancFree (incrZ (lengthPair γ (h x) η) a), (t : ℝ) ∉ Ioo (fillStart β V) (fillEnd β V) := by
  sorry

/-- **25.J2, the charts of one bead** (`38-flats` 80-82, "in each normalized chart"). Two charts of the same bead differ by a dilation, which carries
the lifted curve, the chord and its components along. So a component of one chart is a component of every other, with the same filling interval.
Suppliers: `Sfc.isHalf_unique` (its proof), 25.Fl2, uniqueness of the projection (`chordOf`). -/
theorem n25_J2 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β p' F' o' e' β', BeadPath γ (h x) η a D p F o e β → BeadPath γ (h x) η a D p' F' o' e' β' →
        ∃ c : ℝ, 0 < c ∧ (∀ u, β u = dilation c (β' u)) ∧ EqOn F' (F ∘ dilation c) (closure half) ∧
          inChord p = (inChord p').map (dilation c) ∧
          ∀ V, V ∈ (inChord p').faces ↔ dilation c '' V ∈ (inChord p).faces := by
  sorry

/-- **25.Fl10** (`38-flats` 155-162, 236-238; report of Sections 25, 26 Fl10), the chord. The ends of the beads are in `F`; in each bead the chord, read outwards, is the
curve at the times of `F` with the two ends of each gap identified: `θ` is the outward clock of the chord. (That the gaps are the filling intervals
is proved in `Sk25Join`, `gaps_iff`.) Suppliers: 25.Fl2, 25.Fl7, 25.Fl9, 25.J2, 22.C1. -/
theorem n25_Fl10 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let A := ancFree (incrZ (lengthPair γ (h x) η) a)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → o ∈ A ∧ e ∈ A ∧
        ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc o e) ∧ AntitoneOn θ (Icc o e) ∧ θ o = 1 ∧ θ e = 0 ∧
          (∀ u ∈ A, o ≤ u → u ≤ e → β u = (inChord p).run (θ u)) ∧
          ∀ u v : ℝ≥0, o ≤ u → u < v → v ≤ e → (θ u = θ v ↔ ∃ c d, IsGap A c d ∧ c ≤ u ∧ v ≤ d) := by
  sorry

/-- **25.Fl11**, half-plane (`38-flats` 316-345; report of Sections 25, 26 Fl11). Of two boundary points of a component which the chord has visited once at its birth, the
chord visits first the one which comes first counterclockwise from the root if the side is `right`, clockwise if it is `left`. `SeesTwo` is not
claimed: 26.Tr14 has two such points of its own. Suppliers: `n60_4`, `n64_1`. -/
theorem n25_Fl11 (K : ℝ) (hK : narrow K) (u : ℂ) (hu : u ∈ H) :
    ∀ᵐ g ∂(criticalPair K).field K, let d := fusedAt K (criticalPair K) g u
      d.side.select (GoesCw d.past d.chart) (GoesCcw d.past d.chart) := by
  sorry

/-- **25.Fl11** for all components of all beads: the side of the rooted filling is the turning of the chord. (`∃`, not `∀`: outside a null set of
fields `rootFill` is not controlled, so the equation of the block alone does not fix the side.)
Suppliers: `n25_Fl11`, 25.Fl2. -/
theorem n25_Fl11_beads (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        ∃ s φ u, IsSwallowed (bigK γ) (inChord p) (readIn p) V s φ u ∧ GoesAs s (inChord p) V φ := by
  sorry

end MoT.Sk25
