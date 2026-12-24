import MoT.S27ISD
import MoT.S27ISF
import MoT.S27ISE

/-!
# Lemmas 27.4 and 27.5 with the line, the roots, the order and times of the disks, and the contour

`For.lemma27_4`, `_wedge`, `_double` say that the surface gives back the record. The theorems here say what the text says besides: where the parts of the
record sit IN the presented space. Words: `S27ISDef.lean` (`Realizes`, `KeepsForest`, `KeepsBackground`, `Typical`, `TypicalRec`, `SameLined`, `lined`).

* `lemma27_4_line`: a forested line. `lemma27_4_presented`: the same in any presentation of the space.
* `lemma27_4_wedges`: a forested wedge, one or both banks forested, positive weight.
* `lemma27_5_line`: the two placements have one law with line and roots. `lemma27_5_every`: line and roots are kept by every realization.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27IS

open MoT.For MoT.Lev

/-- **Lemma 27.4, a forested line** (text lines 14585 to 14592: the marked attachment topology "determines its line with length coordinate, all circle
roots, the order and time labels of the disks, and the full outer contour").

Almost every forested line of side `s` is typical. If two typical forested lines have the same beaded surface, then EVERY pair `Φ, e` which realizes the
equality (`Φ` a homeomorphism of the two spaces which keeps the initial point, conformal on the open disks with the change of fields; `e` the bijection
of the disks) keeps the forest: the records are equal, and `Φ` maps
* the point of the line at length `y` to the point of the line at length `y`;
* the closed disk of time `v` to the closed disk of time `v` (so time labels and order are kept), its root to the root, and the point at boundary length
  `u` from the root to the point at length `u`;
* the point of the outer contour at time `t` to the point of the outer contour at time `t`.

So there is no symmetry: the realization is unique. -/
theorem lemma27_4_line (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (s : Side) :
    (∀ᵐ F ∂forestLaw γ s, Typical F) ∧
    ∀ F F' : Forest γ s, Typical F → Typical F' →
      ∀ (Φ : pts γ bare (only s F) ≃ₜ pts γ bare (only s F')) (e : Name γ bare (only s F) ≃ Name γ bare (only s F')),
        Realizes γ (glued γ bare (only s F)) (glued γ bare (only s F')) Φ e → KeepsForest Φ e F F' :=
  ⟨ae_typical hγ s, fun _ _ T T' _ _ h => line_keeps T T' h⟩

/-- **Lemma 27.4, in any presentation** (text: "Use any compact metric presentation of the marked attachment topology with the open disk charts supplied in
a countable enumeration"). Let `B` be any space with open disks and fields, presented as the surface of a typical forested line in two ways, by `Φ, e` from
`F` and by `Φ', e'` from `F'`. Then `F = F'`; every point `p` of the filled forest (point of the line at length `y`, root of a circle, contour point of
time `t`, point of a disk) has the same place in `B`; and the disk of each time `v` has the same name in `B`. So line with length, roots, times,
order and contour are determined by `B` alone. -/
theorem lemma27_4_presented (γ : ℝ) (s : Side) (B : Beaded) (F F' : Forest γ s) (T : Typical F) (T' : Typical F')
    (Φ : (glued γ bare (only s F)).X ≃ₜ B.X) (e : (glued γ bare (only s F)).ι ≃ B.ι)
    (Φ' : (glued γ bare (only s F')).X ≃ₜ B.X) (e' : (glued γ bare (only s F')).ι ≃ B.ι)
    (h : Realizes γ (glued γ bare (only s F)) B Φ e) (h' : Realizes γ (glued γ bare (only s F')) B Φ' e') :
    F = F' ∧ (∀ p (hp : p ∈ filled F) (hp' : p ∈ filled F'), Φ ⟨p, hp⟩ = Φ' ⟨p, hp'⟩) ∧
      ∀ v ∈ jumps F.path, ∃ k k', e (.inr ⟨(s, v), k⟩) = e' (.inr ⟨(s, v), k'⟩) :=
  one_reading T T' h h'

/-- **Lemma 27.4, forested wedges** of positive weight, one bank or both banks forested (text lines 14592 to 14595: "the background and the attached lines
can also be read separately").

Almost every singly forested wedge and almost every doubly forested wedge is typical. Let `R, R'` be typical records (background chain of beads, and the
forests on its banks), presented by chains of fields `r, r'`, and let `Φ, e` be ANY realization of the equality of the two glued surfaces. Then `R = R'`, and
* `KeepsBackground`: the points of the background go exactly to the points of the background, bead to bead in the same order, by a dilation of the charts,
  and the point at length `y` on each of the two banks to the point at length `y` on the same bank;
* `KeepsForest`, for the forest of each side: line with length, roots, disks with their times, and contour go to the same parts of the forest of the same
  side. -/
theorem lemma27_4_wedges (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) :
    (∀ s, ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), TypicalRec (q.1, only s q.2)) ∧
    (∀ᵐ q ∂(wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right)), TypicalRec (q.1, both fun | .left => q.2.1 | .right => q.2.2)) ∧
    ∀ R R' : Rec γ, TypicalRec R → TypicalRec R' → ∀ r r' : RawChain HField, plainBeads γ r = R.1 → plainBeads γ r' = R'.1 →
      ∀ (Φ : pts γ r R.2 ≃ₜ pts γ r' R'.2) (e : Name γ r R.2 ≃ Name γ r' R'.2), Realizes γ (glued γ r R.2) (glued γ r' R'.2) Φ e →
        R = R' ∧ KeepsBackground Φ e ∧ ∀ s (G G' : Forest γ s), R.2 s = some G → R'.2 s = some G' → KeepsForest Φ e G G' := by
  refine ⟨ae_single hγ hW, ae_double hγ hW, fun R R' T T' r r' hr hr' Φ e h => ?_⟩
  obtain ⟨g, k⟩ := T.good hr
  obtain ⟨g', k'⟩ := T'.good hr'
  obtain ⟨h1, h2, h3, h4⟩ := wedge_keeps g g' k k' T.forest T'.forest h
  exact ⟨Prod.ext (hr.symm.trans (h1.trans hr')) h2, h3, h4⟩

/-- **Lemma 27.5 with line and roots** (text lines 14876 to 14883: "The two placements have the very same law as beaded quantum surfaces, with all
attachments, the oriented length line and the circle roots, forgetting the directed outer contour").

1. The surface with line and roots (`lined`) is measurable on both placements.
2. It has the same law for the placement `L` and for the placement `R`.
3. In a form without quotient spaces: there are forested lines `X` of side `L` and `Y` of side `R` on one probability space which almost surely are the same
   beaded surface by a homeomorphism that maps the point of the line at length `y` to the point at length `y`, for every `y ≥ 0`, and the root of each
   circle to the root of the corresponding circle (`SameLined`). Nothing is said of the contour: it is run in the opposite direction. -/
theorem lemma27_5_line (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    (∀ s, Measurable (lined : Forest γ s → LinedSurf γ)) ∧
    HasLawOn (forestLaw γ .left) lined ((forestLaw γ .right).map lined) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : Ω → Forest γ .left) (Y : Ω → Forest γ .right),
      HasLawOn P X (forestLaw γ .left) ∧ HasLawOn P Y (forestLaw γ .right) ∧ ∀ᵐ ω ∂P, SameLined (X ω) (Y ω) := by
  obtain ⟨Ω, m, P, hP, X, Y, hX, hY, h⟩ := couple hγ
  refine ⟨measurable_lined, ⟨(measurable_lined _).aemeasurable, ?_⟩, Ω, m, P, hP, X, Y, hX, hY, h.mono fun ω h => h.2.2⟩
  have e1 := AEMeasurable.map_map_of_aemeasurable (measurable_lined (γ := γ) .left).aemeasurable hX.1
  have e2 := AEMeasurable.map_map_of_aemeasurable (measurable_lined (γ := γ) .right).aemeasurable hY.1
  rw [hX.2] at e1
  rw [hY.2] at e2
  rw [e1, e2]
  exact Measure.map_congr (h.mono fun ω h => Quot.sound h)

/-- **In Lemma 27.5 line and roots are not a choice.** If a typical forested line `F` and a forested line `F'` of the same or the other placement are the
same surface with line and roots, then every realization `Φ, e` of the equality of the beaded surfaces keeps the length coordinate of the line, and the
roots: there is only one realization. -/
theorem lemma27_5_every {γ : ℝ} {s s' : Side} {F : Forest γ s} {F' : Forest γ s'} (T : Typical F) (h : SameLined F F')
    (Φ : pts γ bare (only s F) ≃ₜ pts γ bare (only s' F')) (e : Name γ bare (only s F) ≃ Name γ bare (only s' F'))
    (hΦ : Realizes γ (glued γ bare (only s F)) (glued γ bare (only s' F')) Φ e) :
    (∀ y : ℝ, 0 ≤ y → Goes Φ (linePos γ bare F y) (linePos γ bare F' y)) ∧
    ∀ v ∈ jumps F.path, ∃ v' ∈ jumps F'.path, (∃ k k', e (.inr ⟨(s, v), k⟩) = .inr ⟨(s', v'), k'⟩) ∧
      Goes Φ (diskPt γ bare F v pole) (diskPt γ bare F' v' pole) := by
  obtain ⟨Φ₀, e₀, h0, h1, h2⟩ := h
  obtain ⟨-, k1, k2⟩ := one_reading T T hΦ h0
  have key : ∀ {p p' : Pos}, Goes Φ₀ p p' → Goes Φ p p' := fun ⟨hp, hq⟩ => ⟨hp, (congrArg Subtype.val (k1 _ hp hp)).trans hq⟩
  refine ⟨fun y hy => key (h1 y hy), fun v hv => ?_⟩
  obtain ⟨v', hv', ⟨a, a', b⟩, c⟩ := h2 v hv
  obtain ⟨j, j', d⟩ := k2 v hv
  exact ⟨v', hv', ⟨j, a', d.trans b⟩, key c⟩

/-- The surface with line and roots determines the beaded surface of `For.lemma27_5`. -/
theorem lineSurf_of_lined {γ : ℝ} : ∃ f : LinedSurf γ → FSurf γ, ∀ s (F : Forest γ s), f (lined F) = lineSurf F := by
  have hW : ∀ (s : Side) (F : Forest γ s), Proper F → WellFormed ((default, only s F) : Rec γ) := fun s F h =>
    ⟨S27OC.of_only (p := fun _ G => Proper G) h, .inl rfl⟩
  exact ⟨Quot.lift (fun F => lineSurf F.2) fun F F' ⟨h, h', Φ, e, hr, _⟩ =>
    Quot.sound ⟨hW _ _ h, hW _ _ h', bare, bare, rfl, rfl, Φ, e, hr.mark, hr.chart⟩, fun _ _ => rfl⟩

end MoT.S27IS
