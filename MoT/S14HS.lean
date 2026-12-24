import MoT.S14HSB
import MoT.S27WFDef
import MoT.ForTest
import MoT.S28C5N
import MoT.S29N1L

/-!
# The glued space is the quotient of the text (text before Definition 1.14, lines 14180 to 14200)

"In Definition 1.14 use an independent copy for each decorated bank, identifying the entire line by its length coordinate with that bank of the wedge.
This includes all residual bank points of a thin wedge … These gluings along proper closed embedded rays have a well-defined topology. For instance the
quotient map from the finite disjoint union is closed with finite fibers … Consequently the quotient is Hausdorff … with the original closed pieces
embedded … With weight zero in later endpoint statements we use an empty open background with a line as both banks, and a singly forested side is just
the forested line."

In `ForSurf` the glued space `glued γ r F` is a set of points of one product space, with the product topology, and no quotient is formed. Here: for every
well-formed record it is the quotient of the text (`GluedIsQuotient`, whose clauses are explained at their places in `S14HSDef`).

* `glued_is_quotient`: a chain of beads with any forests. `singly_quotient`, `doubly_quotient`: the two cases of Definition 1.14.
* `zero_is_quotient`: weight zero, forests on the bare line. `line_quotient`: the forested line.
* `record_is_quotient`: all these cases in one, for well-formed records and every choice of the charts of the beads.
* `ae_forestedWedge`, `ae_doublyForestedWedge`: almost surely, for the wedges of Definition 1.14 of every weight `W ≥ 0`.

**The point at infinity.** We take the reading of the text with "proper closed embedded rays". The end `∞` of the wedge, which is also the end of the lines, is
no point of the glued space, of the quotient, or of any piece. For a thick wedge this is the point `∞` of its only bead. For a thin wedge the closing point
of each bead is a point, since a further bead follows. The root of each disk of a forest is a point, although it sits at `∞` in the chart of the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14HS

open MoT.For MoT.S27F6

variable {γ : ℝ} {s : Side}

theorem regs_of {F : Forests γ} (hF : ∀ s G, F s = some G → Proper G) : S27OC.Regs F := fun s G hG => (S27WF.proper_iff.1 (hF s G hG)).reg

/-- **Forested wedges**, for a fixed proper chain `r` of beads (thick: one bead; thin: infinitely many) and proper forests `F` on none, one or both of its
banks: the glued space is the quotient of the topological sum of the closed background and the closed forests, by the identification of each line with
its bank by quantum length. The quotient is Hausdorff and all closed pieces are embedded in it with closed image. -/
theorem glued_is_quotient {r : RawChain HField} {F : Forests γ} (hr : ProperChain γ r) (hF : ∀ s G, F s = some G → Proper G) : GluedIsQuotient γ r F :=
  quotient_of_base (base_good (S27WF.chain_iff.1 hr)) (regs_of hF) fun _ hi => bead_closed (S27WF.chain_iff.1 hr) hi

/-- **Weight zero**: the background is the bare line, "a line as both banks", and there is at least one forest. With two forests the two lines are
identified with each other by length, through this bare line. -/
theorem zero_is_quotient {F : Forests γ} (hF : ∀ s G, F s = some G → Proper G) (hne : ∃ s G, F s = some G) : GluedIsQuotient γ bare F :=
  quotient_of_base (base_bare (regs_of hF) hne) (regs_of hF) fun i hi => absurd hi (by simp [bare])

theorem only_proper {G : Forest γ s} (hG : Proper G) : ∀ e G', only s G e = some G' → Proper G' := fun e G' h => by
  by_cases he : e = s
  · subst he
    obtain rfl : G = G' := by simpa [only] using h
    exact hG
  · simp [only, noForest, Function.update_of_ne he] at h

theorem both_proper {F : (s : Side) → Forest γ s} (hF : ∀ s, Proper (F s)) : ∀ e G, both F e = some G → Proper G := fun e G h => by
  obtain rfl : F e = G := Option.some.inj h
  exact hF e

/-- **The forested line**: "a singly forested side is just the forested line". -/
theorem line_quotient {G : Forest γ s} (hG : Proper G) : GluedIsQuotient γ bare (only s G) :=
  zero_is_quotient (only_proper hG) ⟨s, G, Function.update_self ..⟩

/-- **The singly forested wedge**: the forest `G` of side `s` on the bank `s.opp` of the wedge. -/
theorem singly_quotient {r : RawChain HField} (hr : ProperChain γ r) {G : Forest γ s} (hG : Proper G) : GluedIsQuotient γ r (only s G) :=
  glued_is_quotient hr (only_proper hG)

/-- **The doubly forested wedge**: a forest on each bank. -/
theorem doubly_quotient {r : RawChain HField} (hr : ProperChain γ r) {F : (s : Side) → Forest γ s} (hF : ∀ s, Proper (F s)) :
    GluedIsQuotient γ r (both F) :=
  glued_is_quotient hr (both_proper hF)

/-- **All cases in one**: a well-formed record with a forest, and any choice `r` of the charts of its beads. -/
theorem record_is_quotient {R : Rec γ} (h : WellFormed R) (hne : ∃ s G, R.2 s = some G) {r : RawChain HField} (hr : plainBeads γ r = R.1) :
    GluedIsQuotient γ r R.2 := by
  rcases h.chain with h0 | ⟨r', h1, h2⟩
  · obtain rfl := S27OA.bare_of (hr.trans h0)
    exact zero_is_quotient h.forest hne
  · exact glued_is_quotient (S27WF.chain_iff.2 ((S27WF.chain_iff.1 h2).same (h1.trans hr.symm))) h.forest

/-! ## Almost surely -/

theorem ae_proper (hγ : γ ∈ Ioo (√2) 2) (s : Side) : ∀ᵐ G ∂forestLaw γ s, Proper G := by
  filter_upwards [ae_reg (s := s) hγ, ae_good (s := s) hγ] with G a b
  exact S27WF.proper_iff.2 ⟨a, fun u w h => S29N1.exists_jump b.2 h⟩

theorem ae_chain (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 ≤ W) : ∀ᵐ c ∂wedge₀ γ W, c = default ∨ ∃ r, plainBeads γ r = c ∧ ProperChain γ r := by
  rcases hW.eq_or_lt with rfl | hW
  · rw [show wedge₀ γ 0 = Measure.dirac default from ite_eq_left rfl]
    exact ((ae_dirac_iff S28C5.measurableSet_empty_chain).2 rfl).mono fun c hc => .inl hc.symm
  · rw [show wedge₀ γ W = wedge γ W from ite_eq_right hW.ne']
    have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
    have h : ∀ᵐ r ∂rawWedge γ W, S27OC.Good γ r := (S27OC.ae_Good hγ' hW).elim (fun h => h.mono fun r h => h.1) fun h => h.mono fun r h => h.1
    filter_upwards [S16C3B.ae_wedge_rep hγ' hW h] with c ⟨r, h1, h2⟩
    exact .inr ⟨r, h2, S27WF.chain_iff.2 h1⟩

theorem exists_charts {R : Rec γ} (h : WellFormed R) : ∃ r, plainBeads γ r = R.1 :=
  h.chain.elim (fun h => ⟨bare, h.symm⟩) fun ⟨r, h, _⟩ => ⟨r, h⟩

/-- **The singly forested wedge of Definition 1.14, almost surely.** Let `q = (c, G)` be an independent pair of a wedge of weight `W ≥ 0` (for `W = 0` the
bare line) and a forested line of side `s`. Its surface has the law `forestedWedge γ W s`, and almost surely the record is well-formed, the beads of `c` have
charts `r`, and for every choice of them the glued space of this surface is the quotient of the text: Hausdorff, with the closed pieces embedded. -/
theorem ae_forestedWedge (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 ≤ W) (s : Side) :
    HasLawOn ((wedge₀ γ W).prod (forestLaw γ s)) forested (forestedWedge γ W s) ∧
      ∀ᵐ q ∂(wedge₀ γ W).prod (forestLaw γ s), WellFormed (q.1, only s q.2) ∧ (∃ r, plainBeads γ r = q.1) ∧
        ∀ r, plainBeads γ r = q.1 → GluedIsQuotient γ r (only s q.2) := by
  refine ⟨⟨measurable_forested.aemeasurable, rfl⟩, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_chain hγ hW), Measure.quasiMeasurePreserving_snd.ae (ae_proper hγ s)] with q a b
  have h : WellFormed (q.1, only s q.2) := ⟨only_proper b, a⟩
  exact ⟨h, exists_charts h, fun r hr => record_is_quotient h ⟨s, q.2, Function.update_self ..⟩ hr⟩

/-- **The doubly forested wedge of Definition 1.14, almost surely.** The same for a wedge of weight `W ≥ 0` and two forested lines, all independent, with law
`doublyForestedWedge γ W`. For `W = 0` these are two forested lines, glued along their lines. -/
theorem ae_doublyForestedWedge (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 ≤ W) :
    HasLawOn ((wedge₀ γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) doubly (doublyForestedWedge γ W) ∧
      ∀ᵐ q ∂(wedge₀ γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right)),
        WellFormed (q.1, both fun | .left => q.2.1 | .right => q.2.2) ∧ (∃ r, plainBeads γ r = q.1) ∧
        ∀ r, plainBeads γ r = q.1 → GluedIsQuotient γ r (both fun | .left => q.2.1 | .right => q.2.2) := by
  refine ⟨⟨measurable_doubly.aemeasurable, rfl⟩, ?_⟩
  have h2 : ∀ᵐ p ∂(forestLaw γ .left).prod (forestLaw γ .right), Proper p.1 ∧ Proper p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_proper hγ .left)).and (Measure.quasiMeasurePreserving_snd.ae (ae_proper hγ .right))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_chain hγ hW), Measure.quasiMeasurePreserving_snd.ae h2] with q a b
  have h : WellFormed (q.1, both fun | .left => q.2.1 | .right => q.2.2) := ⟨both_proper fun e => by
    cases e
    · exact b.1
    · exact b.2, a⟩
  exact ⟨h, exists_charts h, fun r hr => record_is_quotient h ⟨.left, _, rfl⟩ hr⟩

end MoT.S14HS
