import MoT.S27WF
import MoT.Sk27JoinBase

/-!
# Section 27: Proposition 27.3, Lemma 27.4 and Theorem 27.6 from the pieces

Way: for one sample on a standard Borel space the half is a `HalfCut` (`half_cut`), so it is welded and the pair is unique (`sample_welded`); almost every
collection of the wedge has the chain of a sample (`raw_of_sample`), and the welding does not see the presentation (`S16RB.weld_presentation`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk27

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk28

variable {γ : ℝ}

/-! ## The numbered results -/

/-- **Lemma 27.4**, forested line. -/
theorem join27_4 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (s : Side), Recovers (forestLaw γ s) lineSurf id := by
  intro γ hγ s
  obtain ⟨f, hf, h1, h2⟩ := MoT.S27WF.n27_O1b hγ s
  obtain ⟨g, hg, h3⟩ := lift_reading hf h1
  exact ⟨measurable_lineSurf.aemeasurable, g, hg, h2.mono fun F hF => (h3 _).trans hF.2⟩

/-- **Lemma 27.4**, singly forested wedge. -/
theorem join27_4_wedge : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) (s : Side),
    Recovers ((wedge γ W).prod (forestLaw γ s)) forested id := by
  intro γ W hγ hW s
  obtain ⟨f, hf, h1, h2⟩ := (MoT.S27WF.n27_O2b hγ hW).1 s
  obtain ⟨g, hg, h3⟩ := lift_reading hf h1
  exact ⟨measurable_forested.aemeasurable, g, hg, h2.mono fun F hF => (h3 _).trans hF.2⟩

/-- **Lemma 27.4**, doubly forested wedge. -/
theorem join27_4_double : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W),
    Recovers ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) doubly id := by
  intro γ W hγ hW
  obtain ⟨f, hf, h1, h2⟩ := (MoT.S27WF.n27_O2b hγ hW).2
  obtain ⟨g, hg, h3⟩ := lift_reading hf h1
  exact ⟨measurable_doubly.aemeasurable, g, hg, h2.mono fun F hF => (h3 _).trans hF.2⟩

/-- **Theorem 27.6**, on surfaces. -/
theorem join27_6 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    Recovers (critWedge γ)
      (fun r => (lineSurf (forestsOf γ (outwards r) .left), lineSurf (forestsOf γ (outwards r) .right))) (beads γ) := by
  intro γ hγ
  obtain ⟨h1, -⟩ := cutPair_law hγ
  obtain ⟨R, hR, h2⟩ := records27_6 hγ
  choose f hf h3 using fun s => (join27_4 γ hγ s).2
  have hm : AEMeasurable (fun r => (lineSurf (cutPair γ r).1, lineSurf (cutPair γ r).2)) (critWedge γ) :=
    ((measurable_lineSurf.comp measurable_fst).prodMk (measurable_lineSurf.comp measurable_snd)).comp_aemeasurable h1.1
  refine ⟨hm, fun q => R (f .left q.1, f .right q.2), hR.comp (((hf .left).comp measurable_fst).prodMk ((hf .right).comp measurable_snd)), ?_⟩
  filter_upwards [h2, Zip.HasLawOn.ae h1 (ae_both h3)] with r h4 h5
  show R (f .left (lineSurf (cutPair γ r).1), f .right (lineSurf (cutPair γ r).2)) = _
  rw [h5.1, h5.2]
  exact h4

end MoT.Sk27
