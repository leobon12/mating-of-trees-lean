import MoT.Pf.S21_F1b
import MoT.Sec18N8
import MoT.Pf.S17_N17_3
import MoT.Pf.S18_N8
import MoT.Pf.S18_main

/-!
# 21.F1: the finite partition of time

Text: paper, proof of the theorem on the time fibres, "Incidence for a finite partition"; `docs/reading/sections-21-22.md`,
node F1. A reduction: it rests on the anchor `MoT.Sfc.lemma18_1` (the walks at typical times) and on `MoT.Sfc.n18_8`
(the walks are locally injective), both open. The quantum clock and the facts on cells of the contour are taken from
section 17, which in turn rests on the open inputs from the literature that the tree already has.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S21_F1

/-- **21.F1.** Almost surely, for every finite set of typical times. -/
theorem n21_F1 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
      (∀ j, t j ∈ markTimes (η x) z ∪ range T ∪ range s) → CellFacts (γ ^ 2) (η x) t := by
  intro η
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC,
    (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC z T n).1, MoT.Pf.S18_N8.n18_8 γ hγ P h ξ hC z T n] with x hq ha hg hl
  filter_upwards [hg, hl] with s hgs hls
  intro m t ht hmem
  have H : PartA (η x) t := partA hq.2.1 hq.2.2.1 ha.2.1 ht
  refine ⟨H.closed, H.regular, H.cover, H.disjoint, H.off, H.on, fun p hp W hW => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp.on_cut
  obtain ⟨⟨n₁, hn₁, h₁⟩, n₂, hn₂, h₂⟩ := H.on i p hi
  obtain ⟨w, hwc, hwi, hpw, O, hO, harc⟩ := arc_of_walks ht hp (fun j => hgs.frontier _ (hmem j))
    (fun j i => ⟨(hgs.ends _ (hmem j) i).1, (hgs.ends _ (hmem j) i).2.1⟩)
    (fun j l hjl i => hgs.merge _ (hmem j) _ (hmem l) (ht.injective.ne hjl) i) (fun j i => hls _ (hmem j) i)
  exact two_of_arc H (ne_of_lt (lt_of_le_of_lt hn₁ hn₂)) h₁ h₂ hwc hwi hpw hO harc hW

end MoT.Pf.S21_F1
