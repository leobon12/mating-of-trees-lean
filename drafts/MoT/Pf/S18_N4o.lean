import MoT.Pf.S18_N4c
import MoT.Pf.S18_N4g
import MoT.Pf.S18_N4m
import MoT.Anc3Def
import MoT.SrfFan
import MoT.Pf.S17_N17_6
import MoT.Pf.S17_RerootAC

/-!
# 18.N18.4: what the proof uses

Five statements. Four are proved, from the anchor statements of Sections 3, 4 and 16; `walks_at_marks` is **not proved**.
Besides them, the proof of `n18_4` uses `MoT.Sfc.quantum_clock` and `MoT.Anc.anc_16_1` (through `anc_16_1_outward`).

* `slit_chart_length`, `slit_chart_edge`: the cut law 16.2 (1) read in the shore charts of the flow line which cuts the cone.
* `rerooting`: Theorem 17.1 as an invariance of the pair (field, contour), with the dilation measurable in the time and the
  pair together.
* `reroot_ac`: the contour re-rooted at a fixed quantum time and put back into area time has no new null sets.
* `walks_at_marks`: the two clauses for the walks from the first visits of deterministic points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4

open IGBlueprint MoT.Sfc MoT.Anc

/-- In every shore chart of the walk the field in this chart satisfies the edge rule on the arc of the chart. -/
def WalkEdge (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) (i : Side) : Prop :=
  ∀ (j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart (walk (γ ^ 2) c t i) j F J u →
    EdgeRule γ hWin J (chg γ hWin (localCoord F) h)

/-- The cut of the cone: in every shore chart of the flow line the field satisfies the edge rule. -/
theorem slit_chart_edge (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ q ∂coneSlit γ (4 - γ ^ 2), ∀ (j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart (q.2 0) j F J u →
      EdgeRule γ hWin J (chg γ hWin (localCoord F) q.1) :=
  S18_N4g.slit_chart_edge γ hγ

/-- The cut of the cone: the length of the left shore is read in every shore chart of the flow line, from both sides. -/
theorem slit_chart_length (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ q ∂coneSlit γ (4 - γ ^ 2), ∀ d, IsSlitCut γ q d → ChartLength γ q.1 (q.2 0) (shoreLen γ d .left) :=
  slit_chart_length_of_edge γ hγ (slit_chart_edge γ hγ)

/-- Re-rooting at the time `t`, followed by the dilation by `a`. -/
def shiftPair (γ : ℝ) (a : ℝ) (p : PlaneField × Contour) (t : ℝ) : PlaneField × Contour :=
  (chg γ ⊤ (fun z => (a : ℂ) * z) (rerootField γ p.1 p.2 t), dilate ((a : ℂ)⁻¹) (reroot p.2 t))

/-- **Theorem 17.1**, jointly in the time: one positive dilation `a t p` for every time and pair, such that re-rooting and
dilating keeps the law of (field, contour in quantum time) for every time, and is jointly measurable in time and pair. -/
theorem rerooting {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let Z := fun x => (h x, quantumCurve γ (h x) (ξ x))
    AEMeasurable Z P ∧ ∃ a : ℝ → PlaneField × Contour → ℝ, (∀ t p, 0 < a t p) ∧
      (∀ t, MeasurePreserving (fun p => shiftPair γ (a t p) p t) (P.map Z) (P.map Z)) ∧
      AEMeasurable (fun w : ℝ × (PlaneField × Contour) => shiftPair γ (a w.1 w.2) w.2 w.1)
        (volume.prod (P.map Z)) := by
  intro Z
  obtain ⟨hZ, a, ha, hT, hm⟩ := MoT.Pf.S17_N17_6.n17_6_flow γ hγ P h ξ hC
  exact ⟨hZ, a, ha, fun t => (hT t).2, hm⟩

/-- For a fixed quantum time `t`, what holds for almost every area-time contour holds for the contour re-rooted at `t`. -/
theorem reroot_ac {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) (p : Contour → Prop) (hp : ∀ᵐ c ∂curveLaw γ, p c) :
    ∀ᵐ x ∂P, p (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)) :=
  MoT.Pf.S17_RerootAC.reroot_ac γ hγ P h ξ hC t p hp

/-- The walks from the first visits of deterministic points. -/
theorem walks_at_marks {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ n i, WalkLength γ (h x) (η x) ((η x).through (z n)) i ∧ WalkEdge γ (h x) (η x) ((η x).through (z n)) i := by
  sorry

end MoT.Pf.S18_N4
