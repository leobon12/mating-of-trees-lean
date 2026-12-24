import MoT.SfcCone
import MoT.SrfOpen
import MoT.Pf.S17_N17W

/-!
# 19.N19.7: the open statements used by the proof of Theorem 19.3

No proofs here. Besides these, the proof uses the typed statements `MoT.Sfc.prop19_1` and `MoT.Sfc.lemma18_1` as they stand.

Not typed before, to be read:
* `n19_7_read`: Lemma 19.2 with one function for every setting and every time (19.N19.5: the function reads a bead and
  its place in the chain, it does not know the time of the cut);
* `n19_7_scale`: the scaling of the increments (the field `h + b`);
* `n19_7_rev`: 17.N17.2 (b) at a fixed quantum time: the walks of the reversed curve are the walks of the curve with the
  colours exchanged.

Under the names of the proof, from 17.N17.W (`MoT.Pf.S17_N17W`): `planeArea_add`, `clock_withDensity`, `ac_shift`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7o

/-- **Lemma 19.2, uniformly in the time.** For a side and a length of time there is one Borel function of the chain of
beads of a half which gives the increments over that time, whatever the setting and the time of the cut. -/
theorem n19_7_read (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) := by
  sorry

/-- **Scaling of the increments.** -/
theorem n19_7_scale (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (c : ℝ) (hc : 0 < c) :
    let D := fun (t : ℝ) x =>
      let η := quantumCurve γ (h x) (ξ x)
      ((increment γ (h x) η .left 0 t, increment γ (h x) η .right 0 t) : ℝ × ℝ)
    IdentDistrib (D (c ^ 2)) (fun x => c • D 1 x) P P := by
  sorry

/-- **17.N17.2 (b) at a fixed quantum time.** The walks of the reversed curve at the time `-t` are the walks of the curve at
the time `t`, the colours exchanged. -/
theorem n19_7_rev (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ i : Side, walk (γ ^ 2) (retime η fun s => -s) (-t) i = walk (γ ^ 2) η t i.opp := by
  sorry

/-- 17.N17.W: the area of `h + f`. -/
theorem planeArea_add (γ : ℝ) (h : PlaneField) (hA : AreaReadings γ (restrictField deletedPlane h)) (f : ℂ → ℝ)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    planeArea γ (h + regular ⊤ f) = (planeArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * f z)) := by
  exact MoT.Pf.S17_N17W.planeArea_add γ h hA f hf hs

/-- 17.N17.W: the clock of `h + f`. -/
theorem clock_withDensity (γ : ℝ) (μ : Measure ℂ) (a : Contour) (σ : ℝ ≃o ℝ) (hσ : σ 0 = 0) (ha : Continuous a.η)
    (hμ : MeasureTime μ a) (f : ℂ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ (∀ t, τ.symm t = ∫ v in (0 : ℝ)..t, Real.exp (γ * f (a.η v))) ∧
      clocked (μ.withDensity fun z => ENNReal.ofReal (Real.exp (γ * f z))) (retime a σ) = retime a τ := by
  exact MoT.Pf.S17_N17W.clock_withDensity γ μ a σ hσ ha hμ f hf hs

/-- 17.N17.W: absolute continuity of the shifted law. -/
theorem ac_shift (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (f : PlaneTest)
    (hf : tsupport f ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1})
    (hsign : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) ≤ 0) :
    (coneField γ W).map (fun h => h + regular ⊤ f) ≪ coneField γ W := by
  exact MoT.Pf.S17_N17W.ac_shift γ W hγ hW f hf hsign

end MoT.Pf.S19_N7o
