import MoT.S26DAE
import MoT.S26DAG
import MoT.S26DAI
import MoT.S26DAH

/-!
# 26.D: every gap has a timed disk

Almost surely every gap `(a,b)` of the ancestor-free set of the path after time zero has its timed disk: the interior of `η [a,b]` in its median chart, with
the root at `∞`, the field in this chart and the curve; the curve starts and ends at the root, and almost every time is the only visit of its point.

* The gap is the filling interval of a component `V` of the chord of a bead (`gap_fill`).
* `V` has a closed chart with the root at `∞` in which the field is fine (`fine_charts`): the area, if finite, is an area of 24.N10.
* The image of `V` in the plane is the interior of `η [a,b]` (`region_eq`), and the curve lifts to the chart (`raw_of`). So the area is finite, the median
  chart exists (`Raw.centre`) and is the timed disk (`Raw.timed`, `Raw.disk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Sfc MoT.Lev MoT.Sec25Comp MoT.Sk25 MoT.Sk26

/-- A constant shift does not change the ancestor-free set. -/
theorem ancFree_incr (Z : ℝ → ℝ × ℝ) : ancFree (incrZ Z 0) = ancFree fun t : ℝ≥0 => Z t := by
  have h : ∀ s t, IsAnc (incrZ Z 0) s t ↔ IsAnc (fun t : ℝ≥0 => Z t) s t := fun s t => by
    simp only [IsAnc, incrZ, zero_add, Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right]
  unfold ancFree
  simp only [h]

/-- **26.D.** Almost surely every gap of the ancestor-free set has its timed disk; both ends of its curve are the root, and the curve in the unit disk is a
disk curve. -/
theorem n26_D : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b →
        ∃ q, IsTimedDisk γ (h x) η a b q ∧ q.2 (b - a) = pole ∧ DiskCurve (b - a) 0 (b - a) q.curve := by
  intro γ hγ Ω _ P h ξ hC
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  filter_upwards [gap_fill hγ P h ξ hC 0, fine_charts hγ P h ξ hC 0, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, S25FL4.n25_Fl4 hγ P h ξ hC 0,
    S25FL3.flat_area hγ P h ξ hC 0, Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC,
    ae_of_ae_map hC.field.1 (hC.field.2.symm ▸ S25FL3.good_cone hγ' (4 - γ ^ 2))]
    with x hgap hfine hbeads hF4 hF3 hclock harea hgood
  intro η a b hab
  have hη : Continuous η.η := hclock.2.1.1
  have h0 : η.η 0 = 0 := hclock.2.2.2.2.1
  obtain ⟨hμ, hfacts, hmul, -⟩ := harea
  have hab' : IsGap (ancFree (incrZ (lengthPair γ (h x) η) 0)) a b := by rw [ancFree_incr]; exact hab
  obtain ⟨D, p₀, F₀, o, e, β₀, hb₀, V₀, hV₀, ha₀, hb₀'⟩ := hgap a b hab'
  obtain ⟨p, F, β, V, χ, hb, hV, e1, e2, hχ, hf⟩ := hfine D p₀ F₀ o e β₀ hb₀ V₀ hV₀
  rw [← e1] at ha₀
  rw [← e2] at hb₀'
  obtain ⟨-, -, hs, -, -, -, hall⟩ := hbeads.2.2 D p F o e β hb
  obtain ⟨hB, s, φ, u, hw, hr⟩ := hall V hV
  obtain ⟨-, -, -, -, -, hvis, hfr⟩ := hF4 D p F o e β hb V hV
  have hocc := ((hF3 D p F o e β hb).2 V hV).2.2
  have R := raw_of hfacts h0 hb hV hB hχ (root_eq hs hV hχ hw hr) hvis hfr hocc (ha₀ ▸ a.2)
  rw [← ha₀, ← hb₀'] at R
  obtain ⟨ψ, κ, R', hm, hbal⟩ := R.centre hγ' hgood hη (fine_area hf (R.finite hγ' hgood hη))
  obtain ⟨q, hq, hend, hval⟩ := R'.timed hγ' hgood hη hm hbal
  exact ⟨q, hq, hend, R'.disk hη hμ hmul hval⟩

end MoT.S26DA
