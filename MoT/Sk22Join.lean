import MoT.Sk22JoinB
import MoT.S22G10

/-!
# Join of Section 22: 22.1, 22.C4 = 22.2, items 1.10 and 1.9

* `thm22_1`: Lemma 22.1 from the proved `Pf.S22_G2`.
* `expo_eq_dual`: `p = 4/k` on `(0,4)` from 22.C3, 22.G7, 22.G10; `n22_C4`: `r = -cos(π k/4)`, with `Sfc.thm19_3`.
* `thm22_2`: the form with `σ`; `join1_10`, `join1_9`: the types of `Sfc.item1_10`, `Sfc.item1_9`. For 1.9 also `Pf.S17_N17_3.quantum_clock`, `Sfc.thm17_1`, `Sfc.prop19_1`.
* Item 1.13 (`Lev.item_1_13`) is a statement on the Brownian pair with this correlation; `planar_right` gives its hypothesis for the pair of lengths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint MoT.Sfc MoT.Lev

namespace MoT.Sk22

universe u

/-- **Lemma 22.1** (`l:jac`), true for all `K > 4`: for a chordal `SLE_K` from `0` in `ℍ` and two real marks `±x`, `0 < 2x < c`, `q = K/2 - 2`: the gap
`D = g(x) - g(-x)` reaches `c` before a hit with probability at most `C_α (2x/c)^{α q}`, `0 < α < 1`; and it reaches `c` with the tip at distance at
least `ε₀ c` from both images with probability at least `C (2x/c)^q`. -/
theorem thm22_1 {K : ℝ} (hK : 4 < K) :
    (∀ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → (∀ t, Measurable (B t)) → (∀ ω, Continuous (B · ω)) → ∀ x c : ℝ, 0 < x → 2 * x < c →
        P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ alive (QuantumZipper.drive K B ω) t x ∧ c ≤ gapSpan (QuantumZipper.drive K B ω) t x} ≤
          C * (2 * x / c) ^ (α * (K / 2 - 2))) ∧
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → (∀ t, Measurable (B t)) → (∀ ω, Continuous (B · ω)) → ∀ x c : ℝ, 0 < x → 2 * x < c →
        C * (2 * x / c) ^ (K / 2 - 2) ≤
          P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ alive (QuantumZipper.drive K B ω) t x ∧ gapSpan (QuantumZipper.drive K B ω) t x = c ∧
            ε₀ * c ≤ (QuantumZipper.fwdMap (QuantumZipper.drive K B ω) t (x : ℂ)).re ∧
            ε₀ * c ≤ -(QuantumZipper.fwdMap (QuantumZipper.drive K B ω) t ((-x : ℝ) : ℂ)).re} := by
  refine ⟨fun α hα => ?_, ?_⟩
  · obtain ⟨C, hC, H⟩ := Pf.S22_G2.two_gaps_upper.{u} hK hα.1 hα.2
    refine ⟨C, hC, fun hB hm hc x c hx hxc => ?_⟩
    simpa only [alive, gapSpan, and_assoc] using H hB hm hc x c hx hxc
  · obtain ⟨ε₀, C, h1, h2, H⟩ := Pf.S22_G2.two_gaps_lower.{u} hK
    refine ⟨ε₀, C, h1, h2, fun hB hm hc x c hx hxc => ?_⟩
    simpa only [alive, gapSpan, and_assoc] using H hB hm hc x c hx hxc

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- `p = 4/k` for all `0 < k < 4`. -/
theorem expo_eq_dual (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {σ r : ℝ} (hσ : 0 < σ) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hZ : BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P) : expo r = 4 / γ ^ 2 := by
  rcases le_or_gt (γ ^ 2) 2 with hk | hk
  · exact (n22_G7 hγ hk hC hσ hr hZ).antisymm (MoT.S22G10.n22_G10 hγ hk hC hσ hr hZ)
  · exact n22_C3c hγ hk hC hσ hr hZ

/-- **22.C4**, first half: the correlation of the pair of 19.3 is `-cos(π k/4) = -cos(4π/K)`. -/
theorem n22_C4 (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {σ r : ℝ} (hσ : 0 < σ) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hZ : BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P) :
    r = -Real.cos (π * γ ^ 2 / 4) ∧ r = -Real.cos (4 * π / kappa' γ) := by
  have hp := expo_eq_dual hγ hC hσ hr hZ
  have hθ := Pf.S02_C0.angle_mem hr
  have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have ha : angle r = π * γ ^ 2 / 4 := by
    rw [expo, div_eq_div_iff hθ.1.ne' h0.ne'] at hp; linarith
  have hr' : r = -Real.cos (π * γ ^ 2 / 4) := by
    have := Pf.S02_C0.cos_angle hr
    rw [ha] at this; linarith
  exact ⟨hr', hr'.trans (correlation_mem hγ).1.symm⟩

/-- **Theorem 22.2** in the units of Section 19: Theorem 19.3 holds with `r = -cos(π k/4)`, `σ` depending on `γ` only. -/
theorem thm22_2 (hγ : γ ∈ Ioo 0 2) : ∃ σ : ℝ, 0 < σ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      let Z := fun x => lengthPair γ (h x) (η x)
      BrownianPair σ (-Real.cos (4 * π / kappa' γ)) (fun t x => Z x t) P ∧ (∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x)) ∧
        ∀ t, ∀ᵐ x ∂P, ∀ i, coord i (Z x t) = increment γ (h x) (η x) i 0 t := by
  obtain ⟨σ, r, hσ, hr, H⟩ := MoT.SkB.thm19_3 γ hγ
  refine ⟨σ, hσ, fun P h ξ hC => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := H P h ξ hC
  have e := (n22_C4 hγ hC hσ hr h1).2
  exact ⟨e ▸ h1, h2, h3⟩

open scoped Classical in
/-- **Item 1.10**, exactly the type of `Sfc.item1_10`. -/
theorem join1_10 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2), BrownianLengths γ := by
  intro γ hγ
  obtain ⟨σ, hσ, H⟩ := thm22_2 hγ
  have hv : 0 < (σ ^ 2)⁻¹ := by positivity
  refine ⟨(σ ^ 2)⁻¹, hv, fun P h ξ hC => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H P h ξ hC
  have h4 := h1.rescale hv
  rw [Real.sqrt_inv, Real.sqrt_sq hσ.le, mul_inv_cancel₀ hσ.ne'] at h4
  exact ⟨h4, h2, h3⟩

/-- The pair read from time zero on is a planar Brownian motion with the correlation asked in `Lev.item_1_13`. -/
theorem planar_right (hγ : γ ∈ Ioo 0 2) : ∃ σ : ℝ, 0 < σ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      IsPlanarBM σ (-Real.cos (4 * π / kappa' γ)) (fun (t : ℝ≥0) x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P := by
  obtain ⟨σ, hσ, H⟩ := thm22_2 hγ
  have hr := (correlation_mem hγ).2
  exact ⟨σ, hσ, fun P h ξ hC => S31B1.planar_of_pair (H P h ξ hC).1 (abs_le.2 ⟨hr.1.le, hr.2.le⟩)⟩

open scoped Classical in
/-- **Item 1.9**, exactly the type of `Sfc.item1_9`. -/
theorem join1_9 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2),
    (kappa' γ ∈ Ioc 4 8 → BrownianLengths γ) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      (∀ᵐ x ∂P, MeasureTime (planeArea γ (h x)) (η x) ∧ (η x).η 0 = 0) ∧
      (∀ t : ℝ, let X := fun x => onSphere₁ γ (h x) (η x)
        let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
        AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y) ∧
      ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
        (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (η x) 0 e (r e x)) ∧
        P.map (fun x => (plainBeads γ (forget (r .left x)), plainBeads γ (forget (r .right x)))) =
          (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) ∧
        P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  intro γ hγ
  refine ⟨fun _ => join1_10 γ hγ, fun P h ξ hC => ⟨?_, fun t => MoT.SkB.thm17_1 γ hγ P h ξ hC t, ?_⟩⟩
  · filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
    exact ⟨hx.1, hx.2.2.2.2.1⟩
  · obtain ⟨r, hm, hr, hl⟩ := MoT.SkB.prop19_1 γ hγ P h ξ hC 0
    refine ⟨r, hm, hr, ?_, hl⟩
    obtain ⟨g, hg, hgr⟩ := S13S2.plain_forget (γ := γ)
    have hw : (halfLaw γ).map g = wedge γ (2 - γ ^ 2 / 2) := by
      unfold halfLaw wedge
      rw [Measure.map_map hg (measurable_beads γ 1), show g ∘ beads γ = plainBeads γ ∘ forget from funext fun r => (hgr r).symm,
        ← Measure.map_map (measurable_plainBeads γ) S15B51.measurable_forget, S15B51.forget_decorated]
    have hb : AEMeasurable (fun x => (beads γ (r .left x), beads γ (r .right x))) P :=
      ((measurable_beads γ 1).comp_aemeasurable (hm .left)).prodMk ((measurable_beads γ 1).comp_aemeasurable (hm .right))
    have e : (fun x => (plainBeads γ (forget (r .left x)), plainBeads γ (forget (r .right x)))) =
        Prod.map g g ∘ fun x => (beads γ (r .left x), beads γ (r .right x)) := by
      funext x; simp only [Function.comp, Prod.map, hgr]
    have : IsProbabilityMeasure (halfLaw γ) := by
      unfold halfLaw; exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (hg.prodMap hg).aemeasurable hb, hl, ← hw, Measure.map_prod_map _ _ hg hg]

end MoT.Sk22
