import MoT.S26FA
import MoT.S21BS

/-!
# 26.F: fibres of the curves of the closed disks

The proof is shorter than the row: a point of the open disk is a point of `int η [a,b]`, and such a
point is visited only in `[a,b]`, because the clock is the area (`S26FA.visit_inside`). So the links of 21.F4 (plane) stay in the interval, and
21.F4 also gives the number. 21.O3, 21.H3, 25.Fl4, 2.C5 are not used, nor that `(a,b)` is a gap or a bead. `of_inputs` is the same theorem with these as hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26F

open MoT.Sfc MoT.Lev MoT.Sk26

theorem turnC_one (η : Contour) : turnC .right 1 η = η := by
  cases η; simp [turnC, retime, Side.sign, Function.comp_def]

theorem turnZ_one (Z : ℝ → ℝ × ℝ) : turnZ .right 1 Z = Z := by
  funext t; simp [turnZ, Side.select]

/-- 26.F from its three inputs: 21.F4, the quantum clock (17.2), and the continuity of the path. -/
theorem of_inputs (F4 : (∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2),
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        (∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → ∀ s t,
          (η.η s = η.η t ↔ (s, t) ∈ MoT.Pf.S21_H4.linkRel z univ) ∧ (η.η s = η.η t ↔ (s, t) ∈ MoT.Pf.S21_H4.chain z univ M)) ∧
        ∀ p, (η.η ⁻¹' {p}).encard ≤ M)) (clk : (∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ))
    (hZ : ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, Continuous (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))))
    (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        let Z := lengthPair γ (h x) η
        (∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b → ∀ q, IsTimedDisk γ (h x) η a b q →
          FibreBound M (fun v => Z (a + v)) 0 (b - a) q.curve ∧
            ∀ y : ℂ, ‖y‖ = 1 → y ≠ 1 → {t ∈ Icc (0 : ℝ) (b - a) | q.curve t = y}.Finite) ∧
        ∀ a b : ℝ≥0, IsGap (simMin (futPath γ (h x) η)) a b → ∀ (e : Side) (c : ℝ), 0 < c →
          ∀ q, IsTimedDisk γ (scaleF γ c (h x)) (turnC e c η) (e.select (-(c ^ 2 * b)) (c ^ 2 * a)) (e.select (-(c ^ 2 * a)) (c ^ 2 * b)) q →
            FibreBound M (fun v => turnZ e c Z (e.select (-(c ^ 2 * b)) (c ^ 2 * a) + v)) 0 (c ^ 2 * (b - a)) q.curve := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨M, H⟩ := F4 γ hγ'
  refine ⟨M, fun P h ξ hC => ?_⟩
  filter_upwards [H P h ξ hC, hZ γ hγ' P h ξ hC, clk γ hγ' P h ξ hC] with x hx hz hq
  intro η Z
  have hF := hx.1 ⟨Z, hz⟩ rfl
  refine ⟨fun a b _ q hd => ⟨?_, fun y _ _ => fibre_finite hx.2 hd y⟩, fun a b _ e c hc q hd => ?_⟩
  · have := fibre_bound (z := ⟨Z, hz⟩) hq.2.1.1 hq.1 hF .right one_pos (by rw [turnC_one]; exact hd)
    rwa [show (⇑(⟨Z, hz⟩ : C(ℝ, ℝ × ℝ))) = Z from rfl, turnZ_one] at this
  · have := fibre_bound (z := ⟨Z, hz⟩) hq.2.1.1 hq.1 hF e hc hd
    have l : e.select (-(c ^ 2 * (a : ℝ))) (c ^ 2 * b) - e.select (-(c ^ 2 * (b : ℝ))) (c ^ 2 * a) = c ^ 2 * (b - a) := by
      cases e <;> simp [Side.select] <;> ring
    rwa [l] at this

/-- **26.F, fibres of the closed-disk curves.** One number `M` for all gaps and all beads, the beads in both orders and at all scales: (F) of 24.L3;
and in a gap a point of the circle other than the root is visited finitely often, (N) of 24.L3. -/
theorem n26_F (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        let Z := lengthPair γ (h x) η
        (∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b → ∀ q, IsTimedDisk γ (h x) η a b q →
          FibreBound M (fun v => Z (a + v)) 0 (b - a) q.curve ∧
            ∀ y : ℂ, ‖y‖ = 1 → y ≠ 1 → {t ∈ Icc (0 : ℝ) (b - a) | q.curve t = y}.Finite) ∧
        ∀ a b : ℝ≥0, IsGap (simMin (futPath γ (h x) η)) a b → ∀ (e : Side) (c : ℝ), 0 < c →
          ∀ q, IsTimedDisk γ (scaleF γ c (h x)) (turnC e c η) (e.select (-(c ^ 2 * b)) (c ^ 2 * a)) (e.select (-(c ^ 2 * a)) (c ^ 2 * b)) q →
            FibreBound M (fun v => turnZ e c Z (e.select (-(c ^ 2 * b)) (c ^ 2 * a) + v)) 0 (c ^ 2 * (b - a)) q.curve := by
  refine of_inputs @MoT.S21BS.n21_F4_check @MoT.Pf.S17_N17_3.quantum_clock ?_ γ hγ
  intro γ hγ Ω _ P h ξ hC
  obtain ⟨σ, r, -, -, H⟩ := MoT.SkB.thm19_3 γ hγ
  exact (H P h ξ hC).1.cont

end MoT.S26F
