import MoT.S22G6BC
import MoT.S21BR

/-!
# 22.G6b: marks and clock of the chord in the future half, `k ≤ 2`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal
open MoT.Sfc MoT.SkB

namespace MoT.S22G6B

open scoped Real in
/-- **22.G6b.** -/
theorem marks_clock : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {h₀ : Ω → HField} {X : Ω → Stage} (hX : MoT.Sk22.HalfChord γ P h ξ h₀ X),
    ∀ᵐ x ∂P, let Z := lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))
      ∀ u : ℝ, 0 ≤ u → qArea γ (h₀ x) (MoT.Sk22.quantumHull γ (h₀ x) (X x).toDrive u) = ENNReal.ofReal u ∧
        ∀ (i : Side) (y : ℝ), 0 < y →
          let T := QuantumZipper.swallowTime (X x).realDriver ((i.sign * y : ℝ) : ℂ)
          let s : ℝ≥0 := MoT.Sk22.chordTime γ (h₀ x) (X x).toDrive u
          (ENNReal.ofReal (MoT.Sk22.runDepth Z i u) < bankLen γ (h₀ x) i (Ioc 0 y) → (s : ℝ≥0∞) < T) ∧
          ((s : ℝ≥0∞) < T → ENNReal.ofReal (MoT.Sk22.runDepth Z i u) ≤ bankLen γ (h₀ x) i (Ioc 0 y)) := by
  intro γ Ω _ P h ξ hγ hk hC h₀ X hX
  obtain ⟨σ, r, -, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  have hZ := (H P h ξ hC).1
  have hK : 8 ≤ kappa' γ := by
    have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
    unfold kappa'; rw [le_div_iff₀ h0]; linarith
  have h1 := ae_of_ae_map hX.chord.1 (hX.chord.2 ▸ ae_chord hK)
  have h2 := ae_of_ae_map hX.field.1 (hX.field.2 ▸ (S04L5.two_ends hγ).1 (2 - γ ^ 2 / 2) (by linarith))
  filter_upwards [hX.half, MoT.S19BRA.n19_3_lift γ hγ P h ξ hC 0 .right, MoT.S19BRA.n19_3_read γ hγ P h ξ hC 0 .right, MoT.S21BR.n21_H2_onto γ hγ P h ξ hC 0 .right,
    Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC, Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, h1, h2, hZ.zero, hZ.cont] with
    x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  obtain ⟨l, hl⟩ := a1
  obtain ⟨V, F, b, hL⟩ := exists_halfLift a2.2 hl
  have hR := a3 _ V F b hL
  obtain ⟨hT, T⟩ := timed_of (l := l) hk hL hR a6.2.1.1 a5.1 a5.2.2.1
  have hrec : Records γ (h₀ x) (b 0) (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) := by
    intro i y hy
    obtain ⟨b1, v, b2, b3, b4, b5⟩ := (a4 _ V F b hL i).2 0 rfl y hy
    have e : ∀ s, halfZ (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) 0 .right i s =
        coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) s) := fun s => by
      unfold halfZ
      rw [a9, sub_zero]; simp [Side.sign]
    have e' : bankPos γ (forget (oneBead l (h₀ x) (X x).path)) i 0 y = bankLen γ (h₀ x) i (Ioc 0 y) := bankPos_one ..
    refine ⟨e' ▸ b1, v, b3.1, fun w hw => ?_, b4, ?_⟩
    · have := b3.2 w hw
      rwa [e, e] at this
    · rw [← e, b5]; exact congrArg (fun t : ℝ≥0∞ => -t.toReal) e'
  intro Z u hu
  refine ⟨T.area_quantum a7.1 hu, fun i y hy => ?_⟩
  have hne : i.sign * y ≠ 0 := by cases i <;> simp [Side.sign, hy.ne']
  obtain ⟨m1, m2⟩ := marks T a7.1 a7.2 a10 hrec a8.2 hu i hy
  exact ⟨fun h3 => (T.alive_chord a7.1 hu hne).2 (m1 h3), fun h3 => m2 ((T.alive_chord a7.1 hu hne).1 h3)⟩

end MoT.S22G6B
