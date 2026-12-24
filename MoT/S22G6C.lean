import MoT.S22G6CA
import MoT.S22G6CG
import MoT.S21BR

/-!
# 22.G6c: the chart of the future at quantum time one (prefix S22G6C)

The field `h₁` is the first-hit field of the future half at the time one (part A, with its law and its independence
of the lengths on `[0, 1]`); the chart is `chart_sample` (part G), for almost every sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal
open MoT.Sfc MoT.SkB MoT.S22G6B

namespace MoT.S22G6C

open scoped Real in
/-- **22.G6c.** After the quantum time one the rest of the half-plane, in the centred Loewner map and a dilation, is the first-hit chart of the future half at one:
its field has the law of `h₀`, is independent of the lengths on `[0, 1]`, and the two sides of the support interval have the lengths `Z^i_1 + b_i(1)`. -/
theorem future_chart : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {h₀ : Ω → HField} {X : Ω → Stage} (hX : MoT.Sk22.HalfChord γ P h ξ h₀ X),
    ∃ h₁ : Ω → HField, MoT.Sk22.FutureChart γ P h₀ X (fun x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) h₁ := by
  intro γ Ω _ P h ξ hγ hk hC h₀ X hX
  obtain ⟨h₁, hf, hi, hH⟩ := future_field hγ hk hC
  refine ⟨h₁, hf, hi, ?_⟩
  obtain ⟨σ, r, -, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  have hZ := (H P h ξ hC).1
  have hK : 8 ≤ kappa' γ := by
    have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
    unfold kappa'; rw [le_div_iff₀ h0]; linarith
  have hg := (S04L5.two_ends hγ).1 (2 - γ ^ 2 / 2) (by linarith)
  have h1 := ae_of_ae_map hX.chord.1 (hX.chord.2 ▸ ae_chord hK)
  have h2 := ae_of_ae_map hX.field.1 (hX.field.2 ▸ hg)
  have h3 := ae_of_ae_map hf.1 (hf.2 ▸ hg)
  filter_upwards [hX.half, hH, MoT.S19BRA.n19_3_lift γ hγ P h ξ hC 0 .right, MoT.S19BRA.n19_3_read γ hγ P h ξ hC 0 .right, MoT.S19BRA.n19_3_lift γ hγ P h ξ hC 1 .right,
    MoT.S19BRA.n19_3_read γ hγ P h ξ hC 1 .right, MoT.S21BR.n21_H2_onto γ hγ P h ξ hC 0 .right, MoT.S21BR.n21_H2 γ hγ P h ξ hC 1 .right,
    Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC, Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, h1, h2, h3, hZ.zero, hZ.cont] with
    x a1 a1' a2 a3 a2' a3' a4 a4' a5 a6 a7 a8 a8' a9 a10
  obtain ⟨l₀, hl₀⟩ := a1
  obtain ⟨l₁, p₁, hp₁, hl₁⟩ := a1'
  obtain ⟨V, F, b, hL⟩ := exists_halfLift a2.2 hl₀
  obtain ⟨V', F', b', hL'⟩ := exists_halfLift a2'.2 hl₁
  have hrec : Records γ (h₀ x) (b 0) (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) := by
    intro i y hy
    have hb : bankOf .right i = i := by simp [bankOf, Side.select]
    obtain ⟨b1, v, b2, b3, b4, b5⟩ := (a4 _ V F b hL i).2 0 rfl y hy
    have e : ∀ u, halfZ (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) 0 .right i u =
        coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) u) := fun u => by
      rw [halfZ_right, a9, zero_add]; cases i <;> simp [coord, Side.select]
    have e' : bankPos γ (forget (oneBead l₀ (h₀ x) (X x).path)) i 0 y = bankLen γ (h₀ x) i (Ioc 0 y) := bankPos_one ..
    rw [hb] at b1 b4 b5
    refine ⟨e' ▸ b1, v, b3.1, fun w hw => ?_, b4, ?_⟩
    · have := b3.2 w hw
      rwa [e, e] at this
    · rw [← e, b5]; exact congrArg (fun t : ℝ≥0∞ => -t.toReal) e'
  rw [← hp₁] at a8' ⊢
  exact chart_sample hk hL (a3 _ V F b hL) hL' (a3' _ V' F' b' hL') a6.2.1.1 a5.1 a5.2.2.1 a5.2.1 a7.1 a7.2 a9 a10 hrec (a4' _ V' F' b' hL') a8.2 a8'.2

end MoT.S22G6C
