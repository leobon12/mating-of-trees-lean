import MoT.Anc3Def

/-!
# Section 3, running text on the strip: radial and lateral parts, modes, symmetries (`05-field.tex` lines 160 to 196; report docs/reading/sections-03-06.md, F3)

In the chart `z = e^{x+iy}` a radial function is a function of `x = log|z|`, and the lateral field has the modes `cos(ny)` (and `sin(ny)` in the
plane), `y = arg z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- Two-sided Brownian motion of variance rate `v`, zero at zero. -/
def twoBM (v : ℝ) (b : TwoSided) (x : ℝ) : ℝ := √v * (if 0 ≤ x then b.1 x.toNNReal else b.2.1 0 (-x).toNNReal)

/-- **Radial and lateral part.** The free field on `ℍ` pinned on the unit semicircle is `√2 B(log|z|)` plus the independent lateral field; the
whole-plane field pinned on the unit circle is `B(log|z|)` plus the independent lateral field; `B` a two-sided Brownian motion. -/
theorem anc_3_text_radial :
    HasLawOn (fieldSample hWin latH) (fun p => p.2 + regular hWin fun z => twoBM 2 p.1 (Real.log ‖z‖))
      (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)) ∧
    HasLawOn (fieldSample ⊤ latC) (fun p => p.2 + regular ⊤ fun z => twoBM 1 p.1 (Real.log ‖z‖))
      (gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)) := by
  sorry

/-- `a` is a family of independent stationary Ornstein-Uhlenbeck processes with `E a_i(s) a_i(t) = v_i e^{-n_i |s-t|}`. -/
structure IsOUFamily {Ω ι : Type} [MeasurableSpace Ω] (P : Measure Ω) (v n : ι → ℝ) (a : ι → Ω → C(ℝ, ℝ)) : Prop where
  meas : ∀ i, Measurable (a i)
  gauss : ∀ i, IsGaussianProcess (fun (t : ℝ) ω => a i ω t) P
  mean : ∀ i t, ∫ ω, a i ω t ∂P = 0
  cov : ∀ i s t, cov[fun ω => a i ω s, fun ω => a i ω t; P] = v i * Real.exp (-(n i) * |s - t|)
  indep : iIndepFun a P

/-- **The modes of the lateral field**, (3.1) `eq:ou`. On the strip `Y = ∑_{n≥1} Y_n(x) cos(ny)` with independent Ornstein-Uhlenbeck processes,
`E Y_n(s) Y_n(t) = (2/n) e^{-n|s-t|}`; on the cylinder there are cosine and sine modes, with `(1/n) e^{-n|s-t|}`. The modes are Borel functions of
the field, and the series converges to the field in `L²` on every test. (In the index, `n` stands for the mode `n + 1`; `true` is cosine.) -/
theorem anc_3_text_modes :
    (∃ a : ℕ → HField → C(ℝ, ℝ), IsOUFamily (gaussField hWin latH) (fun n : ℕ => 2 / ((n : ℝ) + 1)) (fun n : ℕ => (n : ℝ) + 1) a ∧
      ∀ φ : HTest, Tendsto (fun N => eLpNorm (fun Y => Y φ - ∑ n ∈ Finset.range N,
        ∫ z, a n Y (Real.log ‖z‖) * Real.cos (((n : ℝ) + 1) * z.arg) * φ z) 2 (gaussField hWin latH)) atTop (𝓝 0)) ∧
    ∃ a : ℕ × Bool → PlaneField → C(ℝ, ℝ),
      IsOUFamily (gaussField ⊤ latC) (fun i : ℕ × Bool => 1 / ((i.1 : ℝ) + 1)) (fun i : ℕ × Bool => (i.1 : ℝ) + 1) a ∧
      ∀ φ : PlaneTest, Tendsto (fun N => eLpNorm (fun Y => Y φ - ∑ n ∈ Finset.range N,
        ∫ z, (a (n, true) Y (Real.log ‖z‖) * Real.cos (((n : ℝ) + 1) * z.arg) +
          a (n, false) Y (Real.log ‖z‖) * Real.sin (((n : ℝ) + 1) * z.arg)) * φ z) 2 (gaussField ⊤ latC)) atTop (𝓝 0) := by
  sorry

/-- The field reflected in the imaginary axis: `h(-z̄)`. On the strip this is `y ↦ π - y`, which interchanges the banks. -/
def flipFld (h : HField) : HField := Classical.epsilon fun k => ∀ φ : HTest, k φ = h (asTest hWin fun z => φ (-star z))

/-- **Symmetries of the lateral fields** ("it is translation stationary", and invariant under both reflections). On `ℍ`: dilations (translations of
the strip), `z ↦ -z̄` (interchange of the banks), `z ↦ -1/z` (interchange of the ends). On the plane: rotations and dilations, `z ↦ z̄`, and, off
`0`, `z ↦ 1/z`. -/
theorem anc_3_text_symm :
    (∀ a : ℝ, 0 < a → HasLawOn (gaussField hWin latH) (S03F1.comp hWin (mulChart a)) (gaussField hWin latH)) ∧
    HasLawOn (gaussField hWin latH) flipFld (gaussField hWin latH) ∧
    HasLawOn (gaussField hWin latH) (S03F1.comp hWin fun z => -1 / z) (gaussField hWin latH) ∧
    (∀ a : ℂ, a ≠ 0 → HasLawOn (gaussField ⊤ latC) (S03F1.comp ⊤ (mulChart a)) (gaussField ⊤ latC)) ∧
    HasLawOn (gaussField ⊤ latC) (S03F1.conjFld ⊤) (gaussField ⊤ latC) ∧
    HasLawOn (gaussField ⊤ latC) (fun Y => S03F1.comp deletedPlane (fun z => 1 / z) (restrictField deletedPlane Y))
      ((gaussField ⊤ latC).map (restrictField deletedPlane)) := by
  sorry

end MoT.Anc
