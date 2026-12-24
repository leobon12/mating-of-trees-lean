import MoT.Anc_3_text2Def
import MoT.SrfLaws

/-!
# 24.N8: Lemma 24.4, the bead seen from a point of its lower bank

`γ ∈ (0,2)`, `a > 0` (used: `a = c` and `a = d`), `b = γ/2`. Fields live on the upper half plane; the strip point `x + iθ` is `e^{x+iθ}`,
so the lower bank is `(0,∞)`, the horizontal translation by `x` is the coordinate change `z ↦ e^x z`, and a radial process `X` is
`radField γ X`. `rooted γ a v u p` is `h_v = G - a|Re ·| + b K(·, v) + u`: `G = twoBM + lateral` the free field pinned on the unit semicircle,
`K(z, v) = -2 log|z - e^v| + 2 log max(|z|,1) + 2v` its covariance with the boundary point `e^v`, `v ≥ 0`.

`S24N8A.n8_rooted` is (a) (at `v = 0`) and (b) (with one constant for all `v`): the measure `n_{(a)}(dh) ν_h(dt)` of a bead with a point `t` of the
lower bank, seen from the point, is a constant times the law of `h_v` seen from `v`, weighted by `e^{b(b-a)v} e^{(b-a)u} du`.
`n8_bead` and `S24N8B.n8_rootedField` are (c) for the bead and for `h_v`.

Words used, not typed again: `beadMeasure`, `fieldSample`, `latH`, `radField`, `chg`, `qLen`, `qArea`, `bankTotal` (drafts `Srf*`), `twoBM`
(the reading of 3.F3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec24N8

/-- `b K(·, v)`: `γ/2` times the covariance of the pinned free field with the boundary point `e^v`, `v ≥ 0`. -/
def insert (γ v : ℝ) (z : ℂ) : ℝ :=
  γ / 2 * (-(2 * Real.log ‖z - (Real.exp v : ℂ)‖) + 2 * Real.log (max ‖z‖ 1) + 2 * v)

/-- `h_v` with the constant `u`, for the sample `p` of the Brownian motion and the lateral field. -/
def rooted (γ a v u : ℝ) (p : TwoSided × HField) : HField :=
  radField γ (fun x => twoBM 2 p.1 x - a * |x| + u) p.2 + regular hWin (insert γ v)

/-- The field seen from the point `t > 0` of the lower bank. -/
def seen (γ t : ℝ) (h : HField) : HField := chg γ hWin (fun z => (t : ℂ) * z) h

/-- Lengths and area are finite, without atoms and of full support. -/
def Good (γ : ℝ) (h : HField) : Prop :=
  (∀ s : Side, bankTotal γ h s < ⊤) ∧ qArea γ h univ < ⊤ ∧ (∀ t : ℝ, qLen γ h {t} = 0) ∧ (∀ z : ℂ, qArea γ h {z} = 0) ∧
    (∀ p q : ℝ, p < q → 0 < qLen γ h (Ioo p q)) ∧
    ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ {z | 0 < z.im} → 0 < qArea γ h V

/-- **24.N8 (c), for the bead** (Lemma 24.4). Almost every bead has finite bank lengths and finite area, without atoms and with full support. -/
theorem n8_bead (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) : ∀ᵐ h ∂beadMeasure γ a, Good γ h := by
  sorry

end MoT.Sec24N8
