import MoT.S28C1
import MoT.S28C2A

/-!
# Piece 28.C2: the walls of a counterflow line read from `0` to `∞`

Text 42-general.tex, lines 83 to 103 and 168 to 171.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C2

open MoT.For MoT.S28C1

/-- **28.C2. The walls read from `0` to `∞`** (text lines 83 to 103, 168 to 171). `W_i = k - 2 + kρ_i/4`, `w = 2 - k/2`.
1. The left wall is an `SLE_k(W₁-2; w+W₂-2)` if `W₁ > 0`; the right wall an `SLE_k(W₁+w-2; W₂-2)` if `W₂ > 0`. (For `W₁ = 0` the latter is
   `SLE_k(w-2; W₂-2)`: "the other walk if ordinary is simply the two-sector cut"; the wall of weight zero is the ray, `S28C1.walls`.)
2. If both are positive: given the left wall, the right one is an `SLE_k(w-2; W₂-2)` in each component on its right, independently; given the
   right wall, the left one is an `SLE_k(W₁-2; w-2)` in the components on its left.
3. For `4 < K < 8` the critical chord read backwards is a critical chord. -/
theorem walls_outward (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    let K := dual (γ ^ 2)
    let P := adjLaw K ρ₁ ρ₂
    let W₁ := sideW γ ρ₁
    let W₂ := sideW γ ρ₂
    let w := midW γ
    (0 < W₁ → HasLawOn P (fun c => wall c .left) (adjLaw (γ ^ 2) (W₁ - 2) (w + W₂ - 2))) ∧
    (0 < W₂ → HasLawOn P (fun c => wall c .right) (adjLaw (γ ^ 2) (W₁ + w - 2) (W₂ - 2))) ∧
    (0 < W₁ → 0 < W₂ →
      Conditional P (fun c => wall c .left) (fun c => wall c .right) (SecondWall (γ ^ 2) (w - 2) (W₂ - 2) .right) ∧
      Conditional P (fun c => wall c .right) (fun c => wall c .left) (SecondWall (γ ^ 2) (W₁ - 2) (w - 2) .left)) ∧
    (√2 < γ → HasLawOn (critical K) changeEnds (critical K)) := by
  intro K P W₁ W₂ w
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have hk0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hk : flowing (γ ^ 2) := ⟨hk0, hk4⟩
  have side : ∀ ρ, sideW γ ρ = γ ^ 2 / 4 * (ρ - crit K) := fun ρ => by
    simp only [sideW, K, crit, dual]; field_simp; ring
  have nonneg : ∀ ρ, crit K ≤ ρ → 0 ≤ sideW γ ρ := fun ρ h => by
    rw [side]; exact mul_nonneg (by positivity) (sub_nonneg.2 h)
  have pos : ∀ ρ, 0 < sideW γ ρ → crit K < ρ := fun ρ h => by
    rw [side] at h; exact sub_pos.1 (pos_of_mul_pos_right h (by positivity))
  have hW₁ : 0 ≤ W₁ := nonneg ρ₁ h₁
  have hW₂ : 0 ≤ W₂ := nonneg ρ₂ h₂
  have hw : 0 < w := by simp only [w, midW]; linarith
  obtain ⟨hshape, -, -, -, hL, hR, hLR, -⟩ := S28C1.walls γ ρ₁ ρ₂ hγ h₁ h₂
  have simple : ∀ s, ∀ᵐ c ∂P, (wall c s).Simple ∧ halfChord (wall c s) := fun s =>
    hshape.mono fun c hc => ⟨(hc.isWall s).2.1, (hc.isWall s).1⟩
  have e₁ : -2 < W₂ + w - 2 := by linarith
  have e₂ : -2 < W₁ + w - 2 := by linarith
  have e₃ : -2 < w - 2 := by linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · have e₄ : -2 < W₁ - 2 := by linarith
    rw [add_comm w W₂]
    exact turn_law (P := P) (F := fun c => wall c .left) (a := W₂ + w - 2) (b := W₁ - 2) hk e₁ e₄ (hL (pos ρ₁ h))
  · have e₅ : -2 < W₂ - 2 := by linarith
    exact turn_law (P := P) (F := fun c => wall c .right) (a := W₂ - 2) (b := W₁ + w - 2) hk e₅ e₂ (hR (pos ρ₂ h))
  · have e₄ : -2 < W₁ - 2 := by linarith
    have e₅ : -2 < W₂ - 2 := by linarith
    obtain ⟨h3, h4⟩ := hLR (pos ρ₁ h) (pos ρ₂ h')
    exact ⟨turn_conditional (P := P) (F := fun c => wall c .left) (G := fun c => wall c .right) (s := .left)
        (a := W₂ - 2) (b := w - 2) hk e₅ e₃ (simple .left) h3,
      turn_conditional (P := P) (F := fun c => wall c .right) (G := fun c => wall c .left) (s := .right)
        (a := w - 2) (b := W₁ - 2) hk e₃ e₄ (simple .right) h4⟩
  · have h2 : 2 < γ ^ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hK : narrow K := by
      constructor
      · simp only [K, dual]; rw [lt_div_iff₀ hk0]; linarith
      · simp only [K, dual]; rw [div_lt_iff₀ hk0]; linarith
    exact ⟨Lib.N17_2Rev.measurable_changeEnds.aemeasurable,
      Lib.N6_5.reverseLaw_adjLaw (n17_3 K (crit K) (crit K) hK le_rfl le_rfl).1⟩

end MoT.S28C2
