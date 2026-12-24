import MoT.S28C1K
import MoT.ForTestWall

/-!
# Piece 28.C1: the two walls of a counterflow line and the critical chords between them

Text 42-general.tex, lines 52 to 127. Library: IG I Theorem 1.4 (both parts) and Lemma 5.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C1

open MoT.For

/-- **28.C1.** Let `0 < k = γ² < 4`, `K = 16/k`, `ρ₁, ρ₂ ≥ K/2 - 4`, and let `c` be a chordal `SLE_K(ρ₁;ρ₂)` in `ℍ` from `0` to `∞`. Put
`W_i = k - 2 + kρ_i/4` and `w = 2 - k/2`. Almost surely `c` has exactly one left and one right wall, with the geometry `WallShape`, and
1. the walls are measurable functions of `c`;
2. a wall of side weight `W_i = 0` is the ray;
3. as seen from `∞`, the left wall is an `SLE_k(W₂+w-2; W₁-2)` and the right wall an `SLE_k(W₂-2; W₁+w-2)`, if their side weight is
   positive (the table of the text; left and right force as seen from `∞`);
4. if both are positive: given the left wall, the right one is an `SLE_k(W₂-2; w-2)` in the components on its left as seen from `∞`,
   independently; given the right wall, the left one is an `SLE_k(w-2; W₁-2)`;
5. given both walls, the parts of `c` in the components between them are independent critical chords. -/
theorem walls (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    let K := dual (γ ^ 2)
    let P := adjLaw K ρ₁ ρ₂
    let W₁ := sideW γ ρ₁
    let W₂ := sideW γ ρ₂
    let w := midW γ
    (∀ᵐ c ∂P, WallShape c) ∧ (∀ s, AEMeasurable (fun c => wall c s) P) ∧
    (ρ₁ = crit K → ∀ᵐ c ∂P, wall c .left = rayCurve .left) ∧
    (ρ₂ = crit K → ∀ᵐ c ∂P, wall c .right = rayCurve .right) ∧
    (crit K < ρ₁ → HasLawOn P (fun c => changeEnds (wall c .left)) (adjLaw (γ ^ 2) (W₂ + w - 2) (W₁ - 2))) ∧
    (crit K < ρ₂ → HasLawOn P (fun c => changeEnds (wall c .right)) (adjLaw (γ ^ 2) (W₂ - 2) (W₁ + w - 2))) ∧
    (crit K < ρ₁ → crit K < ρ₂ →
      Conditional P (fun c => changeEnds (wall c .left)) (fun c => changeEnds (wall c .right))
        (SecondWall (γ ^ 2) (W₂ - 2) (w - 2) .left) ∧
      Conditional P (fun c => changeEnds (wall c .right)) (fun c => changeEnds (wall c .left))
        (SecondWall (γ ^ 2) (w - 2) (W₁ - 2) .right)) ∧
    Conditional P bothWalls id (CriticalBetween K) := by
  intro K P W₁ W₂ w
  have hK : 4 < K := four_lt hγ
  have hk : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hd : dual K = γ ^ 2 := dual_two hγ.1
  have hc : -2 < crit K := by unfold crit; linarith
  have hl : -2 < ρ₁ := hc.trans_le h₁
  have hr : -2 < ρ₂ := hc.trans_le h₂
  obtain ⟨w1, w2, w3, w4, w5⟩ := weights hγ
  obtain ⟨Ω, _, _, Q, _, X, A, S⟩ := exists_seen hK h₁ h₂
  have r1 (s : Side) : changeEnds (alongRay s) = rayCurve s.opp := by rw [rayCurve_eq]; exact Lib.N9_4Fin.ends_ray s
  refine ⟨(S.shape hK hl hr).mono fun c h => h.2.2.2, fun s => ?_, fun e => ?_, fun e => ?_, fun h => ?_, fun h => ?_,
    fun h h' => ⟨?_, ?_⟩, S.between hK hl hr⟩
  · cases s
    · exact measurable_fst.comp_aemeasurable S.meas_walls
    · exact measurable_snd.comp_aemeasurable S.meas_walls
  · refine S.ae (S.front.mono fun ω h => ?_)
    rw [wall_left h, S.rayR e, r1]; rfl
  · refine S.ae (S.front.mono fun ω h => ?_)
    rw [wall_right h, S.rayL e, r1]; rfl
  · have h1 := S.lawR h
    rw [hd, w1, w2] at h1
    exact ⟨S.meas_end .left, (S.map_eq (S.meas_end .left) S.endL).trans h1.2⟩
  · have h1 := S.lawL h
    rw [hd, w3, w4] at h1
    exact ⟨S.meas_end .right, (S.map_eq (S.meas_end .right) S.endR).trans h1.2⟩
  · obtain ⟨Y, _, G, h1⟩ := S.givenR h h'
    rw [hd, w3, w4, w5] at h1
    exact S.cond_of (S.meas_end .left) (S.meas_end .right) S.endL S.endR h1 fun c μ h2 => second_left hk h2
  · obtain ⟨Y, _, G, h1⟩ := S.givenL h h'
    rw [hd, w1, w2, w5] at h1
    exact S.cond_of (S.meas_end .right) (S.meas_end .left) S.endR S.endL h1 fun c μ h2 => second_right hk h2

theorem ae_wall_proved {γ ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ s, ∃! w, IsWall c s w :=
  (walls γ ρ₁ ρ₂ hγ h₁ h₂).1.mono fun _ h s => h.exists_unique s

end MoT.S28C1
