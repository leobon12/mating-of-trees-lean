import MoT.S27UBE
import MoT.S27UBF
import MoT.S27UBH
import MoT.S27GDBDef
import MoT.S26DU

/-! # Definitions and lemmas for `S27UBI` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.Srf MoT.Sfc MoT.Sk26 MoT.Lev MoT.Sk27 MoT.For

variable {γ : ℝ}

/-- The data of a sample. -/
def sdat (γ : ℝ) (κ : ℝ≥0) (h : PlaneField) (η : Contour) (l : ℝ≥0 → ℝ≥0) : Dat := Rd γ (halfPair γ κ h η l, fillings γ κ h η l)

/-- The disks of the gaps read from the marks. -/
theorem sdat_eq {κ : ℝ≥0} (hκ : 0 < κ) {Ψ : S02C9.Mk → TDisk} {h : PlaneField} {η : Contour} {l : ℝ≥0 → ℝ≥0}
    (hc : IsClock (ancFree (futPath γ h η)) l)
    (hΨ : ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ h η)) a b → IsTimedDisk γ h η a b (Ψ (gapExc (futPath γ h η) a b))) :
    Th γ Ψ (futPath γ h η) (slow κ l) = sdat γ κ h η l := by
  have hs := slow_isClock hκ hc
  refine Prod.ext (funext fun n => rfl) ?_
  show Rm γ _ = Rm γ (markMeasure _ _)
  congr 1
  refine congrArg Measure.sum (funext fun v => ?_)
  have h1 := hΨ _ _ (S32LM.gap_of_label hs Pf.S02_C4.zero_mem_ancFree v.2)
  have h2 : IsTimedDisk γ h η (invL (slow κ l) v) (invR (slow κ l) v) (gapDisk γ h η (slow κ l) v) := Classical.epsilon_spec ⟨_, h1⟩
  exact congrArg (fun q => Measure.dirac ((v : ℝ≥0), q)) (S26DU.n26_D2 γ h η _ _ _ _ h1 h2)

/-- Almost every sample is a `Cut`, for one function `g`. -/
theorem ae_cut (hγ : γ ∈ Ioo (√2) 2) {κ : ℝ≥0} (hκ : 0 < κ) : ∃ g : DBead γ 1 × ℝ → ℝ × ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0},
      Sample γ σ P h ξ ℓ → ∀ᵐ x ∂P, Cut γ g (h x) (quantumCurve γ (h x) (ξ x)) (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)))
        (slow κ (path ℓ x)) := by
  obtain ⟨g, hg⟩ := exists_good hγ
  obtain ⟨σ₀, hσ₀, hρ, hbm⟩ := S27GD.exists_bm hγ
  refine ⟨g, fun {Ω _ P h ξ σ ℓ} hS => ?_⟩
  have := hS.coupled.prob
  filter_upwards [hg P h ξ hS.coupled, hS.clock, ae_null hσ₀ hρ (hbm P h ξ hS.coupled).2] with x k1 k2 k3
  exact ⟨k1, slow_isClock hκ k2, k3⟩

/-- **The data determine the path.** -/
theorem determined (hthin : 2 < γ ^ 2) {g : DBead γ 1 × ℝ → ℝ × ℝ} {κ : ℝ≥0} {h h₁ : PlaneField} {c c₁ : Contour} {l l₁ : ℝ≥0 → ℝ≥0}
    (S : Cut γ g h c (lengthPair γ h c) (slow κ l)) (S₁ : Cut γ g h₁ c₁ (lengthPair γ h₁ c₁) (slow κ l₁))
    (H : sdat γ κ h c l = sdat γ κ h₁ c₁ l₁) : futPath γ h c = futPath γ h₁ c₁ := by
  obtain ⟨H1, H2⟩ := Prod.ext_iff.1 H
  have hp := retained_of_dense S.clock S₁.clock S.good.cont S₁.good.cont (TopologicalSpace.denseRange_denseSeq ℝ≥0) fun n => congrFun H1 n
  exact funext fun t => S.same hthin S₁ hp (fun k => W_ext (S.finite k) fun q => congrFun H2 (k, q)) t

end MoT.S27UB
