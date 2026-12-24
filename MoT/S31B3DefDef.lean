import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.Sk31Def

/-! # Definitions and lemmas for `S31B3Def` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

open MoT.Zip

/-- `U` is an exterior bead of side `e` with sweep `b`. -/
def Bead (x : HField × Curve) (e : Side) (U : Set ℂ) (b : Sweep) : Prop := IsBubble (capOf x.2) e U b ∧ b.op ≠ ⊥

/-- `ψ` is the identification of the closed exterior bead `U'` of `x'` with the disk `U` of `x` of the same rooted disk: it agrees with the map `q` of the
middle, is conformal inside, carries the field, and a free real point does not go into the remaining domain. -/
structure Paired (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) (q : ℂ → ℂ) (e : Side) (U' U : Set ℂ) (ψ : ℂ → ℂ) : Prop where
  bub : ∃ b, IsBubble (capOf x.2) e U b
  time : closeNat γ x U = u + closeNat γ x' U'
  cont : ContinuousOn ψ (closure U')
  agree : ∀ z ∈ closure U', z ∈ closure (Sk31.midOpen x'.2) → ψ z = q z
  diff : DifferentiableOn ℂ ψ U'
  bij : BijOn ψ U' U
  field : restrictField (win U') x'.1 = chg γ (win U') ψ x.1
  real : ∀ t : ℝ, (t : ℂ) ∈ closure U' → (t : ℂ) ∉ range (capOf x'.2).η → ψ t ∉ Sk31.remains γ x u

end MoT.S31B3
