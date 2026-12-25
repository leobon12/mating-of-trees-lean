import MoT.Sk15Def
import MoT.Anc11Def
import MoT.SrfLaws
import MoT.S03F1Def

/-!
# Definitions for 14.1 to 14.4: the counting measure of the real contacts
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- `c = γ/2 - w/γ`. -/
def cExp (γ w : ℝ) : ℝ := γ / 2 - w / γ
/-- `a = 2c/γ`. -/
def aExp (γ w : ℝ) : ℝ := 1 - 2 * w / γ ^ 2
/-- `d = cQ - c²`. -/
def dExp (γ w : ℝ) : ℝ := cExp γ w * (2 / γ + γ / 2) - cExp γ w ^ 2
/-- `q = 1 - d`. -/
def qExp (γ w : ℝ) : ℝ := 1 - dExp γ w

/-- `K_L = n_w(L > 1)`, the bank constant of `eq:tails`. -/
def bankK (γ w : ℝ) : ℝ := (beadMeasure γ (cExp γ w) {h | 1 < bankTotal γ h .left}).toReal

/-- `E`: the real contacts of the chord in `(0,∞)`. -/
def contacts (a : Stage) : Set ℝ := {x | 0 < x ∧ ∃ t : ℝ≥0, a.η t = (x : ℂ)}

/-- `(l,r)` is a gap of `E` on the positive ray. -/
def RealGap (E : Set ℝ) (l r : ℝ) : Prop :=
  0 ≤ l ∧ l < r ∧ (l = 0 ∨ l ∈ E) ∧ r ∈ E ∧ Disjoint (Ioo l r) E

/-- The normalized count of `eq:realcount` at level `ε`: a mass at the left end of each gap with `ν_h > ε`. -/
def countMeas (γ w : ℝ) (E : Set ℝ) (h : HField) (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (ε ^ aExp γ w / bankK γ w) •
    Measure.sum (fun g : {g : ℝ × ℝ // RealGap E g.1 g.2 ∧ ENNReal.ofReal ε < qLen γ h (Ioo g.1 g.2)} =>
      Measure.dirac g.1.1)

/-- `m` is the limit of the counts on the open set `J`: vague convergence, the counts finite on compact sets. -/
structure IsCountLimit (γ w : ℝ) (J E : Set ℝ) (h : HField) (m : Measure ℝ) : Prop where
  supp : m Jᶜ = 0
  fin : ∀ K, IsCompact K → K ⊆ J → m K < ⊤ ∧ ∀ ε : ℝ, 0 < ε → countMeas γ w E h ε K < ⊤
  lim : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ J →
    Tendsto (fun ε => ∫ x, φ x ∂countMeas γ w E h ε) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂m))

/-- `m_h` on `J`; zero where the limit does not exist. -/
def mLim (γ w : ℝ) (J E : Set ℝ) (h : HField) : Measure ℝ :=
  if H : ∃ m, IsCountLimit γ w J E h m then H.choose else 0

/-- `G_R`: the free field on `ℍ` pinned on the semicircle of radius `R`. -/
def fieldR (R : ℝ) : Measure HField :=
  gaussField hWin (S03F1.pinKer S03F1.kerH (QuantumZipper.foldedCircle 0 R))

/-- `∫ φ dΛ_E = R^{-c²} E ∫ φ dm_{G_R}`, `eq:conformalmean`. -/
def lam (γ w : ℝ) (J E : Set ℝ) (R : ℝ) (φ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ (-(cExp γ w ^ 2))) * ∫⁻ h, ∫⁻ x, φ x ∂mLim γ w J E h ∂fieldR R

/-- The local count limit exists on `J` with the almost sure properties used by the text. -/
structure CountGood (γ w : ℝ) (J E : Set ℝ) (R : ℝ) : Prop where
  meas : AEMeasurable (mLim γ w J E) (fieldR R)
  ae : ∀ᵐ h ∂fieldR R, IsCountLimit γ w J E h (mLim γ w J E h) ∧ (∀ s, mLim γ w J E h {s} = 0) ∧ mLim γ w J E h Eᶜ = 0
  mean : ∀ K, IsCompact K → K ⊆ J → ∫⁻ h, mLim γ w J E h K ∂fieldR R < ⊤

end MoT.N14
