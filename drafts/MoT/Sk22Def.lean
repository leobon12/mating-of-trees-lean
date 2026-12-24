import MoT.Sec22G8Def
import MoT.SfcItems
import MoT.LevDrift

/-!
# Words for the open pieces of Section 22 (writer Sk22)

`k = γ²`, `K = 16/k`. Text `29-records.tex`, `30-gap.tex`, `31-comparison.tex`; report docs/reading/sections-21-22.md.
Words of others used here: `lengthPair`, `quantumCurve`, `Coupled`, `IsHalf` (Sfc), `thickField`, `bankLen`, `qArea`, `chg` (Srf), `expo`, `simMin`,
`condPosLaw`, `lastVisit` (Lev), `Stage`, `Drive`, `stageLaw` (IGBlueprint), `fwdHull`, `swallowTime` (QuantumZipper), `ExtChart` (Sec22G8Def).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate
open IGBlueprint MoT.Sfc

namespace MoT.Sk22

/-- `b_i(t) = -inf_{[0,t]} z^i`, the running depth of the coordinate `i` (29-records, first lines). -/
def runDepth (z : ℝ → ℝ × ℝ) (i : Side) (t : ℝ) : ℝ := -sInf ((fun s => coord i (z s)) '' Icc 0 t)

/-- The same for a path on `[0,∞)`: the event `E_δ(t) = {b_L(t), b_R(t) ≤ δ}`, "both coordinates stay above `-δ` up to `t`". -/
def shallow (δ : ℝ) (t : ℝ≥0) : Set (ℝ≥0 → ℝ × ℝ) := {z | ∀ s ≤ t, -δ ≤ (z s).1 ∧ -δ ≤ (z s).2}

/-- `x_{δ,i}`: the distance from `0` of the point of the bank `i` at quantum length `δ`. (`0` if the whole bank is shorter: a null set for thick wedges.) -/
def bankDist (γ : ℝ) (h : HField) (i : Side) (δ : ℝ) : ℝ := sInf {x | 0 < x ∧ ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 x)}

/-- `D_t = g_t(x) - g_t(-x)`, the gap of the two real marks `±x`, for the driver `W`. -/
def gapSpan (W : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (QuantumZipper.fwdMap W t (x : ℂ)).re - (QuantumZipper.fwdMap W t ((-x : ℝ) : ℂ)).re

/-- The two real marks `±x` are not yet swallowed at capacity time `t`. For `K ≥ 8` this is the same as "not yet visited". -/
def alive (W : ℝ → ℝ) (t x : ℝ) : Prop :=
  ENNReal.ofReal t < QuantumZipper.swallowTime W (x : ℂ) ∧ ENNReal.ofReal t < QuantumZipper.swallowTime W ((-x : ℝ) : ℂ)

/-- The capacity time at which the chord has filled the quantum area `u`. -/
def chordTime (γ : ℝ) (h : HField) (X : Drive) (u : ℝ) : ℝ≥0 := sInf {s : ℝ≥0 | ENNReal.ofReal u ≤ qArea γ h (X.hull s)}

/-- `η̂([0,u])` in the open half-plane: the hull of the chord at the quantum time `u`. -/
def quantumHull (γ : ℝ) (h : HField) (X : Drive) (u : ℝ) : Set ℂ := X.hull (chordTime γ h X u)

/-- **Support interval** `[α, β]` of a map `g` of `ℍ \ A`: by reflection `g` is a conformal map of the complement of the doubled hull onto the
complement of `[α, β]`. For a mapping-out function `S22_G1h.hull_exterior` gives it. At most one, `IsSupport.unique` in `Sk22Test`. -/
def IsSupport (A : Set ℂ) (g : ℂ → ℂ) (α β : ℝ) : Prop :=
  α ≤ β ∧ ∃ G : ℂ → ℂ, EqOn G g (QuantumZipper.H \ A) ∧ DifferentiableOn ℂ G (closure A ∪ conj '' closure A)ᶜ ∧
    BijOn G (closure A ∪ conj '' closure A)ᶜ (((↑) : ℝ → ℂ) '' Icc α β)ᶜ ∧
    ∀ z ∈ (closure A ∪ conj '' closure A)ᶜ, G (conj z) = conj (G z)

/-- **The future half at time zero for `k ≤ 2`** in the first-hit chart: `h₀ x` the field, `X x` the chord in capacity time (driver and trace). The chord
is ordinary chordal `SLE_K`, independent of the field. -/
structure HalfChord (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (h₀ : Ω → HField) (X : Ω → Stage) : Prop where
  field : HasLawOn P h₀ (thickField γ (2 - γ ^ 2 / 2))
  chord : HasLawOn P X (stageLaw (kappa' γ) .bare)
  indep : IndepFun h₀ X P
  half : ∀ᵐ x ∂P, ∃ l, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right
    fun n => if n = 0 then some (l, (h₀ x, fun _ => (X x).path)) else none

/-- **The field `h₁ = h_*` of the future at quantum time one**, in its first-hit chart. `Z` is the pair of lengths. In the notation of the text
`z ↦ a * centered s z` is `g = a(φ - U)`, `s` the capacity time of the quantum time one. -/
structure FutureChart (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h₀ : Ω → HField) (X : Ω → Stage) (Z : Ω → ℝ → ℝ × ℝ)
    (h₁ : Ω → HField) : Prop where
  field : HasLawOn P h₁ (thickField γ (2 - γ ^ 2 / 2))
  past : IndepFun h₁ (fun x (u : Icc (0 : ℝ) 1) => Z x u) P
  chart : ∀ᵐ x ∂P, let A := quantumHull γ (h₀ x) (X x).toDrive 1
    let φ := (X x).toDrive.centered (chordTime γ (h₀ x) (X x).toDrive 1)
    ∃ a α β : ℝ, 0 < a ∧ α ≤ 0 ∧ 0 ≤ β ∧ IsSupport A φ α β ∧
      restrictField (win (QuantumZipper.H \ A)) (h₀ x) = chg γ (win (QuantumZipper.H \ A)) (fun z => a * φ z) (h₁ x) ∧
      bankLen γ (h₁ x) .left (Ioc 0 (a * -α)) = ENNReal.ofReal (coord .left (Z x 1) + runDepth (Z x) .left 1) ∧
      bankLen γ (h₁ x) .right (Ioc 0 (a * β)) = ENNReal.ofReal (coord .right (Z x 1) + runDepth (Z x) .right 1)

end MoT.Sk22
