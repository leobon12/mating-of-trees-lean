import MoT.LevRecord

/-!
# Words for 24.recPot and 24.tagLaw: the record potential and the law `ℙ°`

`ℓ` is the local time of the simultaneous running minima (`simMin`), `Z` the pair. A point of the sample space of the record
potential is a pair `q = (ω, T)`. The reversed path is `MoT.Lev.backPath σ ρ (path Z q.1) q.2`; its density is `MoT.Lev.potDens`.
The same measure used through its integrals is `MoT.Lev.potInt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Sec24Rec

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The record potential `𝔘(dω, dT) = P(dω) dℓ_*(ω, dT)`: the image of `P ⊗ dv` under `(ω, v) ↦ (ω, T_v(ω))`.
It means this only when that map is measurable for almost every `(ω, v)`, as for a local time; otherwise the image is junk. -/
def recPot (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) : Measure (Ω × ℝ≥0) :=
  (P.prod leb).map fun q => (q.1, invR (path ℓ q.1) q.2)

/-- `X = -Z¹_T`, the length of the left bank of the prefix. -/
def bankX (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : Ω × ℝ≥0) : ℝ := -(Z q.2 q.1).1

/-- `Y = -Z²_T`, the length of the right bank of the prefix. -/
def bankY (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : Ω × ℝ≥0) : ℝ := -(Z q.2 q.1).2

/-- The weight `e^{-X} Y`; zero where `Y ≤ 0`, which `𝔘` does not see. -/
def tagWeight (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : Ω × ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-bankX Z q) * bankY Z q)

/-- `e^{-X} Y 𝔘`, not normalized. -/
def tagPot (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) : Measure (Ω × ℝ≥0) :=
  (recPot P ℓ).withDensity (tagWeight Z)

/-- `ℙ°`: `e^{-X} Y 𝔘` divided by its total mass. (Zero if that mass is `0` or `∞`; 24.N4 says it is neither.) -/
def tagLaw (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) : Measure (Ω × ℝ≥0) :=
  (tagPot P ℓ Z univ)⁻¹ • tagPot P ℓ Z

/-- The event `Y > R`. -/
def longBank (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ) : Set (Ω × ℝ≥0) := {q | R < bankY Z q}

/-- `ℙ°( · | Y > R)`. -/
def tagLawLong (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ) : Measure (Ω × ℝ≥0) :=
  ProbabilityTheory.cond (tagLaw P ℓ Z) (longBank Z R)

/-! ## The scaled variables at scale `R` -/

/-- `l_R = Y / R`. -/
def lScaled (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ≥0) (q : Ω × ℝ≥0) : ℝ := bankY Z q / R

/-- `T'_R = T / R²`. -/
def timeScaled (R : ℝ≥0) (q : Ω × ℝ≥0) : ℝ≥0 := q.2 / R ^ 2

/-- `E'_R(u) = E(R² u) / R`. -/
def pathScaled (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ≥0) (q : Ω × ℝ≥0) (u : ℝ≥0) : ℂ :=
  backPath σ ρ (path Z q.1) q.2 (R ^ 2 * u) / (R : ℝ)

/-- `∬ g(x,y) e^{-x} y 1{y > R} U(A(x,y)) dx dy` over the quadrant: the weight of `ℙ°( · ; Y > R)` in the two bank totals, up to the
constant of the end density. -/
def endInt (σ ρ R : ℝ) (g : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q in quadrant, tilt R (-q) * ENNReal.ofReal (potDens (expo ρ) (whiten σ ρ q)) * g q

end MoT.Sec24Rec
