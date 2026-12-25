import MoT.Num.N23_ZipDef
import MoT.S10Cl
import MoT.S11C3O
import MoT.S03S2A
import QuantumZipper.Proofs.Thm18.R18Arc
import QuantumZipper.Proofs.Thm18.RTMeas2Wedge
import QuantumZipper.Proofs.Zipper.F2Unscaled

/-! # The quantum zipper `n23_zip`: what the pieces share

The proof transports the invariance of the law of the whole field under unzipping by quantum length
(`QuantumZipper.LocLen.E6StmtArc`) to the setting of `n23_zip`. Everything lives on one probability
space, `cutLaw γ 2 2` itself: the field `x.1` and the chord `x.2`. From `x.1` one reads a field `Y x.1`
in the normalization of the library, which is `x.1` seen at the scale `b x.1`; from `x.2` one reads its
driving function, rescaled by the same `b`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open QuantumZipper (FieldSample evalReg coordChange fwdMapInv Qc scaleParam canonical avgReg TestFun pairRaw
  lawData IsQuantumWedge)
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

/-- The measure with density `f`. -/
def dens (f : ℂ → ℝ) : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (f z)

/-- What is needed of the field `Y h` in the normalization of the library and of the scale `b h` at which
the field `h` of weight `4` has to be read to give it. -/
structure Dictionary (γ : ℝ) (Y : HField → FieldSample) (b : HField → ℝ) : Prop where
  prob : IsProbabilityMeasure (thickField γ 4)
  measY : Measurable Y
  measb : Measurable b
  pos : ∀ h, 0 < b h
  zero : ∀ h, Y h 0 = 0
  wedge : IsQuantumWedge γ (γ - 2 / γ) Y (thickField γ 4)
  scale : ∀ᵐ h ∂thickField γ 4, b h = scaleParam γ (MoT.S10.smp h)
  /-- the circle averages, hence everything near the boundary (lengths) -/
  reg : ∀ᵐ h ∂thickField γ 4, avgReg (Y h) = avgReg (canonical γ (MoT.S10.smp h))
  /-- the interior values -/
  interior : ∀ᵐ h ∂thickField γ 4, ∀ φ : Test hWin, (∀ z, 0 ≤ φ z) →
    evalReg (Y h) (dens φ) = chg γ hWin (mulChart (b h)) h φ ∧ Y h (dens φ) = chg γ hWin (mulChart (b h)) h φ

/-- What is needed of the chord: a measurable driving function `V`, which under the law of the chord is
`γ` times a Brownian motion, and a measurable map `Φ` from driving functions back to chords, which sends
the shifted and rescaled driving function to the rescaled continuation of the chord. -/
structure CurveSide (γ : ℝ) (V : Curve → ℝ≥0 → ℝ) (Φ : (ℝ≥0 → ℝ) → Curve) : Prop where
  measV : Measurable V
  contV : ∀ c, Continuous (V c)
  measPhi : Measurable Φ
  brown : IsBrownianReal (fun t c => V c t / γ) (adjLaw (γ ^ 2) 0 0)
  drives : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, Drives (capOf c) c ∧ (capOf c).W = V c
  future : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, ∀ t : ℝ≥0, ∀ r : ℝ, 0 < r →
    Φ (fun u => (V c (t + (r ^ 2).toNNReal * u) - V c t) / r) =
      ((capOf c).liftedFuture t).map (atInfinity (mulChart (r : ℂ)⁻¹))

/-! ## The objects on the space of pairs -/

variable (γ s : ℝ) (Y : HField → FieldSample) (b : HField → ℝ) (V : Curve → ℝ≥0 → ℝ)

/-- The driving function of the chord, seen at the scale `b x.1`. -/
def zW (x : HField × Curve) : ℝ → ℝ := fun r => V x.2 ((b x.1 ^ 2).toNNReal * r.toNNReal) / b x.1

/-- The capacity time, for the pair read at that scale, at which the library length reaches `s / cL γ`
(the length of the text is `cL γ` times the library length). -/
def ztau (x : HField × Curve) : ℝ :=
  QuantumZipper.LocLen.lenTimeArc γ (s / MoT.S10.cL γ) (Y x.1, zW b V x)

/-- The same time for the pair `x` itself. -/
def zTime (x : HField × Curve) : ℝ≥0 := (b x.1 ^ 2 * ztau γ s Y b V x).toNNReal

/-- The unzipped field at that time. -/
def zU (x : HField × Curve) : FieldSample :=
  coordChange (Y x.1) (fwdMapInv (zW b V x) (ztau γ s Y b V x)) (Qc γ)

end MoT.N23.Zip
