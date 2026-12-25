import MoT.ZipDisk
import MoT.S03F1Def
import MoT.SrfLaws
import MoT.SrfMeas
import MoT.S29N0

/-!
# Proposition 30.1 (proof.tex 16290-16303, label `p:capacpalm`; proof 16304-16426)

Printed statement (16290-16303): the measure on field and continuation pairs
  `E ∫_0^1 e^{-c C_t} δ_{(J_t, η_t)} m_H(dt)`                         (eq:palmordinary)
is finite and nonzero. In its probability normalization the continuation has the ordinary chordal
law, independent of a field of law `G_σ + b log|z| + c K_σ(z,0)`      (eq:starfield).

Objects: `k = γ²`, `K = 16/k` (86); `2 < k < 4`, `p = 4/k`, `q = p/2`, `b = γ/2`, `c = 2/γ` (15714-15718);
`σ` a fixed smooth probability density with support in `B(10i, 1/4)`, `H = G_σ + b log|z|`, `G_σ` the free
field pinned at `σ`, independent of the ordinary chordal `SLE_K` `η` (16033-16040, 15723); `K_σ` (1149-1150);
`m_H` the count of disconnected disks by quantum area (eq:areaclock, 15904-15939), for this `H` by 16049-16063;
`H_t = g_t^* H`, `η_t` the continuation (16065-16072, 15727-15731); `C_t = (H_t - b log|z|, σ)`,
`J_t = H_t - C_t` (16267-16271).

The first part of the file has the words of the statement. The second part has the words of the proof: `chord`, the law of the ordinary chord; `tip`, its
tip at a capacity time; `theta`, the shifted pair `θ_t x = (J_t, η_t)`; `addF`, a function added to the field of a pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT MoT.S03F1

/-- `q = p/2 = 2/k` (15716). -/
def qN (γ : ℝ) : ℝ := MoT.Zip.pIdx γ / 2
/-- `b = γ/2` (15717). -/
def bN (γ : ℝ) : ℝ := γ / 2
/-- `c = 2/γ` (15717). -/
def cN (γ : ℝ) : ℝ := 2 / γ

/-- `σ`: a fixed smooth probability density with support in `B(10i, 1/4)` (16034-16035). -/
structure IsSigma (ρ : ℂ → ℝ) : Prop where
  smooth : IGBlueprint.smooth ρ
  nonneg : ∀ z, 0 ≤ ρ z
  mass : ∫ z, ρ z = 1
  supp : tsupport ρ ⊆ Metric.ball (10 * Complex.I) (1 / 4)

/-- The pin `σ(dz) = ρ(z) dz`. -/
def pinOf (ρ : ℂ → ℝ) : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (ρ z)

/-- `G_σ`: the free field on `ℍ` pinned at `σ` (1128-1133, 1149-1150, 16039). -/
def pinnedField (ρ : ℂ → ℝ) : Measure HField := gaussField hWin (pinKer kerH (pinOf ρ))

/-- The law of `H = G_σ + b log|z|` (eq:capacH, 16036-16037). -/
def lawH (γ : ℝ) (ρ : ℂ → ℝ) : Measure HField :=
  (pinnedField ρ).map fun g => g + regular hWin fun z => bN γ * Real.log ‖z‖

/-- The law (eq:starfield) of `G_σ + b log|z| + c K_σ(z, 0)` (16300-16302). -/
def starLaw (γ : ℝ) (ρ : ℂ → ℝ) : Measure HField :=
  (pinnedField ρ).map fun g =>
    g + regular hWin fun z => bN γ * Real.log ‖z‖ + cN γ * pinKer kerH (pinOf ρ) z 0

/-- `(H, η)`: `η` ordinary chordal `SLE_K` from `0` to `∞`, independent of `H` (16039-16040, 15723). -/
def pairLaw (γ : ℝ) (ρ : ℂ → ℝ) : Measure (HField × Curve) :=
  (lawH γ ρ).prod (adjLaw (MoT.Zip.ctr γ) 0 0)

/-- The complementary components `B` of the whole chord disconnected by capacity time `t`
(`d_B ≤ t`) with quantum area `|B|_H > ε` (15906-15910, 15932). -/
def bigDisks (γ : ℝ) (x : HField × Curve) (t : ℝ≥0) (ε : ℝ) : Set (Set ℂ) :=
  {U | IsComp (IGBlueprint.H \ range (MoT.Zip.capOf x.2).η) U ∧
    MoT.Zip.closeCap (MoT.Zip.capOf x.2) U ≤ t ∧ ENNReal.ofReal ε < MoT.qArea γ x.1 U}

/-- `ε^q / (2 C_A) · #{B : d_B ≤ t, |B|_H > ε}` (eq:areaclock, 15930-15933). -/
def areaCountApp (γ CA : ℝ) (x : HField × Curve) (t : ℝ≥0) (ε : ℝ) : ℝ :=
  ε ^ qN γ / (2 * CA) * ((bigDisks γ x t ε).ncard : ℝ)

/-- `m` is the area clock of `x`: `m[0,t]` is finite, the counts are finite, and `m[0,t]` is the limit
of the normalized counts, locally uniformly in `t` (eq:areaclock; for this `H`, 16058-16061). -/
structure IsAreaClock (γ CA : ℝ) (x : HField × Curve) (m : Measure ℝ≥0) : Prop where
  fin : ∀ t, m (Iic t) < ⊤
  cnt : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → (bigDisks γ x t ε).Finite
  lim : TendstoLocallyUniformly (fun ε t => areaCountApp γ CA x t ε) (fun t => (m (Iic t)).toReal) (𝓝[>] 0)

/-- `m_H(dt)` in capacity time; zero where the limit does not exist. -/
def areaClock (γ CA : ℝ) (x : HField × Curve) : Measure ℝ≥0 :=
  if h : ∃ m, IsAreaClock γ CA x m then h.choose else 0

/-- `C_t = (H_t - b log|z|, σ)` with `H_t = g_t^* H` (16269). -/
def capC (γ : ℝ) (ρ : ℂ → ℝ) (x : HField × Curve) (t : ℝ≥0) : ℝ :=
  (MoT.Zip.cutAt γ x t).1 (asTest hWin ρ) - bN γ * ∫ z, Real.log ‖z‖ * ρ z

/-- `J_t = H_t - C_t` (16270). -/
def capJ (γ : ℝ) (ρ : ℂ → ℝ) (x : HField × Curve) (t : ℝ≥0) : HField :=
  IGBlueprint.shift (MoT.Zip.cutAt γ x t).1 (-capC γ ρ x t)

/-- `∫_0^1 e^{-c C_t} F(J_t, η_t) m_H(dt)` for one pair `x = (H, η)`. -/
def palmInner (γ CA : ℝ) (ρ : ℂ → ℝ) (F : HField × Curve → ℝ≥0∞) (x : HField × Curve) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ≥0) 1, ENNReal.ofReal (Real.exp (-(cN γ * capC γ ρ x t))) *
    F (capJ γ ρ x t, (MoT.Zip.cutAt γ x t).2) ∂areaClock γ CA x

/-- (eq:palmordinary) tested with `F`. -/
def palm (γ CA : ℝ) (ρ : ℂ → ℝ) (F : HField × Curve → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, palmInner γ CA ρ F x ∂pairLaw γ ρ

/-! ## Words for the proof -/

open MoT.S03F1

/-- The ordinary chord `SLE_K`. -/
abbrev chord (γ : ℝ) : Measure Curve := adjLaw (Zip.ctr γ) 0 0

/-- The tip of the chord at capacity time `t`. -/
def tip (c : Curve) (t : ℝ≥0) : ℂ := (Zip.capOf c).η t

/-- The shifted pair `θ_t x = (J_t, η_t)`. -/
def theta (γ : ℝ) (ρ : ℂ → ℝ) (t : ℝ≥0) (x : HField × Curve) : HField × Curve := (capJ γ ρ x t, (Zip.cutAt γ x t).2)

/-- `H + φ` on pairs. -/
def addF (x : HField × Curve) (φ : ℂ → ℝ) : HField × Curve := (x.1 + regular hWin φ, x.2)

end MoT.N30
