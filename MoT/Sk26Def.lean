import MoT.SfcConeDef
import MoT.ForBase
import MoT.Anc13Def
import MoT.Pf.S24_N10
import MoT.Sk02xDef

/-!
# Section 26, words: the timed disk of an interval, gaps and their marks, the selected jump (owner: Sk26)

Text `paper/parts/39-transfer.tex`; `2 < k < 4`, `k = γ²`, `p = 4/k`.

**Coordinates.** A rooted disk is drawn in the half-plane with the root at `∞` (`pole`), as in `For.RDisk`, `Sec25Comp` and `diskAt γ 2 l`.
Two such charts differ by `z ↦ a z + t`. *Centred* means the median chart of 24.N10: half of the area is in `{Re < 0}`, half in `{Im < 1}`
( has the area centre at `0` and the root at `1` in the unit disk; the map replaces this centre by the medians). The unit disk, where
interval records live, is reached by `IGBlueprint.cayley`: `z ↦ (z - i)/(z + i)`, `∞ ↦ 1`.

**The component of an interval.** A component of 25.2 (and an open bead) with traversal interval `(a,b)` is, in the plane, the interior of
`η [a,b]`: every boundary point has a visit outside `(a,b)`. So `IsTimedDisk` is stated for the pair (field, curve) and the interval alone, and
serves the gaps of `ancFree` and the beads (gaps of `simMin`) at once. That it exists for them is `S26DA.n26_D` and `S26B.n26_B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26

open MoT.Sfc MoT.Lev
open MoT.S02C9 (Mk)

/-! ## Marks and gaps

Marks (path piece, lifetime) are `S02C9.Mk`; the exchange of colours `𝔰(x,y) = (y,x)` is `Sk02x.swapMark`. -/

/-- `(e, ζ)` of the interval `(a,b)`: `e(u) = z(a+u) - z(a)` for `u ≤ ζ = b - a`, constant afterwards. For a gap with label `v` this is
`Lev.gapMark ℓ z v` (`gapExc_eq_gapMark`). -/
def gapExc (z : ℝ≥0 → ℝ × ℝ) (a b : ℝ≥0) : Mk := (toC (piece z a b), b - a)

theorem gapExc_eq_gapMark (ℓ : ℝ≥0 → ℝ≥0) (z : ℝ≥0 → ℝ × ℝ) (v : ℝ≥0) : gapMark ℓ z v = gapExc z (invL ℓ v) (invR ℓ v) := rfl

/-- `(a,b)` is a gap of the ancestor-free set of `z` with **jumping colour** `j`; the returning colour is `j.opp`. -/
def IsJumpGap (z : ℝ≥0 → ℝ × ℝ) (j : Side) (a b : ℝ≥0) : Prop := IsGap (ancFree z) a b ∧ coord j (z a) < coord j (z b)

/-- The vector `(l,0)` for `j = L`, `(0,l)` for `j = R`. -/
def jumpVec (j : Side) (l : ℝ) : ℝ × ℝ := Sk02x.axPt (j.select true false) l

/-- `r(h) = max {u : e^j(u) = h}`, the time counted from the opening of the gap. -/
def lastAt (q : Mk) (j : Side) (h : ℝ) : ℝ≥0 := sSup {u | u ≤ q.2 ∧ coord j (q.1 u) = h}

/-- `τ`: the first time after `b` at which the coordinate `j` is below `c` (used with `c = Z^j_a + h`; an absolute time). -/
def firstBelow (z : ℝ≥0 → ℝ × ℝ) (j : Side) (b : ℝ≥0) (c : ℝ) : ℝ≥0 := sInf {t | b ≤ t ∧ coord j (z t) < c}

/-! ## The timed disk of an interval -/

/-- A field in `(ℍ; ∞)` and a curve in the closed half-plane, constant after its lifetime. A standard Borel space, no quotient. -/
abbrev TDisk : Type := HField × C(ℝ≥0, Sph)

/-- The disk without its curve, as a surface with one boundary mark. -/
def TDisk.disk (γ : ℝ) (q : TDisk) : For.RDisk γ := For.RDisk.mk γ q.1

/-- The same curve in the closed unit disk, with real time; the root is `1`. -/
def TDisk.curve (q : TDisk) (u : ℝ) : ℂ := cayley (q.2 u.toNNReal)

/-- The mirror `z ↦ -z̄`: it fixes the root and exchanges clockwise and counterclockwise. -/
def TDisk.flip (q : TDisk) : TDisk := (Anc.flip q.1, if H : Continuous (mirror ∘ q.2) then ⟨mirror ∘ q.2, H⟩ else q.2)

/-- `q` is **the timed disk of the interval `[a,b]`** of the curve `η` in the field `h`: `G` maps the half-plane conformally onto the
component `V = int η [a,b]`, continuously up to the boundary; `q.1` is the field in this chart and `q.2 u` the point of the closed half-plane
visited at the time `a + u`; the first point is the root `∞`; the chart is centred. At most one `q` (`S26DU.n26_D2`). -/
structure IsTimedDisk (γ : ℝ) (h : PlaneField) (η : Contour) (a b : ℝ) (q : TDisk) : Prop where
  lt : a < b
  chart : ∃ G : SphereMap, Extended G half (onSphere (win (η.interval a b))) ∧ q.1 = chg γ hWin (localCoord G) h ∧
    ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → G (q.2 u) = pt (η.η (a + u))
  start : q.2 0 = pole
  stop : ∀ u : ℝ≥0, b - a ≤ u → q.2 u = q.2 (b - a).toNNReal
  onto : q.2 '' {u : ℝ≥0 | (u : ℝ) ≤ b - a} = closure half
  last : q.2 (b - a).toNNReal ∈ frontier half
  /-- the area is finite, without mass on lines, and charges open sets -/
  area : Pf.S24_N10.IsHalfArea (qArea γ q.1)
  centred : Pf.S24_N10.IsBalanced (qArea γ q.1)
  /-- the clock is the area of the component -/
  occ : ∀ B ⊆ points hWin, MeasurableSet B → leb {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∈ pt '' B} = qArea γ q.1 B
  /-- the boundary is visited in time zero -/
  bdry : leb {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∉ half} = 0

/-- The boundary point of the rooted disk `g` of perimeter `l` at length `h` from the root, **clockwise for `j = L`, counterclockwise for
`j = R`**: the same rule as `For.Forest.onCircle`. -/
def sidePt (γ : ℝ) (g : HField) (j : Side) (l h : ℝ) : Sph := For.bdryPt γ g (j.select (l - h) h)

/-! ## The sample -/

/-- The path `Z_t`, `t ≥ 0`, of the future half at zero. -/
def futPath (γ : ℝ) (h : PlaneField) (η : Contour) (t : ℝ≥0) : ℝ × ℝ := lengthPair γ h η t

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The actual sample**: cone with curve, its path after time zero, and the local time `ℓ` of the ancestor-free set, given by the count
of gaps (the form of `Lev.item_1_13`; `ℓ` is unique up to null sets). No filtration is asked for, since `lengthPair` need only be almost
everywhere measurable. -/
structure Sample (γ σ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (ℓ : ℝ≥0 → Ω → ℝ≥0) : Prop where
  coupled : Coupled γ P h ξ
  pos : 0 < σ
  bm : IsPlanarBM σ (-Real.cos (π * γ ^ 2 / 4)) (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) P
  meas : ∀ t, AEMeasurable (ℓ t) P
  clock : ∀ᵐ x ∂P, IsClock (ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x)))) (path ℓ x)
  count : ∀ᵐ x ∂P, GapClock (2 / γ ^ 2) (ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x)))) (path ℓ x)

/-! ## The selected jump: the laws `ℚ_{m,δ}` -/

/-- The size of the jump of colour `j` at the label `v`. -/
def jumpSize (ℓ : ℝ≥0 → ℝ≥0) (z : ℝ≥0 → ℝ × ℝ) (j : Side) (v : ℝ≥0) : ℝ := coord j (sampledJump ℓ z v)

/-- The labels `v ≤ m` of the jumps of colour `j` which are larger than `δ`. -/
def selLabels (ℓ : ℝ≥0 → ℝ≥0) (z : ℝ≥0 → ℝ × ℝ) (j : Side) (δ : ℝ) (m : ℝ≥0) : Set ℝ≥0 :=
  {v | v ∈ gapLabels ℓ ∧ v ≤ m ∧ δ < jumpSize ℓ z j v}

/-- `E ∑_v l_v Φ(ω, v)` over the labels in `selLabels`: the text's "sum over all `L` jumps of size `l > δ` up to clock label `m`,
weighting by `l`". -/
def selInt (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (j : Side) (δ : ℝ) (m : ℝ≥0) (Φ : Ω × ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' v : selLabels (path ℓ ω) (path Z ω) j δ m, ENNReal.ofReal (jumpSize (path ℓ ω) (path Z ω) j v) * Φ (ω, v) ∂P

/-- `N` is the probability `ℚ_{m,δ}` on pairs (sample, label of the selected jump). -/
structure IsSelected (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (j : Side) (δ : ℝ) (m : ℝ≥0) (N : Measure (Ω × ℝ≥0)) :
    Prop where
  prob : IsProbabilityMeasure N
  /-- almost surely the second component is the label of a jump of colour `j`, size above `δ`, label at most `m` -/
  mem : ∀ᵐ q ∂N, q.2 ∈ selLabels (path ℓ q.1) (path Z q.1) j δ m
  int : ∀ Φ : Ω × ℝ≥0 → ℝ≥0∞, Measurable Φ → (∫⁻ q, Φ q ∂N) * selInt P ℓ Z j δ m 1 = selInt P ℓ Z j δ m Φ

/-- The integral of `Φ(l, e, ζ)` in the limit law of 24.2, for jumps of colour `j` above `δ`: `l` has the density `(p-1) δ^{p-1} l^{-p}` on
`(δ,∞)`, and given `l` the piece is the excursion of the quadrant from the vertex to the point `l` of the axis `j`. -/
def limInt (σ ρ : ℝ) (j : Side) (δ : ℝ) (Φ : ℝ × Mk → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ l in Ioi δ, ENNReal.ofReal ((expo ρ - 1) * δ ^ (expo ρ - 1) * l ^ (-expo ρ)) * ∫⁻ q, Φ (l, q) ∂coneExc σ ρ (jumpVec j l)

end MoT.Sk26
