import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.LevConeDef
import MoT.Anc4Def
import MoT.ForCut
import MoT.SfcTree

/-!
# Numbers 25.1 and 25.2 of the text (Lemma `l:criticalchord`, Proposition `p:flats`), the statement which 31.B1 uses

** No Lean form of either existed; nothing in
Lean connected the critical chord with the space-filling curve. It is written here, and only here, for the actual future half at a fixed time
`a`, in the words of 27.3 (`Welding`, `forestsOf`). When the other half has its own statements, this file is to be replaced by a proof from
them. Everything else of the prefix `S31B1` is proved.

*Where the clauses are in the text.* Let `z = Z(a + ·) - Z(a)`, `F = ancFree z`, `T` the right inverse of the rescaled local time of `F`.
* the chord is a function of the half, its chain has the law of the middle: 25.1 (`38-flats.tex` 15 to 98);
* the contour of the chord is `v ↦ η(a + T_v)`, `X^s_v = z^s(T_v)`, the disks are the filled components of the gaps of `F`: 25.2 and the proof
  of 27.3 (`40-forest.tex` 660 to 690);
* the beads are the gaps of `simMin z`, their banks have the lengths of the increments of `z`: 22.C1 (`S22C1.c22_1`, `S22C1.c22_1_pinch`), repeated here for
  the chain with the chords.
A bead of the half depends on the time `a` only through its *absolute* interval of times, since it is the component of the open half filled in
this interval; so does the disk of a gap. This is why `block`, `emb`, `mark` are functions of the absolute interval alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.For MoT.Sfc MoT.Lev

variable {γ : ℝ}

/-- The increments of the pair of lengths after the time `a`. -/
def incr (Z : ℝ → ℝ × ℝ) (a : ℝ) (u : ℝ≥0) : ℝ × ℝ := Z (a + u) - Z a

/-- The coordinate in the bead `k` of the common contour point of time `v`. -/
def spot (γ : ℝ) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos) (k : ℕ) (v : ℝ≥0) : Sph :=
  (φ .left (contourPt γ bare (F .left) v)).2.1 k

/-- The bead `k` of the chain `m` is the bead of the gap `(g, d)` of the records of `z`; the contour is at time `v` at the time `T v` of `z`. -/
structure BeadOf (γ : ℝ) (z : ℝ≥0 → ℝ × ℝ) (T : ℝ≥0 → ℝ≥0) (m : RawChain (Dec hWin 1)) (φ : Side → Pos → Pos) (k : ℕ) (g d : ℝ≥0) : Prop where
  gap : IsGap (simMin z) g d
  start : ∀ s, Anc.prefixLen γ (forget m) s k = ENNReal.ofReal (-coord s (z g))
  stop : ∀ s, Anc.endLen γ (forget m) s k = ENNReal.ofReal (-coord s (z d))
  before : ∀ v, T v ≤ g → spot γ (forestsOf γ m) φ k v = pt 0
  after : ∀ v, d ≤ T v → spot γ (forestsOf γ m) φ k v = pole

/-- What 25.1, 25.2 and 27.3 say about the chain `m` of the future half at the time `a` with its critical chords, directed outwards. `ℓ` is a
local time of the ancestor-free set of `z`, and `T v = invR ℓ (κ v)`. -/
structure CritHalf (γ : ℝ) (κ : ℝ≥0) (h : PlaneField) (η : ℝ → ℂ) (a : ℝ) (z : ℝ≥0 → ℝ × ℝ) (ℓ : ℝ≥0 → ℝ≥0) (block : ℝ → ℝ → Dec hWin 1)
    (emb : ℝ → ℝ → ℂ → ℂ) (mark : Side → ℝ → ℝ → RDisk γ) (m : RawChain (Dec hWin 1)) : Prop where
  good : ∀ s, (forestsOf γ m s).Good
  /-- `X^s_v = z^s(T_v)` -/
  path : ∀ s v, (forestsOf γ m s).path v = coord s (z (invR ℓ (κ * v)))
  /-- the disk of the jump `v` is the component filled in the gap `v` of the ancestor-free set -/
  disk : ∀ s, ∀ v ∈ jumps (forestsOf γ m s).path,
    (forestsOf γ m s).disk v = mark s (a + invL ℓ (κ * v)) (a + invR ℓ (κ * v))
  weld : ∃ φ, Welding γ m (forestsOf γ m) φ ∧
    /- every bead is the bead of a gap of the records; its contour point of time `v` is `η(a + T_v)` in the chart `emb` -/
    (∀ k l p, m k = some (l, p) → ∃ g d, BeadOf γ z (fun v => invR ℓ (κ * v)) m φ k g d ∧
      ∃ c : ℝ, 0 < c ∧ p = mulDec γ (c : ℂ) (block (a + g) (a + d)) ∧
        ∀ v, ∀ w ∈ points hWin, spot γ (forestsOf γ m) φ k v = pt w ↔ η (a + invR ℓ (κ * v)) = emb (a + g) (a + d) (c * w)) ∧
    ∀ g d, IsGap (simMin z) g d → ∃ k, (m k).isSome ∧ BeadOf γ z (fun v => invR ℓ (κ * v)) m φ k g d
  /-- the beads are the components of the open half, with the restricted field -/
  chart : ∀ g d, IsGap (simMin z) g d → Conf (emb (a + g) (a + d)) hWin ⊤ ∧
    (block (a + g) (a + d)).1 = chg γ hWin (emb (a + g) (a + d)) h ∧
    IsComp (interior (η '' Ici a)) (emb (a + g) (a + d) '' points hWin)
  all : ∀ U, IsComp (interior (η '' Ici a)) U → ∃ g d, IsGap (simMin z) g d ∧ U = emb (a + g) (a + d) '' points hWin

end MoT.S31B1
