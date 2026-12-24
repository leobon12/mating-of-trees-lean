import MoT.ForCut

/-!
# Section 27: the forms of 27.G2 and 27.G4 which Sections 28 to 35 use (statements; the proofs are open)

docs/reading/sections-27-28.md, nodes G1 to G4; paper/proof.tex, Proposition p:forestglue (14342 to 14514).

Words: `Welding`, `IsWelded`, `forestsOf`, `outwards`, `bare`, `filled` (ForCut), `contourPt`, `diskPt`, `beadPt`,
`Forest.onCircle` (ForSurf), `Forest`, `forestLaw`, `critWedge` (ForBase, ForCut), `circleTime`, `jumps`, `jump`
(LevTree). No new words.

ALREADY TYPED, not repeated here:
 existence and uniqueness of the welding for the critical wedge, the law of the two forests, recovery: `prop27_3`;
 continuous, proper, onto (G2) and the fibres (G3): the fields `maps`, `cont`, `proper`, `onto`, `fibres` of `Welding`;
 the banks, the point of bank `j` at length `x` being `π(q_j(τ_x))`: the field `line`;
 the open disks and their closed-disk maps: `disks`; the chord read bead by bead in natural time: `chord`.

WHAT IS HERE
 `g2_circle`: the point of the closed disk at height `u` of the circle of `v` is the contour point of time `τ_v(u)`.
 `g2_closed`: so the closed-disk map of the component gives `π(q_j(τ_v(u)))`, up to and including the circle.
 `g2_chord`: the two contours have the same image at every time; this is the chord `η(t)` of the whole chain.
 `g4_borel`: the pair of forests is a Borel function of wedge and chord alone.
 `g4_visits`: each root is visited exactly twice, almost every point of each circle exactly once. It is stated for
 the law of two independent forested lines and every welding of them, so it applies to each welded middle.

POINTS A READER SHOULD CHECK FIRST
 (1) `circleTime x v u` is `inf {t ≥ v : x t < x_{v-} + u}`: `u` is the height above the level before the jump,
     `u = jump` gives `v`, `u = 0` the last visit of the root. `onCircle` turns height into the clockwise length
     `u` on the left and `jump - u` on the right.
 (2) `g2_circle`, `g2_closed`, `g2_chord` are pathwise, for good forests only; no probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.For
open scoped NNReal ENNReal Real Classical

namespace MoT.Glue

variable {γ : ℝ} {s : Side}

/-- **27.G2, the circle in the contour** (pathwise). -/
theorem g2_circle (F : Forest γ s) (hF : F.Good) (v : ℝ≥0) (hv : v ∈ Lev.jumps F.path) (u : ℝ)
    (hu : u ∈ Icc 0 (Lev.jump F.path v)) :
    contourPt γ bare F (Lev.circleTime F.path v u) = diskPt γ bare F v (F.onCircle v u) := by
  sorry

/-- **27.G2, the closed disks.** For every jump the closed-disk map of one component carries the closed disk to the
chain, and on the circle it is the chord at the contour time of that height. -/
theorem g2_closed (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos)
    (hF : ∀ s, (F s).Good) (h : Welding γ m F φ) (s : Side) (v : ℝ≥0) (hv : v ∈ Lev.jumps (F s).path) :
    ∃ i l h c, m i = some (l, h, c) ∧ ∃ (U : Region) (G : SphereMap),
      IsComp (half \ (c 0).trace) U ∧ Extended G half U ∧ ((F s).disk v).rep = chg γ hWin (localCoord G) h ∧
        (∀ z ∈ H, φ s (diskPt γ bare (F s) v (pt z)) = beadPt (forget m) i (G (pt z))) ∧
        ∀ u ∈ Icc 0 (Lev.jump (F s).path v),
          φ s (contourPt γ bare (F s) (Lev.circleTime (F s).path v u)) = beadPt (forget m) i (G ((F s).onCircle v u)) := by
  sorry

/-- **27.G2, the chord.** `π(q_L(t)) = π(q_R(t))` for every natural time `t`. -/
theorem g2_chord (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos)
    (h : Welding γ m F φ) (t : ℝ≥0) :
    φ .left (contourPt γ bare (F .left) t) = φ .right (contourPt γ bare (F .right) t) := by
  sorry

/-- **27.G4, Borel.** The two forests are a measurable function of the wedge with its chord. With `prop27_3`, this
function has the law of two independent forested lines and welds. -/
theorem g4_borel (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ A : RawChain (Dec hWin 1) → (s : Side) → Forest γ s,
      Measurable A ∧ ∀ᵐ r ∂critWedge γ, A r = forestsOf γ (outwards r) := by
  sorry

/-- **27.G4, visits.** `η(t) = π(q_L(t))` is the chord at natural time `t`. The root of the disk of the jump `v` of
either side is `η(t)` exactly for `t = v` and `t = τ_v(0)`; the point of its circle at height `u` is visited once, for
almost every `u`. -/
theorem g4_visits (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right),
      ∀ (m : RawChain (Dec hWin 1)) (φ : Side → Pos → Pos),
        Welding γ m (fun | .left => q.1 | .right => q.2) φ → ∀ s : Side,
          let F : (s : Side) → Forest γ s := fun | .left => q.1 | .right => q.2
          let η : ℝ≥0 → Pos := fun t => φ .left (contourPt γ bare (F .left) t)
          ∀ v ∈ Lev.jumps (F s).path,
            (v < Lev.circleTime (F s).path v 0 ∧
              {t | η t = φ s (contourPt γ bare (F s) v)} = {v, Lev.circleTime (F s).path v 0}) ∧
            ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) (Lev.jump (F s).path v)),
              {t | η t = φ s (contourPt γ bare (F s) (Lev.circleTime (F s).path v u))} =
                {Lev.circleTime (F s).path v u} := by
  sorry

end MoT.Glue
