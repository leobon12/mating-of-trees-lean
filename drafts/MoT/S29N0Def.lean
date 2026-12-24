import MoT.ZipDisk
import IGBlueprint.Lib.N27_4StageRestart

/-!
# Piece 29.N0, words: the domain which remains at a capacity time, the closed map onto it, the continuation as a stage

Text: `43-sweep.tex` lines 20 to 27 and 358 to 385. `a` is the chord in capacity time (`Zip.Drives a c`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S29N0

/-- `D_t`: the half-plane without the hull at capacity time `t`. By `hulls` it is the unbounded component of `ℍ ∖ η[0,t]`. -/
def rest (a : Stage) (t : ℝ≥0) : Set ℂ := IGBlueprint.H \ a.toDrive.hull t

/-- `g_t` with its boundary values, a map of the closed half-plane. On `ℍ` it is `a.unzip t`. -/
def gBar (a : Stage) (t : ℝ≥0) : ℂ → ℂ := extendFrom IGBlueprint.H (a.unzip t)

/-- **The continuation from the tip as a chord in capacity time**, in the centered chart: driver `U_{t+·} - U_t` ("for example its
capacity driver is `U_{t+·} - U_t`"), trace the landing points of its own inverse maps. -/
def tail (a : Stage) (t : ℝ≥0) : Stage where
  W u := a.W (t + u) - a.W t
  V _ _ _ := 0
  life := ⊤
  η u := InteractingSLE.loewnerTip (QuantumZipper.RS.shiftDrive a.toDrive.realDriver t) u

/-- The chords which have a capacity time. -/
def Chords : Set Curve := {c | ∃ a, Zip.Drives a c}

/-- `|f_t(x)|` for a real point `x` at distance `y` from `0` on the side `e` (the same expression as `Zip.imgPos`). -/
def img (a : Stage) (e : Side) (t : ℝ≥0) (y : ℝ) : ℝ := e.sign * (a.centered t ((e.sign * y : ℝ) : ℂ)).re

end MoT.S29N0
