import Lake
open Lake DSL

/-- Section 1 of Duplantier, Miller, Sheffield, *Liouville quantum gravity as a mating of trees*. -/
package mot

/-- *Imaginary Geometry* II to IV, at the commit where all 359 statements which are needed are proved. It brings
Mathlib, and it builds `InteractingSLE`, `QuantumZipper`, `LQGMetric` and the others from its folder `ig`. That folder
is a link to `.lake/work/lean-research-main/formalizations` of this project; `./check.sh fetch` puts the sources there. -/
require ig_blueprint from git
  "https://github.com/nitromannitol/Imaginary-Geometry-dev.git" @
    "5d4676e78f37a50af3cdaacbcaebbfbcb2a6fffe"

/-- All files of the folder `MoT`. -/
@[default_target]
lean_lib MoT where
  globs := #[.submodules `MoT]

/-- Statements 76.2 and 76.3 of *Imaginary Geometry* II to IV, proved with the help of `MoT`. -/
@[default_target]
lean_lib MoTWeld where
  globs := #[.submodules `MoTWeld]

/-- The numbered statements which are typed and not yet proved. Not built by default: `lake build MoTNum`. -/
lean_lib MoTNum where
  globs := #[.submodules `MoTNum]
