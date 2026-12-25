import Lake
open Lake DSL

/-- Section 1 of Duplantier, Miller, Sheffield, *Liouville quantum gravity as a mating of trees*. -/
package mot

/-- *Imaginary Geometry* II to IV. It brings Mathlib and `lean-formalizations`, the public repository with `InteractingSLE`,
`QuantumZipper`, `LQGMetric` and the others. Later commits of that library (from ab460daa1 on) contain a copy of a part of `MoT`
under the same module names, and its file `S76Welding` imports that copy: do not take one of them here. -/
require ig_blueprint from git
  "https://github.com/nitromannitol/Imaginary-Geometry-dev.git" @
    "f1843222767c281a30722cc7333a88782b3a0af2"

/-- All files of the folder `MoT`. -/
@[default_target]
lean_lib MoT where
  globs := #[.submodules `MoT]

/-- Statements 76.2 and 76.3 of *Imaginary Geometry* II to IV, proved with the help of `MoT`. -/
@[default_target]
lean_lib MoTWeld where
  globs := #[.submodules `MoTWeld]

/-- The comparator pairs: statements restated over Mathlib, and their proofs from the library. Not built by default. -/
lean_lib MoTAudit where
  globs := #[.submodules `MoTAudit]
