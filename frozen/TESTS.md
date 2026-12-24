# Tests on a toy package

A package without Mathlib: the library with definitions and six theorems, a second package without a pin (path), a pinned package (git).
Each case is one commit on top of the base, compiled, then checked with the script of the base. All cases came out as expected.

| Case | Expected exit | Got | First difference or message |
|---|---:|---:|---|
| nothing changed | 0 | 0 |  |
| a proof replaced | 0 | 0 |  |
| a bound variable renamed (in a statement and in a definition) | 0 | 0 |  |
| a new unrelated definition | 0 | 0 |  |
| a new frozen name | 0 | 0 | `new, Toy.node_open: proved` |
| a frozen proof replaced by sorry (printed, not an error) | 0 | 0 |  |
| the statement changed | 1 | 1 | `DIFFERENCE changed: theorem Toy.node_def` |
| a definition three steps below it changed | 1 | 1 | `DIFFERENCE changed: def Toy.low <- Toy.mid <- Toy.high <- Toy.node_def` |
| a field of a structure changed | 1 | 1 | `DIFFERENCE changed: def Toy.S.b <- Toy.instAddS <- Toy.node_inst` |
| an instance that the statement uses changed | 1 | 1 | `DIFFERENCE changed: def Toy.instAddS <- Toy.node_inst` |
| a definition in a second, unpinned package changed | 1 | 1 | `DIFFERENCE changed: def secondConst <- Toy.low <- Toy.mid <- Toy.high <- Toy.node_def` |
| an implicit argument filled differently with the same printed text | 1 | 1 | `DIFFERENCE changed: theorem Toy.node_implicit` |
| a frozen name deleted from the list | 1 | 1 | `DIFFERENCE frozen name deleted from statements.txt: Toy.node_plain` |
| a frozen theorem deleted from the source | 1 | 1 | `DIFFERENCE frozen name not found: Toy.node_plain` |
| a frozen name changed its kind (theorem to definition) | 1 | 1 | `DIFFERENCE kind of Toy.node_plain changed: theorem -> def` |
| an axiom added | 1 | 1 | `DIFFERENCE axiom declared: Toy.extra` |
| sorry in a used definition | 1 | 1 | `DIFFERENCE sorryAx in a definition or statement that a frozen statement uses: Toy.high` |
| the base file edited in the same commit | 1 | 1 | `DIFFERENCE frozen/base.txt differs from the base (a change of the base is a commit of its own)` |
| the check script edited | 1 | 1 | `DIFFERENCE frozen/check.py differs from the base (a change of the base is a commit of its own)` |
| a revision in the manifest changed | 1 | 1 | `DIFFERENCE pinned: package pin differs from the base` |
| the probe stopped by the time limit | 2 | 2 | `INCOMPLETE: the probe did not finish in time` |
| the probe ends half way, with exit code 0 | 2 | 2 | `INCOMPLETE: the output of the probe is cut off` |
| the tree is not clean | 2 | 2 | `INCOMPLETE: the tree is not clean at one commit:` |
| the compiled files are older than the commit | 2 | 2 | `INCOMPLETE: the package is not compiled at this commit (lake build):` |
