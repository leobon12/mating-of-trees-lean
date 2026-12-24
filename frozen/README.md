# Check of the frozen statements

Compares the frozen statements, **and every definition they use**, with a fixed commit (the *base*). Run it before every
push to `main`, on a clean tree that is compiled at the commit to be pushed.

## Files in `frozen/`
`statements.txt` (one full Lean name per line, `--` for comments), `base.txt` (written by the script), `Probe.lean`,
`check.py`. Settings (library names `LIBS`, packages not opened `SKIP`, folder of the package) are at the top of `check.py`.

## Run
    lake build
    f=$(mktemp) && git show BASE:frozen/check.py > "$f" && python3 -I "$f" BASE
`BASE` is the agreed tag or commit hash. Exit 0 and a line `OK`: no difference. Exit 1: each difference is a line
`DIFFERENCE ...`. Any other exit: the run is not complete and says nothing (2 from the script). Do not pipe `git show`
into Python: with a wrong `BASE` Python would read an empty script and exit 0. The last line names both commits; read it.

The script and the probe are those of the base. It compares the toolchain and every entry of the manifest; for each
constant reached from a frozen statement its kind, universe parameters, type, value (of definitions), constructors (SHA-256;
bound variable names do not count). Also errors: a frozen name missing or of another kind; `frozen/` files other than
`statements.txt` changed; an `axiom` in any library that is opened; `sorryAx` in a definition used by a statement.
Printed, no error: whether each frozen statement is proved (only `propext`, `Classical.choice`, `Quot.sound`), and new names.

## First base, and changing it
1. Commit the sources and `statements.txt`; run `python3 -I frozen/check.py --write`; commit `base.txt` alone; tag it.
2. To change a frozen statement, a definition under it, a pin, or the script: commit the change with its line under
   "Changes of statements", then `--write` and commit `base.txt` alone. Run against the **old** base and give the other
   group its output: it must list the agreed differences and nothing else. After both groups agree, the second commit
   is the new base (move the tag, or give the new hash).
3. After adding names to `statements.txt`, make a new base in the same way: until then the new names are **not compared**.

## What it does not see
* No second run of the kernel: a theorem added with kernel checking switched off counts as proved. `.olean` files are
  trusted, as is the `lakefile` (not compared; it is code that runs). It guards against mistakes, not against intent.
* Packages in `SKIP` and the toolchain are not opened: their revision must equal the manifest and tracked files must be
  unchanged (checked), and they are assumed to use only the three axioms.
* Only modules of `LIBS` and what they import are loaded. A frozen name outside them is reported as not found.
* What the text looks like: docstrings, notation and file layout may change freely if the elaborated terms stay.
* Whether a frozen statement says what the paper says.

It can raise a false alarm: renamed universe parameters, or an auxiliary constant (`match_1`, `_proof_1`) that Lean
names or shares differently after an edit elsewhere. Look at the named constant before changing the base.

## Time (toy tests: `TESTS.md`)
Measured on a compiled library with 367 frozen names, 5 018 constants under the statements, 254 000 constants under the
proofs: probe 4 min 51 s on the first run, about 2 min 30 s on later ones, peak resident memory 19 GB; hashing in Python
1 s. The "proved" verdicts were equal to Lean's own `collectAxioms` for all 367 (173 proved, 194 resting on `sorryAx` in
that build). Not measured: `lake build --no-build` at that size. Expected, not measured: time grows with the proofs, not
with the number of frozen names.
