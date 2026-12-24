# The Lean files in `MoT/`

The folder `MoT/` has the whole formal proof as it stands now: the statement of every numbered result of the text, every definition, and
every proof which is finished. A statement without a proof has the body `sorry`. It stands there once, with a docstring which says what it
states and where it is in the text. Everything else is proved from these statements.

- [`OPEN.md`](../OPEN.md) lists the open statements, and for each one how many numbered results rest on it. It also gives the state of each
  numbered result: proved, open, or resting on which open statements.
- A result which `OPEN.md` calls proved uses only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. A result
  which rests on open statements shows `sorryAx` too.

The files and `OPEN.md` are written by a program. Do not edit them here: a change would be lost the next time. When a proof is finished, the
`sorry` disappears and the line in `OPEN.md` goes away.

## Building

Needed:

- Lean in the version of `lean-toolchain` (`elan` installs it);
- access with `git` to two private repositories: `nitromannitol/Imaginary-Geometry-dev` (*Imaginary Geometry* II to IV) and
  `leobon12/lean-research` (`InteractingSLE`, `QuantumZipper`, `LQGMetric` and others, on which that library builds).

The first time:

    ./check.sh              fetches everything, then builds

`lake build` alone does not work in a fresh clone. The library reaches the files of `lean-research` through a link, and `./check.sh fetch`
puts them where the link points. After that, `lake build` works as usual. Other commands:

    ./check.sh build MoT.Item11                          one file and what it needs
    ./check.sh axioms MoT.Anc_10_1 MoT.Anc.anc_10_1      the axioms of a declaration (module, then names), after a build
    ./check.sh open                                      compares the `sorry`s in `MoT/` with `OPEN.md`; needs no build
    LEAN_RESEARCH=/path/to/clone ./check.sh              with a clone of `lean-research` which is already there

The commit of the library is in `lakefile.lean`, and the commit of `lean-research` which belongs to it is in `check.sh`. Change both together.
The first run writes `lake-manifest.json`, which has to be committed.
