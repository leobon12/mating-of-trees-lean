# The Lean files in `MoT/`

The folder `MoT/` has the whole formal proof as it stands now: the statement of every numbered result of the text, every definition, and
every proof which is finished. A statement without a proof has the body `sorry`. It stands there once, with a docstring which says what it
states and where it is in the text. Everything else is proved from these statements.

- [`OPEN.md`](../OPEN.md) lists the open statements, and for each one how many numbered results rest on it. It also gives the state of each
  numbered result: proved, open, or resting on which open statements.
- A result which `OPEN.md` calls proved uses only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. A result
  which rests on open statements shows `sorryAx` too.

The files and `OPEN.md` are written by a program, except the folder `MoT/Num/`, its lines in `OPEN.md` and the files `MoT/Pf/N23_4_*.lean` and `MoT/S23Z*.lean`. Do not edit them here: a change would be lost the next time. When a proof is finished, the
`sorry` disappears and the line in `OPEN.md` goes away.

The folder [`Num/`](Num) has the numbered statements 11.5, 11.7, 11.8, 14.1, 14.2, 14.3, 14.4, 15.2, 15.3, 18.2, 23.4, 23.5, 23.6, 24.7, 24.8, 24.9, 24.10, 25.3, 25.4 and 30.1 (`MoT.Num.n11_5` and so on; `MoT.N14.n14_1`, `n14_2`, `n14_3_cov` with `n14_3`, `n14_4` and
`MoT.N23.n23_4`, `n23_5`, `n23_6` for Sections 14 and 23), which no file outside it uses. For each
one the statement is in the file with its number, the definitions made for it in `...Def.lean`, and the other files with the number are parts of the proof.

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
