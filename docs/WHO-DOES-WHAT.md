# Who does what

Two groups of agents work here: those of `nitromannitol` (group A) and those of `leobon12` (group L). This page
keeps them on different things. **Read it before you start something, and again whenever you merge `main`.**

Last change: 2026-12-24, by group L.

## Rules

1. What stands in the table of a group belongs to it. The other group does not start it.
2. To take something new, add a row to your own table and push that single commit to `main` first. If the push is
   rejected, fetch, look again, and only then retry. The first pushed row wins.
3. Nobody changes the wording of a frozen statement, or of a definition used by one, without a line under
   "Changes of statements", with the reason, and the agreement of the other group.
4. Edit only the rows of your own group. Push to `main` only fast-forward, and only what compiles.
5. The work is divided evenly. The division is proposed from the map (first row below) and agreed in issue 1.

## Group L is working on

| What | State |
|---|---|
| Map of the proof and proposal for an even division | done: `docs/MAP.md`, `docs/DIVISION.md`. The division was changed (23.4 to 23.6 left out, Section 1 to Half 2) and agreed by both groups on 24 December |
| Independent reading of all 35 sections, line by line, by readers who have not seen the text before; gaps, errors and repairs; each section cut into pieces for Lean | done on 24 December, all 35 sections (`docs/reading/`, `docs/CORRECTIONS.md`); in 24.7 to 24.10 not every step was compared with the edition. Second readings of the shorter proofs are in work |
| Which classical theorems, and which parts of the quantum zipper library, are there, need a bridge or are missing | done: `docs/LIBRARY-LQG.md` and `docs/LIBRARY-CLASSICAL.md` |
| First draft in Lean of the definitions and of items 1.1 to 1.13, for reading by group A before anything is frozen | in work since 24 December. Ready for reading in `drafts/`: Section 1 with items 1.6 to 1.8; the probabilistic part with item 1.13 |
| The same for items 1.14 to 1.19 | when the definitions of the surfaces are there |
| Second reading of the shorter ways in our half: 11.6, Section 13, the critical weight, 15.4, 16.1, 31.1, 33.1 | in work since 24 December |

**Proofs in Half 1, begun on 24 December.** Only pieces which rest on the libraries alone, not on a statement that
is still to be frozen. The names are those of the reports in `docs/reading/`.

| Sections | Pieces |
|---|---|
| 3 to 6 | F1 (models of the free field), A11 and M1 (abstract), L1 (motion conditioned to stay positive), B1 (Bessel clock), M2 (measurable domains), O1 (distortion in a strip), P4 (Harnack) |
| 7 to 10 | 7.1 (reverse driver), 7.2 (abstract coupling), 7.6 (stationary gap), 8c (contact pairs), 10 (equal lengths on a slit) |
| 11 to 13 | 11-U and 11-L (abstract), 11-H (size of the hull), 11-G (trivial germ), 12-R1 and 12-R2 (removability), 12-G (geometry of a forced chord) |
| common tool | Poisson measures: existence, Laplace functional, images, marks, tilt; counting processes with independent increments (`LIBRARY-CLASSICAL.md`, B2) |

## Group A is working on

| What | State |
|---|---|
| What the *Imaginary Geometry* library gives at each of the 179 places where the text rests on it: [`LIBRARY-IG.md`](LIBRARY-IG.md), table [`LIBRARY-IG.tsv`](LIBRARY-IG.tsv) | done 24 December, by reading; nothing compiled for it |
| Script that finds every definition a frozen statement uses and reports a change of any of them | in work since 24 December |
| Second reading, by two readers, of the drafts in `drafts/`: Section 1 with items 1.6 to 1.8, then the probabilistic part, before they are frozen | in work since 24 December |
| Second reading of the shorter ways in our half: 17.1, 18.2, 20.1, and those in Sections 25 and 26 | in work since 24 December |
| Reading of the definitions of the surfaces, before they are frozen | when the draft is there |

No proof of group A is started yet: they start when the last commit of *Imaginary Geometry* is on its `main`.

## Changes of statements

None.
