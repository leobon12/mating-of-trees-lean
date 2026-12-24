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
| First draft in Lean of the definitions and of items 1.1 to 1.13, for reading by group A before anything is frozen | done on 24 December, in `drafts/`: Section 1 with items 1.6 to 1.8 (**frozen**, `docs/FROZEN.md`); the probabilistic part with item 1.13; the surfaces with items 1.1 to 1.5; the space-filling curve with items 1.9 to 1.12 |
| The same for items 1.14 to 1.19 | in work since 24 December |
| Second reading of the shorter ways in our half | done for 11.6, Section 13, the critical weight and removability ([report](reading/sections-11-13-second.md)) and for 31.1, 33.1 ([report](reading/sections-31-33-second.md)): all hold, most with repairs, which are in the reports. [15.4, 16.1](reading/sections-15-16-second.md) hold too, 16.1 with a repair |
| **One table of the whole proof**: every piece of both halves with its direct prerequisites ([`map.tsv`](map.tsv), [how to read it](MAP-TABLE.md)). From now on it decides what is proved when | done on 24 December: 639 rows, no circle. 37 rows are gaps which no reading had as a piece. An independent reading against the text is still needed |
| Exact statements in Lean of the numbered statements of Sections 3 to 16 (first those which cross the border: 3.1 to 3.3, the laws of Section 4, Section 5, 11.1, 11.6, 12.1, 15.4, 16.1, 16.2), then of 27.3 to 27.6 and Sections 28 to 35 with items 1.14 to 1.19 | in work since 24 December |
| Independent reading of the definitions of the surfaces and of items 1.1 to 1.5 | done on 24 December ([report](reading/surfaces-second.md)): right, except for two repairs, which are made in `drafts/` |

**Proofs in Half 1, begun on 24 December.** The order of work is now: the table and the statements first. Until they
are complete we prove only pieces which rest on the libraries alone. The names are those of the reports in
`docs/reading/`.

| Sections | Proved (no `sorry`, only the three standard axioms, statement compared with the report) | In work |
|---|---|---|
| 3 to 6 | F1 (models of the free field), A11 and M1 (abstract), M2 (measurable domains), O1 (distortion in a strip), P4 (Harnack) | F2 to F4 (free field), L1 to L3 (motion conditioned to stay positive), B1 (Bessel clock), O2 (modes of a component field) |
| 7 to 10 | 7.1 (reverse driver), 7.2 (abstract coupling), 7.6 (stationary gap), 8c (contact pairs) | 8d (components and gaps), 10 (equal lengths on a slit) |
| 11 to 13 | 11-U and 11-L (abstract), 11-H (size of the hull), 11-G (trivial germ), 12-R1 and 12-R2 (removability of one arc; cover of the chord), 12-G (geometry of a forced chord) | 11-J (two charts of a slit) |
| common tool | Poisson measures: existence, Laplace functional, images, sums, marks, tilt, Mecke formula (2.B1a and part of 2.B1b); counting processes with independent increments (2.B2) | strong law for the jumps (4.C0) |

## Group A is working on

| What | State |
|---|---|
| What the *Imaginary Geometry* library gives at each of the 179 places where the text rests on it: [`LIBRARY-IG.md`](LIBRARY-IG.md), table [`LIBRARY-IG.tsv`](LIBRARY-IG.tsv) | done 24 December, by reading; nothing compiled for it |
| Script that finds every definition a frozen statement uses and reports a change of any of them | done on 24 December: `frozen/check.py` with `frozen/Probe.lean`, how to run it: `frozen/README.md`, 24 test cases: `frozen/TESTS.md`. The first base is made when the build files are here |
| Second reading, by two readers, of the drafts in `drafts/`: Section 1 with items 1.6 to 1.8, then the probabilistic part, before they are frozen | done on 24 December by two readers: `isGap_iff` needs the hypothesis `0 ∈ F`, `exists_poisson` one universe for `S` and the probability space; all else true as typed |
| Second reading of the shorter ways in our half: 17.1, 18.2, 20.1, those in Sections 25 and 26, and the pieces L1 to L3 in place of 24.7 to 24.10 | done on 24 December: all hold, with the additions in issue 1; 24.L1 to 24.L3 without hypothesis (B) |
| Reading of the definitions of the surfaces and of the space-filling curve, before they are frozen; first `SrfLaws`, `SrfCut`, items 1.4, 1.5, 1.9 | done on 24 December; the faults found (disk and sphere bounds, `igBlueprint_cone`) are in issue 1 |
| Comparison of the rows of Half 2 in `map.tsv` with the text: [`reading/map-corrections-half-2.tsv`](reading/map-corrections-half-2.tsv) | done on 24 December, by reading |
| Independent reading of `For*.lean` | statements 27.3, 27.6, 28.1, 28.2 and items 1.14 to 1.17 done; `Welding`, `IsWall`, `IsConeWall` read twice, no fault |
| Exact statements of Half 2 which Half 1 uses, each typed once and read once more against the text, proofs `sorry`: `Sec02.lean` (2.B6, 2.B7, 2.C7), `Sec22.lean` (22.C1), `Sec23.lean` (23.T10), `Sec27.lean` (27.F1, F3, F5, F7, and the running supremum of F4), `Sec27b.lean` (27.F2, F6, F8), `Sec27L.lean` (27.L1), `Sec27G.lean` (27.G2, G4). Typed before: 27.F4 `ae_isGoodPath`, 27.U3 `thm27_6`, 2.B6 `lemma_2_1` and `localTime_unique` | done on 24 December; 2.B3 and 2.C7 are proved (`Pf/S02_B3a.lean`, `Pf/S02_B3b.lean`, `Pf/S02_C7.lean`) |

**Proofs in Half 2.** Started on 24 December. The names are those of `map.tsv`. Until the build files are here each piece has a
file in `drafts/MoT/Pf/`, with the name of its section and row.

| Section | In work | Next, taken by group A | Proved |
|---|---|---|---|
| 1 | | | A5 (different local minima of Brownian motion): `S01_A5.lean`; D0 and D1 (the relation of a good pair): `S01_D0.lean`, `S01_D1.lean`; D2 (collapsing the boundary of a rectangle): `S01_D2.lean`; D4 (the theorem for a good pair): `S01_D4.lean`; E1 (the excursion is positive inside): `S01_E1.lean`; E6 (a horizontal meets the graph in at most three points): `S01_E6.lean`; E0 and E2 (absolute continuity of bridge and excursion): `S01_E2.lean`, `S01_E2a.lean`, `S01_E2b.lean`, `S01_E2c.lean`; M1 (the quotient is sphere-like): `S01_M1.lean`; E3 (reversal of the excursion): `S01_E3.lean`; E4 (reflection at the running minimum): `S01_E4.lean`; M2 (unicoherence): `S01_M2.lean`; M3 (arc in a path): `S01_M3.lean`; M4 (arcs do not separate, local access, Jordan; crosscuts, theta curves): `S01_M4.lean`, `S01_M4de.lean`; M6 (tame arcs): `S01_M6.lean`; M7 (absorbing a crosscut, a first tiling): `S01_M7.lean`; M9 (copy of a tiling, matching): `S01_M9.lean`; M8 (small tilings): `S01_M8.lean`; M10 (two sphere-like spaces are homeomorphic): `S01_M10.lean`; M11 (classes with connected complement): `S01_M11.lean`; M5 (small sets are separated by a crosscut): `S01_M5.lean`, `S01_M5a.lean`; D3 (the classes on the collapsed sphere): `S01_D3.lean`; E5 (no common one-sided minimum): `S01_E5.lean`, `S01_E5a.lean`, `S01_E5b.lean`; Lemma 1.2: `S01_T2.lean`; Theorem 1.1: `S01_T1.lean`; Theorem 1.3: `S01_T13.lean`; items 1.6, 1.7, 1.8 of DMS: `S01_Items.lean`. All of Section 1 |
| 2 | C8b (the gap measure) | offered to group L: C9, C12 | B1a (existence of the Poisson process; the rest is in `POIA.lean`): `S02_B1a.lean`; B1b (tilting, marks at labels, the marking theorem; Mecke's formula is in `POIA.lean`): `S02_B1b.lean`; B5 (local time of a regenerative set from the law of its range): `S02_B5.lean`, `S02_B5a.lean`; Lap (uniqueness of Laplace transforms): `S02_Lap.lean`; B4 (index of a scale invariant regenerative set): `S02_B4.lean`, `S02_B4a.lean`; C0 (planar Brownian tools): `S02_C0.lean`; C1 (exit from the sector): `S02_C1.lean`, `S02_Hit.lean`; C2 (the kernel series, the test functions, the density of the killed motion): `S02_C2i.lean`, `S02_C2ii.lean`, `S02_C2iii.lean`; C4 (the ancestor-free set, pathwise): `S02_C4.lean`; Dynkin's formula with time (for C2): `S02_Dynkin.lean`; C5 (the pair at the vertex is regenerative): `S02_C5.lean`; C3 (the entrance density at the vertex): `S02_C3.lean`, `S02_C3a.lean`, `S02_C3b.lean`; C6 (gaps and simultaneous minima exist): `S02_C6.lean`; B3 (the stable subordinator and its range): `S02_B3a.lean`, `S02_B3b.lean`; C8a (the exit law of the sector on each ray): `S02_C8a.lean`; B7 (the gaps of a process with jumps form a marked Poisson process): `S02_B7.lean`, `S02_B7a.lean`, `S02_B7b.lean`, `S02_B7c.lean`; C7 (the simultaneous minima: regenerative, closed, without isolated points, limits): `S24_N1.lean`, `S24_N1a.lean`, `S02_C7.lean`; B6 (the local time as a limit of gap counts; its laws, shift and uniqueness): `S02_B6.lean`, `S02_B6a.lean` to `S02_B6e.lean`; passage of laws and independence to the space of paths with left limits: `S02_CadLift.lean`; two short facts, `isGap_iff` and `lintegral_entrance`: `S02_Gap.lean`, `S02_Entr.lean` |
| 17 | N17.3 (the quantum clock), N17.4 (rooting at a point sampled from the area; proved in `S17_N4.lean` and `S17_N4a.lean` from 3.A5, 3.A12 and the statement on fields of Section 3), N17.5 (Lebesgue additive constant and first zero of the radial part) | N17.6 (stationarity) | N17.1 (facts on the contour): `S17_N1.lean`, `S17_N1a.lean`; N17.2 (symmetries of the contour, alone and with the walks): `S17_N17_2.lean`, `S17_N17_2b.lean` |
| 18 | N18.3 (contacts of a walk with another walk in a side chart) | | N18.1 (the local rule at the visits of two walks): `S18_N1.lean`; N18.2 (arithmetic of the height lattice): `S18_N2.lean` |
| 19 | N19.U (the list of a half is unique) | | N19.6 (Gaussian law and continuous version): `S19_N6.lean`, `S19_N6a.lean`; N19.2 (the fillings are independent chords in the charts): `S19_N19_2.lean`, `S19_N19_2a.lean` to `S19_N19_2k.lean` |
| 21 | | | H4 (joined by at most n links is a Borel relation): `S21_H4.lean`; O1 and O2 as one piece (the gap of two passages, order of the visits): `S21_O1.lean`, `S21_O2.lean`; T1 (totally disconnected sets do not separate): `S21_T1.lean` |
| 22 | G3 (negative moments of the boundary length of a unit band of the lateral field; proved in `S22_G3.lean` from statements of Section 3 and `exists_latH`), G5 (tilt of the radial motion at its last passage) | offered to group L: G8 | G1 (exterior maps): `S22_G1.lean`, `S22_G1h.lean`, `S22_G1l.lean`; G2 (the two bounds of Lemma 22.1): `S22_G2.lean`, `S22_G2a.lean`; C2 (the probability that the range of a stable subordinator meets a short interval): `S22_C2.lean`, `S22_C2a.lean` |
| 23 | C2 (small diameters are unlikely), P7 (Statement 23.1) | T2 (topology of interval images) | rec and norm (the words for records and normalization): `Sec23Words.lean`; T1 (records and normalization are Borel): `S23_T1.lean`, `S23_T1a.lean`, `S23_T1b.lean`; P5a (energies of harmonic parts): `S23_P5a.lean` and `S23_P5aa.lean` to `S23_P5ah.lean`; P1 (translations and dyadic dilations): `S23_P1.lean`; P2 (the joining walk; also 20.N20.1): `S23_P2.lean`; P6 (crossings): `S23_P6.lean`; T7 (the abstract Efron-Stein inequality): `S23_T7.lean`; C1 (the exterior map): `S23_C1.lean`, its bounds in `S22_G1.lean`; T6 (the cost of cutting along a small set): `S23_T6.lean`; P4 (the probability of the test tends to 0): `S23_P4.lean`, `S23_P3w.lean`; P3 (a Borel test for a thin interval image): `S23_P3.lean`, `S23_P3a.lean` to `S23_P3c.lean`, `S23_P3w.lean`; P5b (tests on disjoint disks): `S23_P5b.lean`; T3 (the product law of the records and the exterior pair): `S23_T3.lean`, `Sec23Records.lean`; T4 (two curves with equal fibres and equal records differ by a homeomorphism holomorphic off a small set): `S23_T4.lean`; T5a (one changed cell): `S23_T5a.lean` |
| 24 | N7 (the lifted radial bead measure), N8 (the bead with a marked point at 0 or at a fixed place), N10 (the median chart of a rooted disk; proved in `S24_N10.lean` up to the use of 3.A5, 3.A8 and the closedness statement of Section 3 in `S24_N10b.lean`), N11 (the field is read from its area in all charts of a disk at once; proved in `S24_N11.lean` and `S24_N11A.lean`, the second from 3.A5 and 3.3), N2 (occupation measures and the local time), N3 (the potential measure, Lemma 24.1) | | N1 (the running minima are regenerative of index 1 - p/2 and have a local time): `S24_N1.lean`, `S24_N1a.lean`; N6a (tilted Poisson chain with one selected point): `S24_N6a.lean`; L1 (interior points of the approximating disk curves): `S24_L1.lean`; L2 (conformal maps of disks with shrinking holes): `S24_L2.lean`, `S24_L2Aux.lean`; L3 (uniform convergence of the approximating curves): `S24_L3.lean`, `S24_L3Aux.lean` |
| 25 | | | Fl1 (the paired filling in the half-plane is the critical chord with rooted fillings): `S25_Fl1.lean`; Fl5 (a disk filling is read from its image under the closed-disk map): `S25_Fl5.lean`; Fl8 (retained times which are no gap ends): `S25_Fl8.lean`; the words for the components of a bead: `Sec25Comp.lean` |
| 26 | rdisk (the words for the rooted disk), Tr5a (levels at the simultaneous running minima) | Tr5 (the suffix minima in a gap) | Tr8 (countably many experiments coupled over one sample): `S26_Tr8.lean`; Tr10 (limits of subsequences in a good set): `S26_Tr10.lean` |
| 27 | F1 (the jumps of the stable process; the marked Poisson process and the stopping times are proved in `S27_F1.lean`, `S27_F1a.lean` to `S27_F1e.lean`), F3 (strong Markov property with marks), F7 (times with one or two partners; proved in `S27_F7.lean`, `S27_F7a.lean` from three statements of F3 and from F4), L1 (the forested line) | C1; offered to group L: F2, F4, F6, F8, O3 | G1 (scalar links and zero loop distance): `S27_G1.lean`; F5 (the looptree of a good path): `S27_F5.lean` |

## Changes of statements

None.
