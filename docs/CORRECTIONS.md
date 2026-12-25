# Corrections to the text

These are corrections to the 211 pages in `paper/`, not to the paper of Duplantier, Miller and Sheffield; where the Lean statements differ from
that paper is said in the [README](../README.md). Written on 24 December 2026, before most of the proofs. The shorter ways which are called "not yet
read by a second person" below were read by a second AI reader later that day.

Place, what is wrong or missing, how it is repaired. Lines and numbers are those of `paper/proof.tex`. The full
reports are in `docs/history/reading/`. No statement has been found false so far.

## Sections 1 and 2 and the classical inputs (group L, 24 December)

All nine statements are true as written, in all ranges. Seven small gaps:

| Place | What is missing | Repair |
|---|---|---|
| 2.1, hypothesis | null sets in the filtration; T_v is a stopping time only for a right-continuous filtration | assume the null sets; restart at T_{v-}, which equals T_v almost surely for each fixed v |
| 2.1, "law of F" | no sigma-algebra on closed sets is named | law of the next-point function at rational times |
| 1.2, reversed motion | absolute continuity needs the bridge formula | density relative to Brownian motion started from Lebesgue measure, which is invariant under time reversal |
| 2.3, last lines | the last return to the base must be positive | 0 would otherwise be an ancestor, which the oscillation at zero excludes |
| 2.4, compensation | E_x B_tau = x at the exit is used silently | true since p > 1; follows from the tail of the excursion measure |
| 2.6, last paragraph | "generate the same information" rests on the decomposition of Lévy and Itô | direct proof, node C9 (c) of the report |
| 25.2 | distinct values of local minima, and "goes lower immediately after b'", used without reference | nodes A5 and C5 (e) of the report |

## Sections 27 and 28 (group L, 24 December)

All eight statements are true as written; no false step. Four true facts are used which stand earlier only inside a
proof or in running text. They need numbers of their own:

| Used in | Missing statement | Where it belongs |
|---|---|---|
| 27.3 | the conformal map onto a swallowed component extends continuously to the closed disk, for all components at once | 25.1 |
| 27.6 | the local rule of increments: one Borel function gives the increments inside a bead of the past | after 19.2 |
| 27.6 | who visits a swallowed disk: only times of its gap inside; every boundary point is visited again later | Section 26 |
| 27.6 | the complement of the simultaneous records seen from a rational time is the union of the traversal intervals of the beads of the past | Section 22 |

**Two meanings of "forested line".** The text changes silently between the *record* (the stable path with its rooted
disks) and the *surface* (the same with the contour forgotten): 27.3 and the outer contours mean the record, 27.5 and
the last sentence of 27.6 the surface, 28.1 goes from one to the other by 27.4. Proposal: both get a name in Lean;
the record is the definition, the surface is its image, and that the surface determines the record (27.4) is part of
item 1.14. Wherever the paper says "determines", the item is stated for the surface, the stronger reading.

## Sections 14 to 16 (group L, 24 December)

All ten statements are true as written, for all 0 < k < 4 and all weights of which they speak. Eight points of
precision, all repairable, in the table 1.2 of the report; those that touch a statement: 14.3 (say which sets are
meant by "whenever the local count limits hold"), 15.1 (the law after the hit is a law of stopped paths), 15.4 (the
conditional law of a decorated chain is a kernel on chains), 16.1 (fix one direction; the clause "no interval of times
lies in contacts" separately).

Two shorter ways are proposed, **not yet read by a second person**: 15.4 without Section 14, by choosing the contact by
the local time of the driver (report, 2.1); 16.1 from the pair of rays of nodes 74.0 and 77.1 (report, 2.4). The proofs
of the text are right and remain the fallback. Lines 433 to 760 of part 22 are not needed, because node 76.6 is proved.

15.2 and 15.3 are proved in Lean for their own sake (`MoT/Num/`), from 14.1, 14.3 and 14.4, by other proofs than the text. Of 14.3 only the density of the mean measure
(`eq:density`) is used, not the formula after a reset; of 14.4 only the density of the contact. 15.3 follows from 15.2: the bound there is uniform in the event
and holds for all large heights at once, and `P_w` and `W_w` are equal, so the average over the height has the same limit.

## Section 23 (group L, 24 December)

All six statements are true as written, for all 0 < k < 4. Eight gaps, all repaired in the report; none touches a
statement. The two that matter for the plan:

| Place | What | Repair |
|---|---|---|
| 23.1 | uses 20.1 for a fact of Imaginary Geometry, and so would wait for Sections 18 to 20 | short proof without quantum lengths (report, G1): 23.1 can begin at once |
| 23.3 | needs local removability of the frontiers (12.1); the source quoted for it lies in node 76.4, which is not proved | 12.1 has to be proved here in the local form, for every open patch, with the induction over finite unions (report, G2) |

23.4 to 23.6 serve only the last sentence of Remark 1.12 of the paper and are used by nothing else. 23.5 and 23.6 rest on the theorem of
Lawler and Rezaei on the Minkowski content of SLE; the part of it which is needed is proved here (`chord_content`). All three are proved in
`MoT/Num/`. The rest of Remark 1.12 (the values at the multiples of 1/n are enough in the limit) comes out of the proof of 23.3.

## Sections 7 to 10 (group L, 24 December)

Lemmas 7.1, 7.2, 8.1, 10.1, Corollary 8.2 and Theorem 9.1 are true as they are used, for all 0 < k < 4 and all w > 0.
Nine points, all repaired in the report. Those that touch a statement or the plan:

| Place | What | Repair |
|---|---|---|
| 7.1 | which starts and which stops; the conditional form given the driver up to t, which Sections 8, 11 and 16 use, is not stated | state both cases; the martingale started at time t gives the conditional form without a restart |
| 7.2 | D_t must be the marked driver only; with the physical chart in it the statement would be false | say so in the statement |
| 8.1 | which boundary points of a component are its two marks: a sketch | shorter proof by reflection across the banks (report, piece 8e) |

Section 10 is contained in theorem 1.3 of the quantum zipper library, the part of 7.1 without force in its theorem 1.2.

## Sections 3 to 6 (group L, 24 December)

All statements are true, for every k in (0,4) and every weight, the critical one included; every computation was done
again. Thirteen places are too short or imprecise for Lean (table 1.2 of the report). Those that change a statement:

| Place | What | Repair |
|---|---|---|
| 3.1 | the fields for which it holds are not listed, and later sections use it for wedges, beads, disks and component fields | state it for the class of fields that are locally (zero boundary or mixed field) + continuous function |
| 3.3 | "every similarity chart of a given type" and "a single Borel rule" are not formulas; the marked point is part of the input | one statement for one chart, one abstract statement for the group |
| Section 4, beginning | "conditioned to stay positive" is defined only for positive drift | the norm of a three-dimensional Brownian motion with drift, for all d ≥ 0 at once |
| 6.3 | "an initial segment, with a choice at the atom" | there are a Poisson process and a level such that the marks are the points below it, or up to it |

## Sections 11 to 13 (group L, 24 December)

All 14 statements are true as written, for all k in (0,4) and all weights in their ranges. Fourteen small gaps, each
with a repair (report, part 1). For the plan: 11.1 is used later in a stronger form than it has (interior point, area
as gauge: Sections 17 and 31), so state it so; 11.4 needs of 9.1 only an elementary bound; 12.1 has to be proved here
in the local form, because the zipper library has only the global one.

Three shorter ways, **not yet read by a second person**: 11.6 without weak limits; Section 13 inside one half-plane
wedge with the chordal fan, without cones and without Sections 8 and 9; the critical weight after 13.3 instead of 11.7
and 11.8. The proofs of the text are right and remain the fallback.

## Sections 17 to 20 (group L, 24 December)

All seven statements and the running text are true as written, for all k in (0,4). Six gaps, all repaired (report, 1.1):

| Place | What | Repair |
|---|---|---|
| 17.1 | an interior version of 11.1 is described, but neither stated nor proved | state it, or the exact identity without a limit (report, 2.1) |
| 18.1 | sampling a time by area changes the law of the field | one-point insertion formula, then exhaustion |
| 18.1, 18.2 | the order of the quantifiers between rays and times is not said | fix the times first; almost surely for all pairs of the family |
| 19.2 | proved for a whole half, used in 27.6 for one bead | state it for one bead; the half is a corollary |
| 20.1 | the containment of the joining arc uses lengths, but 23.1 needs it for the curve alone | topological proof (report, 2.6) |
| 20.1 | the rays at all times: one sentence | two pieces with proofs (N20.5, N20.6) |

Three shorter ways, **not yet read by a second person**: 17.1 by an exact identity; 18.2 from nodes 27.5 and 28.2; 20.1
without an abstract tree.

## Sections 25 and 26 (group L, 24 December)

All six statements and the running text are true as written, for 2 < k < 4. Eleven gaps, all repaired in the report;
none changes a statement that is used later. Two of them ask other sections for a statement:

| Where | What has to be stated |
|---|---|
| Section 23 | the increments of (L, R) determine the record of an interval for almost every start, with relative labels; so far this stands only inside the proof of 23.3 |
| Section 22 | the decomposition into beads at all rational times at once |

The half of 25.1 inside the half-plane (the reversed filling is the critical chord with independent fillings put in) was
proved in Lean from nodes 48.5, 49.4, 51.3 and 68.3 as a test. 25.3 and the visits to a bank are used by nothing (25.3 and 25.4 are proved in Lean for their own sake, `MoT/Num/`). 25.4 and the
estimate at the end of the excursion in Section 26 can be replaced by shorter arguments (report, part 2), **not yet read
by a second person**; the text is the fallback.

**26.2 in Lean (`Sk26.thm26_2`)** is stated with the control of the encoding near the end of the excursion (`hterm`), which the proof in
the text uses and which both uses of the lemma have. The finiteness of the visits (`hN`, `hF`) is a hypothesis there too, and is supplied by
26.F (`S26F.n26_F`).

## Sections 21 and 22 (group L, 24 December)

All statements and the running text are true, for all k in (0,4). Nine gaps, all repaired (report, table 1.1). The
largest: facts about the intrinsic half are proved only inside the proof of 21.2, but Sections 22, 24 to 28 and 33 use
them; they need statements of their own. In 21.1 the bound N = ⌈k/(2(4−k))⌉ suffices; later only "finite" is used.
22.2 needs neither 21.1 nor 21.2.

## Sections 29 to 35 (group L, 24 December)

All 11 statements are true as written, for 2 < k < 4. Seven small gaps, all repaired (report, 1.3). The most important:
32.1 uses 2.2, which is stated only for continuous paths without marks; 2.2 has to be stated for paths with jumps.
A new proof of 31.1 by unique welding makes 29.2 and Section 30 unnecessary, and 33.1 follows from the stable process
alone (report, 2.1 and 2.2). Both were read by a second person, repaired, and are proved in Lean. The clauses of 29.2 are proved for
their own sake, and so is 30.1 (`MoT/Num/N30_1.lean`).

30.1 is true as written; the proof in Lean goes another way than the text. The bound (eq:smallcap) at time one is proved as in the text (Kahane's comparison, one-point
bound, Gaussian sum); for small times it follows by dilation. After that no Palm formula (eq:oldtilt), no inverse clock and no tightness is used, but the stationary
clock: the pair cut at a fixed time has the law of the pair, and the weighted clock e^{-c C_t} m_H(dt) is a cocycle, so (eq:palmordinary) is, exactly and for every n, n times the
same integral over (0, 1/n]. A Gaussian change of measure in this small cell gives the field, and the independence of the cell from the continuation gives the chord.

## Section 24 (group L, 24 December)

24.1 to 24.6 and their running text are true as written; nine gaps, all repaired (report). In 24.7 to 24.10 the reader
found no error, but did not compare every step with the edition: **these four are read, not certified.** They serve
only the tightness of the curves in 26.1. The reader replaces them by a deterministic lemma (pieces L1 to L3), which was read by a
second person and is proved in Lean; 24.7 to 24.10 are left out of the main proof. They are proved in Lean for their own sake (`MoT/Num/`), all four by other proofs than the text.
The sentence of 24.9 "The arc condition is automatic if I ⊂ V" is the third part of `n24_9`: as in the text, the joining arcs are in the closed image
itself (piece `N24_9Joining`, also by another proof).
With this replacement the estimate at the end of the excursion
in Section 26 is needed and must stay, against the proposal in the reading of Sections 25 and 26; a proof of about 250
lines is given (piece N17).

## Four places added to the text (24 December)

A later reading of the whole text found four places which say less than they use. Nothing is wrong there, and the
Lean proof is complete at all four. The sentences are now in `paper/proof.tex`; no line number has moved.

| Place (line) | What the text did not say | Added |
|---|---|---|
| `R^{v,d}` for d >= 0 (1589) | at d = 0 the conditioning is on a null event | the process is the Markov process with the transition density given below; at d = 0 it is the limit of the motion conditioned to stay positive up to time t |
| Excursion law (1880) | the disintegration over the maximum is identified for almost every m only | "given H = m" means this version, for every m; the integral over m >= r gives the formula for every r |
| Labels of the beads (1977) | why all labels are recovered simultaneously | labels are distinct; the strong law along geometric sequences of cutoffs with ratio close to one, monotonicity and continuity of the limit give uniform convergence on compact intervals |
| Records (2236) | which carrier the Borel version lives on | the record is a formula in Borel normal forms of the beads which are unchanged by dilations, so it is a Borel function of the chain itself |
