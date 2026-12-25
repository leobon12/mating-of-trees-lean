# Dividing the proof between the two groups

> **Working paper of 24 December 2026.** How the two groups divided the work. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../SCOPE.md) and [`OPEN.md`](../../OPEN.md).

> **Change of 24 December.** The last sentence of Remark 1.12 (the Euclidean analogue of Holden and Sun) is **left out of the
> project** (changed again later that day, see below). With it go **23.4, 23.5 and 23.6** and the text between them; nothing
> else in the proof uses them. To keep the halves even, **Section 1 moves to Half 2**.
>
> | | Half 1: §§3–16, 28–35 | Half 2: §§1, 2, 17–27 without 23.4–23.6 |
> |---|---:|---:|
> | numbered statements | 50 | 45 |
> | **expected effort** | **8030** | **7895** |
> | items of the introduction | 1.1–1.5, 1.16–1.19 | 1.6–1.15 |
>
> The text now has 95 statements to prove. 24 items cross the border: 11.6 no longer does, because only 23.5 used it. If the balance turns out
> wrong, 32.1 (effort 259) can still move. The rest of this page is the first proposal, with the counts from before the change.
>
> **Agreed by both groups on 24 December.**
>
> **Second change of 24 December.** Of Half 2, group L takes over **Sections 22, 24, 25, 26 and 27** with 2.C9 to 2.C11 and 2.coneExc; group A
> keeps 2, 17, 18, 19, 20, 21 and 23. The pieces of these sections which group A had proved or begun stay with it: 22.G3, 22.G5, 24.L3, 24.N1 to N4,
> 24.N7, 24.N8, 24.N10, 24.N11, 24.N14, 24.recPot, 24.tagLaw, 25.Fl1, 25.Fl2, 25.Fl8, 25.comp, 26.Tr5a, 26.Tr8, 26.Tr10, 26.rdisk, 27.F1, 27.F3,
> 27.F5, 27.F7, 27.G1, 27.L1. The column `half` of `map.tsv` follows this division.
>
> **Additions to the border** (found by group A): Section 5, marked charts and observation (used by 17, 18, 19.1, 23.3, 24.7), to be frozen in
> step (1); Section 3, comparison of Gaussian fields (17, 20.1, 23.1, 24.8, 24.10), in step (1) with 3.1 to 3.3; Section 2, normalization of the local time (14), with 2.1;
> Section 19, closed disks on area intervals (35.1), and Section 26, area at given perimeter (35), in step (4).
>
> **For the next look at the balance:** the pieces O1 and O2 of the reading of Sections 27 and 28 (1,700 lines) belong to the proof, because the record
> of a forested line is the definition and "determines" is stated for the surface.
>
> **Later on 24 December.** All 98 numbered statements are to be proved, also those which the proof here does not use: 23.4 to 23.6 and the last sentence of
> Remark 1.12 are in work again, and 18.2, 24.7 to 24.10, 25.3, 25.4 were taken by group L. The state is in [`SCOPE.md`](../SCOPE.md).

# First proposal

**In short.** We propose to cut the text into two halves of equal expected effort:

* **Half 1: Sections 1, 3–16 and 28–35** (surfaces, cutting and welding of cones and wedges; at the end counterflow lines and the two-sided zipper).
* **Half 2: Sections 2 and 17–27** (cone times and stable processes; the space-filling curve, the two trees, reconstruction, the disks, the two forests).

Half 2 contains everything the text needs about the contour of node 32.2 and the plane order. So we suggest that **group A takes Half 2 and group L takes Half 1**. Only 25 items of the text are used across the border. Once these are fixed as Lean statements, both groups can work at the same time to the end.

This is a proposal. Please change what does not suit you.

## How we counted

The text has 98 numbered statements in 35 sections, with 10536 lines of proofs. Another 5145 lines of argument stand between the statements, and they have to be formalized too.

**Effort** is measured in lines of text, corrected in three ways:

1. *Not needed:* minus 265 lines in Section 16. The reversal of whole-plane SLE is node 76.6, proved without 76.2–76.5.
2. *Largely in the libraries:* the area and length measures (3.1 and the opening text of Section 3) count 60 %. Statement 18.2 counts 50 % and the text after it 70 %, because of nodes 27.5 and 28.2.
3. *Missing theory which the text only cites:* plus 1870 lines in all. The largest items are the theorem of Moore for 1.1 (350), the Minkowski content of SLE for 23.5 (350), and Poisson measures, stable processes and excursions for Sections 2, 4, 27 and 32 (610).

The line counts and the dependencies come from scripts and are exact, with one limit: a dependency is counted only when the text refers to a statement or a passage by its label. References such as "by Section 5" are not in the count. **The corrections are our judgement**, made before the reading of the text and of the classical theorems is finished. The table therefore also shows the balance without them. Definitions, and the 19 statements of the introduction, are not counted: we draft them and you read them.

## Variant 1 (recommended)

| | Half 1: §§1, 3–16, 28–35 | Half 2: §§2, 17–27 |
|---|---:|---:|
| numbered statements | 53 | 45 |
| lines of proofs | 4988 | 5548 |
| lines of text between statements | 2980 | 2165 |
| lines together | 7968 | 7713 |
| saved by the libraries | −396 | −204 |
| missing theory | +910 | +960 |
| **expected effort** | **8482** | **8469** |
| effort without the missing theory | 7572 | 7509 |
| effort if the missing theory is twice as long | 9392 | 9429 |
| places citing the edition (our count, 76.6 passages left out) | about 95 | about 145 |
| longest chain inside the half | 21 statements | 9 statements |
| items of the introduction (DMS) | 1.1–1.8, 1.16–1.19 | 1.9–1.15 |

**Longest chain in Half 1:** 6.1 → 6.2 → 6.3 → 8.2 → 9.1 → 11.4 → 11.6 → 11.8 → 13.1 → 13.2 → 13.3 → 15.2 → 15.4 → 28.1 → 29.1 → 29.2 → 33.1 → 33.2 → 34.1 → 34.2 → 35.2

**Longest chain in Half 2:** 18.1 → 19.1 → 20.1 → 23.1 → 24.9 → 24.10 → 26.1 → 27.3 → 27.6

**What the libraries give.** *Half 1:* the zipper library gives area, length, change of coordinates and the reverse coupling, all without force points. Beads, cones, disks, spheres and the critical wedge are not there. Imaginary Geometry gives the laws of one, two and three rays and the reversals (among them 5.3, 6.5, 29.8, 29.9, 74.2, 76.6). *Half 2:* Imaginary Geometry gives the contour and the order (32.1–32.3), the cells and fillings (34.3–34.5, 36.2), meetings of rays (27.1–27.5, 28.2–28.4) and the critical chord with its disks (48.x, 49.x, 51.3, 60.x). The hardest place there is 24.8, which uses mostly steps inside proofs of the edition. We found no stable processes in the libraries.

### What crosses the border (25 items, 82 uses)

"T4" means the text of Section 4 outside its numbered statements.

| From Half 1 | Content | Used in Half 2 by |
|---|---|---|
| 3.1 | area and length: existence, scaling, change of chart, moments | T18, T23, 23.5, 24.4, 24.6, 26.1 |
| 3.2 | area of lines and small balls | 17.1, T22, 23.2 |
| 3.3 | the field is a function of its area | T17, 17.1, 23.3, T24 |
| T3 (two places) | notation, equivalence of fields | 17.1, 18.1, T23, 23.5, 24.4, 24.6 |
| T4 | laws of wedges, cones, disks, spheres and beads | 23.2, 23.6, T24, 24.4–24.6, T26 (two places), 26.1, T27 (two places) |
| 4.1 | reversal of a conditioned Brownian motion | T22 |
| 11.1 | zooming in at a boundary point gives a wedge | 17.1, 23.5 |
| 11.6 | a wedge cut into weights w and 2 | 23.5 |
| 12.1 | curves are removable and have area zero | T17, 23.5, 23.6 |
| 15.4 | **cutting and welding of wedges** | 19.1, T27 |
| 16.1 | equal lengths on both sides of the inward cut | T18, 18.1 |
| 16.2 | **cutting and welding of a cone** | 18.1, 19.1, T27 |

| From Half 2 | Content | Used in Half 1 by |
|---|---|---|
| 2.1, 2.2 | local time of a regenerative set; its gaps are a Poisson process | T4, 15.1, 29.2, 32.1, 33.2 |
| 2.4 | the two stable processes of the cone times | 29.2, 32.1 |
| T17 | conventions for the curve | T29 |
| 24.5 | two points chosen on the boundary of a disk | 33.2, 35.2 |
| 26.1 | **the disks cut off are independent quantum disks** | 28.1, 29.2 |
| T27 (two places), 27.1 | the stable process and its looptree | T28, 29.1, 29.2, 32.1, T33, 33.1, 33.2, 35.1, 35.2 |
| 27.3, 27.4, 27.6 | **the critical chord cuts a wedge into two forests** | T28, 28.1, 28.2, T29, 29.1, 33.1, 35.2 |

### Who can start with what, and who waits

* **Half 1 can start at once.** 40 of its 53 statements (effort 6272 of 8482) need from the other half at most the *statements* of 2.1 and 2.2.
* **Half 2 can start at once.** 18 of its 45 statements (effort 2658 of 8469) need nothing from the other half beyond Sections 3 and 4: Section 2, 18.2, 21.1, 22.1, 27.1, 27.2, 27.5 and six of the ten statements of Section 24, among them 24.8. The rest rests mainly on 12.1, 15.4, 16.1 and 16.2.
* **So the border has to be fixed first.** When the 25 items are frozen as Lean statements, everything else can be proved from them, and no group waits for a *proof* of the other. Without this step Half 2 would wait for 15.4, which stands at the end of a long chain, and Sections 28–35 would wait for 27.6.
* On any path through the whole proof the work changes hands at most 3 times.

**Order in which to freeze the border:** (1) 3.1–3.3 and the laws of Section 4, 2.1, 2.2; (2) 12.1, 15.4, 16.1, 16.2; (3) 2.4, 27.1, 26.1, 27.3, 27.4, 27.6; (4) 4.1, 11.1, 11.6, 24.5 and the conventions of 17 and 27. The group which will *use* a statement should read it before it is frozen.

**If the balance turns out wrong**, three pieces can move at little cost:

* Section 1 (effort 452) is linked to nothing else in the text.
* 23.4–23.6 (effort about 1000 with their text) serve only the additional parts of DMS 1.12, and nothing later uses them. They should come last; whoever is finished first takes them.
* 32.1 (effort 259) needs only Section 2 and the beginning of Section 27.

## Variant 2

Half 1 = Sections 6–16 and 27–35. Half 2 = Sections 1–5 and 17–26. The contour is in Half 2 again; now the foundations are there too, and all of the forests and the zipper are in one hand.

| | Half 1: §§6–16, 27–35 | Half 2: §§1–5, 17–26 |
|---|---:|---:|
| numbered statements | 52 | 46 |
| lines of proofs | 5490 | 5046 |
| lines of text between statements | 2766 | 2379 |
| lines together | 8256 | 7425 |
| saved by the libraries | −265 | −335 |
| missing theory | +550 | +1320 |
| **expected effort** | **8541** | **8410** |
| effort without the missing theory | 7991 | 7090 |
| effort if the missing theory is twice as long | 9091 | 9730 |
| places citing the edition (our count) | about 100 | about 145 |
| longest chain inside the half | 21 statements | 9 statements |

**Longest chain in Half 1:** the same as in Variant 1.
**Longest chain in Half 2:** 3.2 → 3.3 → 18.1 → 19.1 → 20.1 → 23.1 → 24.9 → 24.10 → 26.1

**What crosses (27 items, 91 uses; in brackets the number of uses).** From Half 1: 11.1 (2), 11.6 (1), 12.1 (3), 15.4 (1), 16.1 (2), 16.2 (2). From Half 2: 2.1 (5), 2.2 (2), 2.4 (3), 2.6 (1), T3 (3 and 1), 3.1 (11), 3.2 (4), 3.3 (5), T4 (17), 4.1 (3), T17 (2), 19.1 (3), T19 (1), 19.2 (1), 21.2 (3), 23.3 (1), 24.5 (3), 25.1 (4), 25.2 (1), 26.1 (6).

*For it:* Sections 27–35 stay together, so the forests are defined and used by the same group. *Against it:*

* Its balance depends on our guess for the missing theory. Without that guess the halves differ by 12 %; in Variant 1 by less than 1 %.
* Half 1 needs almost everything in Sections 3 and 4 from the other group. Only 10 of its 52 statements (effort 1727) are free of the other half at the beginning.

## Why not by subject

We also tried to give one group the curves and maps and the other the probability. With equal halves this gives 46 crossing items with 111 uses, and the work changes hands up to 12 times on one path. Each group would wait for the other again and again.

## Recommendation

**Variant 1, with Half 2 for group A and Half 1 for group L.** It is even with and without our corrections, it has the fewest crossings we found among the even divisions along sections that keep Sections 17–21 together, both groups can start at once, and it meets your wish about the contour.

To be agreed:

1. Does Half 2 suit your eleven writers?
2. Who writes the common tools which both halves use? Our suggestion: Poisson measures and the laws of beads in Half 1, stable processes and their strong Markov property in Half 2.
3. The border is frozen in the order above, before proofs start on what depends on it.
4. The effort is looked at again when the lists of gaps and of missing classical theorems are complete, and once more halfway. The three movable pieces then make up the difference.
