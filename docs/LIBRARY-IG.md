# What the Imaginary Geometry library gives

`LIBRARY-IG.tsv` has one line for each of the 179 places of `paper/proof.tex` (sha256 8bda2ef1cb47...) where the text
rests on Imaginary Geometry, in the order of the text.

## Columns
- `line`: line in `paper/proof.tex`.
- `statement`: the statement or proof in which the line stands, with its printed number.
- `node`: node of the library (`none` if the need has no node).
- `state`: state of that node in `docs/nodes.tsv` (`strict` = proved, `open`, `no node`).
- `answer`: **Y** the node states what the place needs; **W** it states it in a weaker or changed form; **P** the fact
  is needed inside an argument and no statement of the node gives it; **N** nothing is asked of the library (a line of
  the DMS source, a definition or convention, or an argument that the text writes out itself).
- `source` (only for P): a lemma and its file; `with work: ...` (lemmas are there, something must still be added);
  `not found: ...` (at least one part was not found; what is there is named too). `IGBlueprint/...` is the blueprint;
  `InteractingSLE/...` is the SLE library that it imports.
- `not_needed`: `yes` for places that fall away (see below).
- `note`: the edition lines that the text cites there, what is needed, and hypotheses or gaps.

## Counts
| answer | all | not needed | still needed |
|---|---|---|---|
| Y | 78 | 10 | 68 |
| W | 3 | 0 | 3 |
| P | 72 | 15 | 57 |
| N | 26 | 1 | 25 |
| total | 179 | 26 | 153 |

States: 145 strict, 26 open, 8 without a node. The 57 P places still needed: **23 lemma, 24 with work, 10 not found at
least in part.**

**No place still needed waits for an open node.** All 68 Y and all 3 W are under proved nodes. The open nodes in the
table are 76.2, 76.3, 76.4 and 76.5: six places there are N, because the text writes the argument out itself, and one is
P and elementary (line 3559).

## The ten not found, at least in part
1. line 1795 (Section 4, after Lemma 4.1): squared Bessel entrance and killed motion for δ>0, killing for δ<2.
2. line 2935 (Section 7, before Lemma 7.2): stationary gap: reversibility, independent uniform phase, no isolated collisions.
3. line 3559 (proof of Theorem 9.1): a uniform level on [N,2N] absorbs a random shift (elementary).
4. line 4599 (Section 12, before Lemma 12.1): Jacobi diffusion: pathwise uniqueness, contraction, zero occupation.
5. line 5786 (proof of Lemma 15.1): change of target for the weights of the text.
6. line 7922 (Section 18, after Lemma 18.2): the cut at given original capacity is a stopping time in the side chart.
7. lines 7573 and 7666 (proof of Lemma 18.2, node 25.5): the strip estimate as a statement of its own. The comparison to
   which it leads is a lemma.
8. lines 8348 and 9131 (proofs of Lemma 19.2 and Theorem 21.2, node 36.2): attachment and confinement for K'≥8. For
   4<K'<8 there are lemmas, with work.

## Why 26 places are not needed
The reversal statement (node 76.6) is proved in the library. So the text's own argument for it, lines 6746-7074 of
Section 16, need not be formalized; only its conclusion is used later.

## Limits
- The states are those of commit 5d4676e78f37 of Imaginary-Geometry-dev. Its full build is still to come; on `main`
  356 nodes are proved since 24 December, 07:18 UTC.
- The table was made by reading. No use in the text was compiled against a lemma. "Lemma" means: a reader found a proved
  statement that says what the place needs; the hypotheses were not all compared a second time.
- "With work" is the judgement of one reader; no size is estimated.
- The one `not looked up` in `source` is at a place that is not needed.
