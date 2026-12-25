# The table of the whole proof

[`map.tsv`](map.tsv) has one row for each piece of the proof, for both halves: 878 rows, of which 552 are pieces to prove, 159 are
numbered statements of the text or items of the paper, 85 are definitions; 13 are optional, and 69 are outside the main proof (with the reason).
It joins the pieces of the twelve readings in [`reading/`](history/reading/) with the repairs of the second readings.

| Column | Meaning |
|---|---|
| `id` | section and name of the piece in the reading, for example `12.R3`; `6.3` is the numbered statement, `DMS1.4` the item of the paper |
| `half` | 1 = Sections 3 to 16 and 28 to 35 (group L), 2 = Sections 1, 2 and 17 to 27 (group A) |
| `kind` | `anchor` (numbered statement or item), `node` (piece to prove), `def`, `optional`, `out` |
| `uses` | direct prerequisites only, read from the proof |
| `libs` | the main library theorems it rests on |
| `lines` | estimate of the reader; rough |
| `state` | `proved` (743 rows): in Lean, and nothing on which it rests is open; `not needed` (5 rows): not proved as stated, and used by nothing; empty: a definition, or a remark outside the proof |
| `reading` | where the piece is described |
| `note` | written while the work went on (24 December 2026): "in work", "open", "drafts/" there are old, the column `state` is not. `GAP`: something the proof needs and no reading had as a piece; `SHORTCUT`; `BORDER`: the other half uses it. `proved` at a node means that the theorems listed for it are proved without an open premise and that the numbered statements it was planned for are proved; the wording of each node was not compared with its theorems one by one |

**Checked by a script:** every name in `uses` is a row, there is no circle, every item has its proof below it, nothing that is `out` is used.
**Not yet checked:** that no edge and no piece is missing. This needs a reader who compares the table with the text.

Sizes by these estimates, for what the items need: Half 1 about 105,000 lines, Half 2 about 101,000.
