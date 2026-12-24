# Corrections to the text

Place, what is wrong or missing, how it is repaired. Lines and numbers are those of `paper/proof.tex`. The full
reports are in `docs/reading/`. No statement has been found false so far.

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
