# Numbered statements which are typed and still open

24.9 and 24.10 of `paper/proof.tex`. Nothing in `MoT/` uses them: a shorter argument stands in their place in the proof of 26.1. The body of
an open statement is `sorry`. When a statement is proved, its files move to `MoT/Num/`, where 18.2, 24.7, 24.8, 25.3 and 25.4 are already. The words of 24.8 which
24.9 and 24.10 use are in `MoT/Num/N24_8Def.lean`.

| statement | what it says | definitions | statement in Lean | open |
|---|---|---|---|---|
| 24.9 | the images of the intervals between two seeds, if they are in a cap, are functions of the field there | `N24_9Def.lean` | `MoT.Num.n24_9` in `N24_9.lean` | the whole statement |
| 24.10 | no thin intervals when the two ends merge; the tagged curves are tight | `N24_10Def.lean` | `MoT.Num.n24_10` in `N24_10.lean` | `n24_10_thin` and `n24_10_tight`; the rest is proved from them |

The text of 24.9 was corrected on 24 December 2026, before any proof: the test of the record asks for all open sets of the plane.

The files compile on top of `MoT/` with `lake build MoTNum`, with a warning at each `sorry`.
