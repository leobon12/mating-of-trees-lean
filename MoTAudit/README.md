# Comparator pairs

Each folder is one pair for [comparator](https://github.com/leanprover/comparator), which checks with two kernels, nanoda and Lean's own, that a statement written over Mathlib alone is the one which this library proves.
`Challenge.lean` states the theorem with `sorry`; `Solution.lean` proves the same statement from `MoT`; `ChallengeWrong.lean` has one place changed on purpose and must be refused (`comparator-wrong.json`).
`Defs.lean` and `DefsN*.lean` import only Mathlib and copy the definitions of the libraries under their own names; comparator refuses a copy which differs.
- `I1_1`, `I1_2`, `I1_3`, `I1_6`, `I1_7`, `I1_8`: the items 1.1, 1.2, 1.3 (with the exponent), 1.6, 1.7 and 1.8 of `MoT/ItemsA.lean`. `I11_7`, `I14_3`: the numbered statements 11.7 and 14.3 (the density).
- `I23_5_whole_field`: 23.5 for the whole field, not the local sentence which is printed in the lemma. `I23_6`: 23.6. `I1_12_last`, `I1_12_area`: the last sentence of Remark 1.12, and the analogue of its mesh sentences. Other statements have no pair yet.

By hand, after a build of the library: `lake env comparator MoTAudit/I1_8/comparator.json`. The workflow `comparator` runs all pairs, the wrong copy of each first. The `sorry`s of the challenges are meant; no file of `MoT` or `MoTWeld` imports this folder, and `lake build` leaves it out.
