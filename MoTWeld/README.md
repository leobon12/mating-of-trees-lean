# The files in `MoTWeld/`

Two statements of *Imaginary Geometry* II to IV (the Lean library `IGBlueprint`) are about welding quantum surfaces. Their proofs use a large part of the
library `MoT`, so they stand here and not there:

- **76.2** `MoT.Weld.n76_2`: a whole-plane field with a logarithmic insertion is cut by an independent whole-plane curve of weight W. The beads
  exist, both shores have the same length on the time line, and the times of repeated points have length zero.
- **76.3** `MoT.Weld.n76_3`: the readings of the disk and of the thin wedge of weight W; and a thin cone which is cut by an independent whole-plane
  curve is a thin wedge whose shores are welded along the curve.

Both are in [`Nodes76.lean`](Nodes76.lean), are proved completely, and use only the three standard axioms of Lean. [`Comparison.lean`](Comparison.lean)
checks that they have exactly the types of `IGBlueprint.n76_2` and `IGBlueprint.n76_3`. To check, after `./check.sh fetch`:

    ./check.sh build MoTWeld.Comparison
    ./check.sh axioms MoTWeld.Nodes76 MoT.Weld.n76_2 MoT.Weld.n76_3

Nothing in `MoT/` uses these files.
