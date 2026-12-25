# Plan

> **Working paper of 24 December 2026.** The plan at the beginning. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../SCOPE.md) and [`OPEN.md`](../../OPEN.md). Step 5 is not finished: see the README.

1. **Map.** Every numbered statement of the text: what it needs, how long its proof is, what the libraries already
   give. From it: an even division, with few statements crossing the border.
2. **Definitions and target statements.** Quantum surfaces, wedges, cones, disks and spheres, boundary length and
   area, the space-filling curve, equality of decorated surfaces up to a change of coordinates, and the 19 items.
   One group writes, the other reads them against the text and against the paper of Duplantier, Miller and Sheffield.
   Then they are frozen.
3. **Blueprint.** The statements in between are written in Lean with their dependencies, checked for truth in the
   extreme cases, and frozen.
4. **Proofs.** Only statements whose inputs are proved are started. Each has one owner. A statement counts as proved when
   `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. No theorem from the literature is assumed:
   what is not in a library is proved here.
5. **Final check.** Build from scratch, the axioms of every statement, the frozen wording, a second run of the kernel.
