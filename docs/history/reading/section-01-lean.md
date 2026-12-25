# Section 1 in Lean: words, statements and plan of the proof

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

Nothing of the text is proved. The statements are written and tested, and the proofs are planned as 22 nodes with Lean statements.

## 1. Files (`MoT/`, all built)

| File | Content |
|---|---|
| `TopDefs` (100 lines) | the words, Mathlib only |
| `TopStatements` (76) | `prop_1_1`, `lemma_1_2`, `theorem_1_3` (`sorry`); `item_1_6`, `item_1_7`, `item_1_8` follow from them in one line each |
| `TopTest` (235) | tests, proved, standard axioms only |
| `TopMoore` (237) | nodes of 1.1 (`sorry`), and `prop_1_1_of_nodes` |
| `TopExc` (173) | nodes of 1.2 and 1.3 (`sorry`), and `lemma_1_2_of_nodes`, `theorem_1_3_of_nodes` |

The three `_of_nodes` theorems contain no `sorry` themselves. They only check that the nodes fit together; delete them if you do not want them.

## 2. Choices in the statements

- **Sphere**: `S2 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`; "is a sphere" is `Nonempty (X ≃ₜ S2)`; quotients are `Quotient r` with Mathlib's quotient topology.
- **Excursion of duration T** (`IsBrownianExcursion`): almost surely continuous on `[0,T]`; finite dimensional laws are those of the norm of `B_t - (t/T) B_T`, `B` three independent `IsBrownianReal`. This is the text's "usual definition". Positivity and the zeros at the ends are not assumed.
- **The pair**: two such processes, independent as random paths (`IndepOn`). So "planar excursion" here means two independent one-dimensional ones, as in DMS §1.3. It is NOT the cone or quadrant excursion of 2.6 (the draft on cone times).
- **C**: "almost surely, for every C with X+Y < C on [0,T]", so C may be random.
- **Relation** (`matingSetoid`): `EqvGen` of "on one vertical, or on one horizontal segment under x, or on one above C-y", on the closed rectangle.
- **1.7**: the map sends t to the class of `(t, X t)` and also of `(t, C - Y t)`; that both points lie in the rectangle is part of the conclusion.
- **1.2**: "at most three verticals" is stated for every nondegenerate horizontal at an interior height, not only the maximal ones. This is formally stronger and has the same proof.
- **1.1 / 1.8**: the hypothesis "no class is the whole sphere" is kept as printed. It is superfluous: with one class the quotient is a point and the complement is empty, so both sides fail.

No hypothesis was added to the text. I found no error in Section 1.

## 3. Tests (`TopTest`)

- `exists_independent_excursions`: the hypotheses of 1.2, 1.3, 1.6, 1.7 can be met, for every T.
- `excursion_zero_left`, `excursion_zero_right`: the definition gives 0 at both ends.
- `bot_test`: for equality, the hypotheses of 1.8 hold and the quotient is a sphere.
- `equator_test`: collapsing a great circle meets the hypotheses of 1.8 and its class separates. So the right side is not automatic.
- `tent_test`: for the dependent pair x = y = tent the first clause of 1.2 fails (the class is a loop). So independence is really used.

`0 < T` is needed: for T = 0 the rectangle is a segment.

## 4. What exists (all names checked in Lean)

| Subject | Name | File |
|---|---|---|
| Janiszewski on the sphere `OnePoint ℂ` | `IGBlueprint.Lib.N11_4Rba.jan_join`, `IGBlueprint.Lib.N47_2Fin.jan_sph` | `N11_4RbaTop`, `N47_2FinStb` |
| Janiszewski, plane | `QuantumZipper.CA.Topo.janiszewski` | `Proofs/Complex/TopoJaniszewski` |
| Eilenberg's criterion | `hasLogOn_of_not_separates`, `not_separates_of_hasLogOn` in `QuantumZipper.CA.Topo` | `Proofs/Complex/TopoEilenberg` |
| Logarithm on a simply connected space | `IGBlueprint.Lib.N77_4Exchange.exists_log` | `N77_4Exchange` |
| Plane domain with no bounded complementary component is simply connected | `InteractingSLE.isSimplyConnected_of_forall_not_isBounded` | `Foundations/Topology/SimplyConnected` |
| Schoenflies | `InteractingSLE.schoenflies_plane` | `Foundations/Topology/Schoenflies/Plane` |
| Jordan | `InteractingSLE.Foundations.Jordan.jordan_curve_components_complex` | `Foundations/Topology/Jordan` |
| Theta curve | `InteractingSLE.Foundations.ThetaCurve.*`, `LQGMetric.Topo.Crosscut.theta_sep` | `ThetaCurve`, `CrosscutTheta` |
| Simple paths in plane domains | `IGBlueprint.Lib.N77_5FinFst.open_path` | `N77_5FinFstRerAcc` |
| `OnePoint V ≃ₜ sphere` | `onePointEquivSphereOfFinrankEq` | Mathlib |
| Preimage of a connected set under a closed map with connected fibres | `IsPreconnected.preimage_of_isClosedMap` | Mathlib |
| Planar Brownian motion misses points | `InteractingSLE.IsPlanarBrownian.ae_ne_of_ne` | `Foundations/Brownian/Polar` |
| Existence of Brownian motion (used in `TopTest`) | `QuantumZipper.BMExist.exists_isBrownianReal_stdP` | `Proofs/Probability/BMExistence` |
| Markov property, integrated form | `QuantumZipper.Williams.markov_fixed` | `Probability/Williams/Markov` |
| Path laws from finite dimensional laws | `QuantumZipper.Williams.map_eq_of_forall_finset` | `Probability/Williams/PathLaw` |
| Time reversal of Brownian motion | `QuantumZipper.Thm14FromThm13.isBrownianReal_revBM` | `Thm14/FromThm13` |
| Maximum of a bridge | `LQGMetric.KilledHeat.measureReal_bridge_max_ge` | `Field/KilledHeatRefl3` |

**Not found** in the index or in the IG folder: Moore's theorem; any characterization of the sphere; "a path contains an arc"; union of two continua with disconnected intersection separates; metrizability of a quotient of a compact metric space by a closed relation; law of a killed Brownian motion or of the 3-dimensional Bessel process; reflection at the running minimum.
Distinct values of the local minima of Brownian motion were not found in the libraries which this project uses; E6 is planned without it.

## 5. Moore's theorem: the proof

**Idea.** Call a space *sphere-like* if it is compact, metrizable, connected, locally path connected, has more than one point, no point cuts it, simple closed curves separate it, and Janiszewski's property holds: if A, B are closed, A∩B is connected and neither separates a from b, then A∪B does not. Janiszewski's property passes to Moore's quotient at once, because preimages of connected sets are connected. Then any two sphere-like spaces are homeomorphic. Schoenflies is not needed, and no shrinking of the decomposition is needed.

| Node | Lean name | Lines | Needs |
|---|---|---:|---|
| M1 | `sphereLike_quotient`, `isConnected_compl_point` | 500 | M2 |
| M2 | `union_separates` | 450 | – |
| M3 | `exists_arc_of_path` | 400 | – |
| M4 | `arc_off`, `local_access`, `jordan`, `exists_crosscut`, `theta` | 1100 (two workers: a–c, d–e) | M3 |
| M5 | `separate` | 700 | M4, M6 |
| M6 | `exists_tame_arc` | 500 | M4 |
| M7 | `absorb`, `exists_tiling` | 500 | M4 |
| M8 | `exists_small` | 300 | M5, M7 |
| M9 | `copy`, `match_two` | 600 | M4 |
| M10 | `homeomorph` | 450 | M7, M8, M9 |
| M11 | `compl_connected_of_sphere` | 200 | – |

About 5700 lines. All statements are fixed, so all nodes can run at once. The line numbers are estimates by judgement.

**M1.** The quotient is compact Hausdorff (closed relation) and second countable (closed map from a compact metric space), so metrizable. Off A, a and b are joined exactly when points above them are joined off the preimage of A. Path connected neighbourhoods: images of components of open saturated sets. Janiszewski: `jan_join` through a homeomorphism `S2 ≃ₜ OnePoint ℂ`. `sep`: write J as two arcs with common ends p, q; their preimages are continua which meet in two disjoint closed classes; use M2.

**M2.** Suppose the complement of A∪B is connected (first case: not empty). Put a point of it at ∞. Let A∩B = P ⊔ Q, closed, disjoint, nonempty, and u : A → [0,1] continuous, 0 on P and 1 on Q. Let f = exp(2πiu) on A, f = 1 on B. Extend f by Tietze to a neighbourhood of A∪B without zeros. Between A∪B and this neighbourhood there is a simply connected domain: join the rest of the sphere inside the connected complement by a compact connected set, and take the component of the complement of that. There f has a logarithm L. L-2πiu is constant on A, L is constant on B; compare on P and Q: contradiction. Second case, A∪B is the whole sphere: put at ∞ a point off B. On ℂ the function f has a logarithm. Near ∞ we are in A, so L-2πiu is constant on the connected set {|w|>R}; so L extends continuously to ∞, and the same comparison applies.

**M3.** Among closed F ⊂ [0,1] with 0,1 ∈ F such that γ has the same value at both ends of each gap of F, take a minimal one (Zorn, compactness). By minimality γ(s)=γ(t) with s<t in F only for the ends of a gap. A continuous nondecreasing function of [0,1] onto [0,1], constant exactly on the closed gaps, gives the parameter of the arc.

**M4.**
(a) An arc A separating a, b: by Janiszewski one of its halves separates them (they meet in one point). Go on; the pieces shrink to a point x. But a, b are joined by a compact connected set off x.
(b) Let O' ⊂ O be open around x, I ∋ x an open arc of J = ∂W with closure in O'. Apply Janiszewski to J and (J∖I) ∪ (X∖O'), whose intersection J∖I is an arc. Two points of W in a small connected neighbourhood of x are separated by neither, so not by J ∪ (X∖O').
(c) `sep` gives at least two components. If the frontier of a component W missed a point of J, it would lie in an arc of J, which would separate W from another component, against (a). At most two: let c be a crosscut of W₁ from p to q, J₁, J₂ the arcs of J, a ∈ W₂, b ∈ W₃. The connected set W₂ ∪ (J₂ without ends) ∪ W₃ misses J₁∪c; likewise with 1 and 2 exchanged. (J₁∪c)∩(J₂∪c) = c, so J∪c does not separate a, b, but J does.
(d) From (b): a chain of shorter and shorter paths in W converges to p; same for q; then M3. (For the crosscut in (c) any two accessible points are enough: a path from W to a near point of J, stopped at its first hit.)
(e) Let V be the other side of J. By (c) for J₁∪c, let U₁ be the side which does not contain V ∪ J₂; similarly U₂. They are components of W∖c and differ, since their frontiers differ. A third component would contradict Janiszewski for J₁∪c and J₂∪c.

**M5** (the heart). Let J = ∂W, V the other side of J.
1. *Small sets have small holes*: for each ρ' there is η with: all points at distance ≥ ρ' from a lie in one component off the closed η-ball at a (no point cuts X; compactness).
2. If A meets J, add to A the short arc of J spanned by A∩J. So A∩J is empty or a short arc or a point. Same for B. A and B stay small and apart.
3. If A misses J, join A to J off B by an arc α which meets A and J once each (possible by 1, as J has points far from B); A' = A∪α. By Janiszewski and (a), A' does not separate B from far points of J. So B can be joined to J off A' in the same way; B' = B∪β.
4. Now A'∩J and B'∩J are disjoint, connected and nonempty. Let I₁, I₂ be the two arcs of J between them. Take p' and q' in W near a point of I₁ and one of I₂. Neither A' nor B' separates p' from q' (go through V). The closed set V∪J does not (its complement is W). Its intersection with A' is A'∩J, and (V∪J∪A')∩B' = B'∩J. Janiszewski twice: p' and q' are joined in W off A'∪B'.
5. By M6 there is a tame arc in the connected open set made of this component and small neighbourhoods of the two points of J. The part between its last point on J near I₁ and its next one near I₂ is a crosscut c. By (e) A' and B' lie on different sides, being connected and off c.

**M6.** "Joined in O by a finite chain of pieces, each inside the graph or with interior off the graph" is an equivalence relation on O with open classes: near a graph point x, a path from y to x inside a small neighbourhood is stopped at its first hit of the frontier of the face, then follow the frontier. A chain contains an arc: add the pieces one after the other, cutting at the first point of the old arc on the new piece.

**M7.** The pieces of c off the graph are finitely many crosscuts of faces. Add them one at a time by (e). First tiling: two arcs p to q, the second avoiding an inner point of the first, contain a simple closed curve; then (c).

**M8.** One face W at a time. By (b), its closure is covered by finitely many closed connected subsets of diameter ≤ η. For each pair at distance ≥ ρ take the crosscut of M5 for the tiling reached so far, and absorb it (M7). A new face meets no such pair, so its diameter is ≤ ρ+2η. The η of M5 depends only on W, not on the tiling. This is why the many crosscuts may cross each other and the induction ends.

**M9.** A crosscut c of W from p to q is copied by a crosscut of σ(W) from g(p) to g(q) (d); extend g over c; the new faces correspond by their frontiers (e).

**M10.** Start with M7' and M9'. Refine alternately in X and in Y (M8), copying to the other side (M9), so that the diameters in both tend to 0. Let G be the set of (x,y) such that at every stage some face closure contains x and the corresponding one contains y. It is compact, and projects onto X and onto Y (compactness). If (x,y), (x,y') ∈ G and the two faces differ at some stage, x is on the graph, and g(x) lies in both face closures in Y; so y = y'. By symmetry G is the graph of a homeomorphism.

**M11.** X∖{point} is connected; the preimage of a connected set under the quotient map is connected.

## 6. Lemma 1.2 and Theorem 1.3: nodes (`TopExc`)

| Node | Lean name | Lines | Proof |
|---|---|---:|---|
| E1 | `excursion_pos` | 250 | bridge to Brownian motion as in E2; two coordinates form a planar motion, `ae_ne_of_ne` from small positive times; other end by E3 |
| E2 | `excursion_ac` | 900 | see below; largest probability node, can be split at "killed motion" |
| E3 | `IsBrownianExcursion.reverse` | 150 | the reversed bridge is a bridge (Gaussian covariance) |
| E4 | `sub_runningMin_law` | 600 | kernel p(y-x)+p(y+x), from `markov_fixed` and the reflection principle |
| E5 | `no_common_oneSidedMin` | 700 | E2, E3, E4, `ae_ne_of_ne`; four cases of sides, rational intervals |
| E6 | `at_most_three` | 400 | E2; the difference of the minima over two separated rational intervals has no atom |
| D0 | `GoodPair.lemma_1_2` | 150 | from the definitions |
| D1 | `GoodPair.rel_iff`, `GoodPair.isClosed_rel` | 600 | text; compositions of compact relations |
| D2 | `exists_collapse` | 250 | open rectangle ≃ ℝ², `onePointEquivSphereOfFinrankEq` |
| D3 | `GoodPair.classes` | 500 | no separation: add the at most three verticals to the horizontal one by one by Janiszewski on the sphere (each intersection is one point), instead of the text's disc neighbourhoods |
| D4 | `GoodPair.theorem_1_3` | 300 | D1, D2, D3 and 1.1 |

About 4800 lines, also estimates.

**E2.** (i) A shorter way than the text's density for the step to Brownian motion. On [0,b], b<T, both the bridge and Brownian motion are (Brownian bridge on [0,b]) + (t/b)·(independent centred Gaussian vector in ℝ³), with different positive variances. The two Gaussian laws have the same null sets, so the two path laws do too. (ii) The norm of three-dimensional Brownian motion on [a,b] against one-dimensional Brownian motion: the kernel (y/x)(p(y-x)-p(y+x)), the product telescopes to (last value)/(first value) times the law of the motion killed at 0; path laws from finite dimensional laws by `map_eq_of_forall_finset`.

