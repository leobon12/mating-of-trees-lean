# Sections 21 and 22

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

*Reader's report. Everything was checked by hand (reading and re-deriving). Nothing is proved in Lean here; one Lean run only confirmed the statements of `janiszewski`, `compact_exists_isClopen_in_isOpen`, `isClosed_treeRel` and Baire's theorem; the other library names were found by search. Paths without folder
are in `paper/parts/`; "ed." is a test file; library names are in IGBlueprint unless another library is named. k = γ², K = 16/k, λ = `lam k`,
P = `period k` = (4−k)λ.*

## 0. Verdict

1. **True?** Yes. 21.1, 21.2, 22.1, 22.2 and the running text of §22 are true as written, for all k in (0,4), with k = 2 (K = 8, d = 0) and k = 8/3 included.
2. **Errors:** none in a statement or a calculation. **Gaps without repair:** none.
3. **Gaps with repair:** nine, table 1.1. The largest: statements about the *intrinsic* half are proved only inside the proof of 21.2, partly by reference to
   the inside of proofs of the edition, but are used in §§22, 24–28, 37 (G4, G5). They must become numbered statements (nodes H1, H2, C1).
4. **21.1 is not sharp:** the true bound is N = ⌈k/(2(4−k))⌉, not 2N−1; the later sections use only "finite".
5. **Shorter proofs found** for four of the five hard passages (section 2): the sheet calculation of 21.1, the path space argument, the lifts to the intrinsic
   half, and residual times = simultaneous records. For the comparison with Euclidean size (parts 30, 31) I found nothing shorter; it is elementary.
6. **From Imaginary Geometry** little is needed: `n27_5` with `n28_2` (through 18.2), `n28_4`, `n32_1`–`n32_3`, `n34_3`, `n34_4`, `n33_1`, `n38_1`.
   None of 69.2–69.4, 70.1, 76.2–76.5 is touched.
7. **For the 19 items:** 1.9, 1.10, 1.13 need 22.2; 1.11, 1.12, 1.14, 1.15 and the forests need 21.2. **22.2 does not need 21.1 nor 21.2**, only the nodes H1, H2, C1, which rest on 18.1–20.1.
8. **Hardest places for Lean:** O1/O2 (integer between two incoming arcs, addition), F1 (cells of a finite partition), G7 and G8 (uniform tests over charts).
9. **Outside they need:** 2.3, 2.4 and the sector estimates (the reading of Sections 1 and 2), 3.1 with negative moments of *length* (the reading of Sections 3 to 6 A9), 4.1, laws of §4, 17.1, 18.1, 18.2, 19.1–19.3, 20.1 (the reading of Sections 17 to 20).
10. **Size:** 27 nodes, about 12,900 lines (10,500 to 15,000). Nine can start at once (section 3.4).

---

## 1. Check of every line

### 1.1 Gaps, with repair

| No. | Place | What is missing | Repair |
|---|---|---|---|
| G1 | 27, 26–37 | "Take the incoming germ on one of the branches if necessary", "distinct vertices have distinct forward germs": one line for the passage from vertices of the core to passages of rays. A vertex can be a merger, and a ray can run several times through p | Say: choose for each vertex v one ray of the family through v and the visit s with pos s = p which represents v. Two chosen passages with the same outgoing germ merge for ever, so are one vertex. Common *incoming* interval ⇒ `matchedOut` (first clause of `LocalRule`) ⇒ one vertex. If p is a seed, only the leaf itself lies there (a spatial seed has one visit) |
| G2 | 27, 74–129 | The argument is right, but its data (the lift of the third arc after the *second* straightening) need five order comparisons in a cover, with closure cases | Replace by nodes O1, O2 (2.1). This also gives the sharper bound |
| G3 | 28, 101–136 | "Missing one compact totally disconnected set is open dense" is right, but needs polygons, covers with Jordan boundaries and a complete path space; the half-disk version (236–241) needs a cover which is only locally finite | Replace by node T1 (2.2): one application of Janiszewski's theorem, no path space |
| G4 | 28, 174–217 | "by the matching-merger assertion *used in the proof of* Lemma 19.2 (edition 23965–24066, 25190–25218)" is not a citable statement; the continuous realization of the intrinsic tree is a half page of sketch | Not needed. Node H1 (2.3) proves "link ⇒ equal intrinsic image" from contact nullity alone |
| G5 | 29, 16–27 and 31–63 | "These assertions use the intrinsic realization *in the proof of* 21.2"; the equality residual times = simultaneous records is used by 24, 25, 26, 27, 34, 38, 41 for the past, for all rational cuts and for closed ranges, but has no number and is stated for the future at 0 only | Nodes H2 and C1 are the numbered statements, for both directions and all rational times (the reading of Sections 27 and 28's GapD asks for the same) |
| G6 | 28, 98–102 | "joining two if their common regular interfaces approach p" is used with two groups of cells: one needs that *some* pair of cells, one in each group, has regular interfaces tending to p | Finitely many pairs; a sequence of regular points of X∩Y tending to p has a subsequence for one pair. In F3 |
| G7 | 29, 132–148 | five facts of the chordal flow quoted by line numbers inside proofs of the edition | Only two are needed (G6 below): "b_i(1) < y ⇒ β_i(y) not visited up to time 1", from `n38_1`, and the support interval, from `n29_3` |
| G8 | 30, 127–143 | negative moments of the boundary length: "repeat the proof of 3.2" | the reading of Sections 3 to 6's node A9(a) contains it. The passage to a unit band of the lateral field is node G3 |
| G9 | 31, 34–43 | "its center has bounded distance from zero by the second coefficient": the driver, the centre and the zero constant term are fixed in different normalizations | Write g = a(φ − U), φ hydrodynamic for the hull, U the driver; then the support interval [A,B] ∋ U, 0 ≤ B−A ≤ 8, and \|(A+B)/2\| ≤ 4 since the inverse map z + O(1/z) has constant term 0 and 0 is on the hull. Constants in node G1 |

Words of the reviewers: `whole-check.md` (notes on §§21, 22), the referee reports and `response.md` find no further point. An early report (`referee-19`) asked for a stronger
incidence argument; the present proof of 21.2 answers it. The remark in `revisions.md` on a wrong half-circle for an *outgoing* germ concerns an older text;
nodes O1, O2 use incoming germs only.

### 1.2 Section 21, first part (27-offsets)

- **Lines 4–12.** Core, terminal rays: right. inf Z^i over t>0 is −∞ a.s., so every compact piece of the ray of a spatial seed is in a finite tree of the core.
- **Statement.** True. N = ⌈k/(2(4−k))⌉ = ⌈kλ/(2P)⌉; M = 2N−1. Values: k ≤ 8/3: N = 1 (the tree of one colour has never two vertices over one point);
  8/3 < k ≤ 16/5: N = 2; N → ∞ for k → 4.
- **Range of D (131).** For two passages of rays of one colour in one field the difference D is in Pℤ. On the right: D ∈ (−P/2, kλ/2) by `rule` (2λ − πχ = kλ/2, πχ = P/2). D = 0 is a merger,
  so D ∈ (0,kλ/2) ∩ Pℤ, N − 1 values. Right, also when kλ/(2P) is an integer (strict end).
- **Sign convention (52–56).** Lift + 2π ⇒ offset − P: agrees with the library (`n27_2`: b.offset − a.offset + (n−m)·`period`).
- **Order in the cover (89–129).** Re-derived; every one of the five comparisons is right, also the exclusion of −π and 2π (points off B are dense in C, since C and B share no interval).
- **Sharp bound.** With exact addition of the differences (2.1) the passages p₁,…,p_n at p are in a linear order with D(p₁,p_n) ≥ (n−1)P and D(p₁,p_n) < kλ/2. Hence n ≤ N.
  Test: for *one* whole-plane ray `n54_2` has multiplicity ≤ `sourceMax k r` = ⌈2·`lp k`/r⌉, the same kind of count.

### 1.3 Section 21, second part (28-fibers)

- **17–27.** Classes of ∼_i have at most three times. With four times the two in the middle are *distinct strict-or-weak local minima of equal value* in disjoint rational intervals; excluded a.s. Right.
- **29–39 cells.** Right. "Closure of its interior" needs: spatial visits are dense in time and unique (18.1, 17). "Point off all cut frontiers is inside one cell" uses `n32_2` (past ∩ future = frontier).
- **41–56 exceptional set.** Right: contacts of two rays contain no arc (`n28_4`, `n29_11`, last clause of `LocalRule`), and it is a countable union of compact sets, each in a simple arc.
- **58–70.** Right: exactly two cells at a regular point, both incident, on the two sides.
- **72–96 link.** Right: h_v = Z^i_x − ν[x,v]; a < x < b are the ends of {Z^i > h_v} around x. Both are finite. They lie in *different* cells, because the cut x is between them, and in no third cell.
- **98–136 connected graph.** Right; replaced (G3, G6).
- **138–146 limits of links.** Right: h_v stays bounded, Z^i → −∞ along both ends, so times stay in a compact set; the relation is closed (`isClosed_treeRel` in `MoT/SfcTree.lean`).
- **148–162.** Right. Order of quantifiers is important and right in the text: finiteness first, then cuts between all visits (which depend on the sample; there are countably many finite sets of cuts, so one null set is enough).
- **164–217 (⇐) in the half.** True, proof sketchy (G4).
- **219–260 (⇒) in the half.** Right. The point with K ≥ 8: closed half-plane, time end ∞ omitted. At a pinch: the end time of each incident bead; no incident bead: one residual time.
- **263–276 measurability.** Right (projection along compact sets of a closed set is closed). A countable union over chain lengths does the same without any bound on the fibre.

### 1.4 Section 22, thin half 2 < k < 4 (29-records 29–63)

- θ = arccos(−r), p = π/θ, claim p = 4/k ⇔ θ = πk/4 ⇔ r = −cos(πk/4). Right.
- Residual ⇒ record, record ⇒ residual: true. The second uses: two *distinct* simultaneous records have different pairs of values, by planar polarity after a rational time. Right.
- Index of the area subordinator β = 1 − 2/k, in (0,1/2). P(range hits [1,1+ε]) ≍ ε^{1−β} = ε^{2/k}. Recomputed with the overshoot density ∫₀¹ x^{β−1}(1+v−x)^{−1−β}dx ≍ v^{−β}. Right.
- Upper: the two heights H_i = Z^i_1 + b_i(1) must be ≤ the maximal increment on [1,1+ε]; independent; P(H₁,H₂ ≤ u) ≍ min(1,u^p). Gives ≤ Cε^{p/2}. Hence p/2 ≤ 2/k < 1, i.e. θ > π/2, and only *then* 2.3 may be used for the lower bound. The order is right.
- Lower: ≥ cε^{p/2}. Right. So p = 4/k.

### 1.5 Section 22, 0 < k ≤ 2 (29-records 65–188, 30, 31)

- d = (2−k)/γ ≥ 0, q = (K−4)/2 = 8/k − 2 ≥ 2, (Epower): right, also with 1 ≤ Z^i_1 ≤ 2.
- **Geometry (100–148).** True. Only a small part is needed (2.5).
- **(cap):** |a| ≤ diam A ≤ 4|a|, |b−v| ≤ 2|a|; hull diameter ≤ span ≤ 8·diameter: right (doubled hull has capacity span/4; diameter of the doubled hull ≤ 2·diameter of the hull).
- **Lemma 22.1:** generator, h = [y(1−y)]^{1−4/K}, 𝓛h = −qh, the extra term diverges at the ends since α(1−4/K) < 1, tilted drift (K/2−1)(1−2y), equation for the mean m′ = (K/2−1)(1−4m) − (K/2)m: all recomputed. Valid for every K > 4. In the map "used by 0", but the text of 30 and 31 uses it three times.
- **(xmoment):** exponent γud/2 + (γu/2)²: right (E e^{aR_t} ≤ C(1+t)^C e^{(ad+a²)t}, a = γu/2, variance rate two).
- **(tiltpassage):** d² + 4q = (6−k)²/k; ((6−k)−(2−k))/(2γ)·(2/γ) = 4/k. Right, also for d = 0.
- **Lower bound (188–255):** right. On success the area c₁ is visited before ±x is hit, and the lengths to ±x are < δ, so b_i(c₁) < δ.
- **(condsize), (testpos):** right. Edge estimates: |Y_n| ≤ Cn^{−1/3}, tests n^{−2}, edge layer min(ε, ε^{−1}n^{−2}), sum O(ε^{1/3}). The probability 1/4 is safe at d = 0, where P(X_*(T) > M) → 1/2.
- **Conclusion:** γud/2 + (γu/2)² = q has the positive root u = 4/k. Right. α < 1 first, then δ → 0.
- **22.2.** Right. σ² is the constant of 19.3 in the quantum clock; it is *not* computed here and nobody needs it. The remark at k = 1 is right: 1.13 needs 2 < k < 4.

---

## 2. The shortest valid way

### 2.1 21.1 without charts of charts
Two incoming arcs α, β ending at p, with no common arc near p, β on one side of α (this is part of 18.2). On {(u,v): α(u) ≠ β(v)} there is a continuous lift W of arg(β(v) − α(u)): look in the chart where α is flat. Fix it by W(u,end) = θ_α(u) (chosen lift of the secant of α towards p).
Then W(end,v) = θ_β(v) − π − 2πJ with an integer J = J(α,β). It is fixed by *one* path (u₀,end) → (u₀,v₀) → (end,v₀) with α(u₀) ∉ β, β(v₀) ∉ α, and it does not change under an orientation-preserving homeomorphism,
because the lift `PairLift` of the divided difference is symmetric and additive. Put D(α,β) = C_β − C_α + P·J(α,β). In the chart where β is flat, α on the left lies in the closed upper half and γ on the right in the closed lower half,
so arg(γ − α) stays in [−π,0], and this is an explicit W (if α is not on one side of γ there is nothing to compare; by 18.2 it always is). Hence **D(α,γ) = D(α,β) + D(β,γ) exactly**, for α left of β left of γ. No third straightening, no closure cases.

### 2.2 One compact set instead of path space
Let D be a small open disk around p which misses the non-incident cells; X, Y the unions of the two groups of cells in D. They are relatively closed and cover D. Z = X ∩ Y is contained in ⋃E_n (compact, totally disconnected).
D is homeomorphic to ℂ, and Z ∪ {∞} is a compact set, a countable union of compact totally disconnected sets. *Such a set is totally disconnected:* a connected compact C in it with more than one point has by Baire an open part inside one E_n, and E_n has small
sets that are open and closed; one of them is open and closed in C. *A compact totally disconnected set does not separate ℂ:* cut it into finitely many disjoint compact pieces of small diameter and unite by Janiszewski (`QuantumZipper.CA.Topo.janiszewski`,
QZ `Proofs/Complex/TopoJaniszewski.lean:34`). So D∖Z is connected, but it is the disjoint union of the open sets D∖Y, D∖X, both not empty since the cells are closures of disjoint interiors. Contradiction. The same lemma serves the half-disks: an open half-disk is also homeomorphic to ℂ.

### 2.3 Equal scalar class ⇒ equal intrinsic image, by levels
Let 0 ≤ s < t be consecutive in one class of ∼_i, level h, x ∈ (s,t) a spatial time, Z^i_x > h. For almost every h′ in (h, Z^i_x) the vertex on the ray of x at level h′ is not on the walls (contacts have length zero, 18.1; it is before the merger with the wall since h′ > h ≥ min_{[0,x]}Z^i).
Let (a′,b′) be the component of {Z^i > h′} around x. Then η(a′) = η(b′) is in an open bead, where the projection π of the intrinsic half is injective: η̂(a′) = η̂(b′). For h′ ↓ h: a′ ↓ s, b′ ↑ t. Continuity gives η̂(s) = η̂(t).
This replaces 28-fibers 172–217 with its three references to the inside of proofs.

### 2.4 Residual ⇒ simultaneous record, by levels
Let u < w be spatial times in different beads. If min_{[u,w]}Z^i > min_{[0,u]}Z^i, take a level h′ between them as in 2.3: a′ < u < w < b′ and η(a′) = η(b′) in an open bead B. All visits to B are in its traversal interval, so u, w ∈ B, a contradiction. So min_{[u,w]}Z^i ≤ min_{[0,u]}Z^i.
At a residual time t let u ↑ t, w ↓ t: Z^i_t ≤ min_{[0,t]}Z^i.

### 2.5 0 < k ≤ 2: which geometry is needed
(i) η̂(T) = β_i(x) at the record times T of level −x (node H2). (ii) If b_i(1) < y then β_i(y) is not visited up to time 1. (iii) In the chart of the future at time 1 the two new boundary intervals at the tip have lengths Z^i_1 + b_i(1). The Jordan loop, "connected complement for all intervals",
and "no point is swallowed without being visited" (29-records 100–148) are not used otherwise, neither here nor later.

### 2.6 Weaker statements that are enough
| Statement | Used by | Enough |
|---|---|---|
| 21.1 | 21.2; 40-forest (finite fibres) | "finite, simultaneously for all points" |
| 21.2 plane | 23.3, 23.4, 25, 26, 27 | the equivalence; finite fibres only in 27 |
| 21.2 half | 24, 25, 26, 27 | for the future and the past at all rational times |
| 22.1 | (Epower) comparison | K ≥ 8 only |
| overshoot of the area | p = 4/k | two-sided bound for one interval [1,1+ε] |

### 2.7 Tried, and not shorter
- *Finite fibres from the library alone* (`n55_1` and projections of chords): works for K ≥ 8, not for 4 < K < 8. So 21.1 stays.
- *Area instead of first hit as gauge in 31* (then D₀ ≥ 1 for free): needs area moments up to order 2/k > 1. Not better.
- *Test functions with compact support in the open strip*: the lateral part of the old field is then not controlled at the edges. Keep the text.
- *r from the exponents of the library's double points* instead of 30, 31: the exponents there are for Euclidean size; passing to the quantum clock is what 30, 31 do.

### 2.8 What can be left out for the 19 items
The numbers 2N−1 and 6M; 27-offsets 74–129; 28-fibers 101–128, 174–217; 29-records 100–148 except 2.5; the counterexample at k = 1; the value of σ².

---

## 3. Nodes

*diff.* = difficulty 1–4. Words as in `MoT/Sfc*.lean` (`walk`, `treeRel`, `IsHalf`, `GoodWalks`, `lengthPair`, `quantumCurve`) and section 4. "Typical time" = a time in the
countable set S of 18.1 (rational quantum times and the visits of a dense sequence of marks); a *cut* is a typical time. Standing: k ∈ (0,4), (h, ξ) `Coupled`, η the quantum curve, Z = (Z^L, Z^R) its lengths. "A.s." is always *one* null set, before
all quantifiers which follow. q_i(t) = class of t for ∼_i (the vertex), h(v) = level of a vertex = Z^i_t for t ∈ v.

### 3.1 Section 21

**O1. The integer between two incoming arcs** (diff. 3, 700 lines; pure topology).
*Statement.* An *incoming arc* at p: α: [0,1] → ℂ continuous, injective, α(1) = p, with a continuous secant lift θ_α on [0,1), e^{iθ_α(u)} ∥ p − α(u). Let α, β be incoming arcs at p, α∩β without a common arc, and **β on one side of α near p** (in a flattening of an arc which continues α through p, β is in one closed half-plane).
After shortening there is a continuous W on {(u,v) : α(u) ≠ β(v)} with e^{iW} ∥ β(v) − α(u) and W(u,1) = θ_α(u), and a unique J = J(α,β) ∈ ℤ with W(1,v) = θ_β(v) − π − 2πJ. J is the same for every such W and every shortening. Further:
(b) θ_α+2πa, θ_β+2πb change J to J + b − a; (c) J is unchanged by an orientation-preserving homeomorphism F of ℂ, all lifts being transported by the pair lift L of F; (d) if also α is on one side of β: J(β,α) = −J(α,β) − 1.
*Proof.* Existence of W: in the flat chart β(v) − α(u) is in a closed half-plane without 0, where arg is continuous; transport back by L. Uniqueness of J: points of α off β are dense in α and conversely; choose α(u₀) ∉ β, β(v₀) ∉ α; the path (u₀,1) → (u₀,v₀) → (1,v₀) stays in the domain of W, so W(1,v₀) is determined by W(u₀,1).
(b) is clear. (c) L is continuous on pairs and symmetric; add it to W. (d) W + π + 2πJ is a lift for (β,α). *Without the hypothesis on the side J is not defined*: two crossing arcs give different integers for different (u₀,v₀).
*Uses:* definitions `PairLift`, `Flattening`; `Lib.N30_1FinPairLift.exists_flattening_arc`. *From IG:* no random statement.

**O2. Order and addition for passages through one point** (diff. 3, 400 lines).
*Statement.* k ∈ (0,4), P = (4−k)λ, λ > 0. Let α₁,…,α_n be passages (arcs with p in the interior) through p, pairwise without common incoming arc, each two on one side of each other (α_j lies on one side of α_i near p, `onSide`), C_i ∈ ℝ, D_ij := C_j − C_i + P·J(α_i,α_j) of the incoming parts. Suppose for i ≠ j: α_j right of α_i ⇒ D_ij ∈ (0, kλ/2). Then "right of" is a linear order on the α's; D_il = D_ij + D_jl if j is between i and l; and if D_ij ∈ Pℤ for all i, j, then n ≤ N = ⌈k/(2(4−k))⌉.
*Proof.* Flatten α_j: then α_i is in the closed upper half, α_l in the closed lower half, arg(α_l(v) − α_i(u)) has a lift with values in [−π,0] on the set where the points differ. If θ_j = 0, θ_i ∈ [−π,0] + 2πm, θ_l ∈ [0,π] + 2πn, this gives J_il = n − m, J_jl = n, J_ij = −J_ji − 1 = −m. So J_il = J_ij + J_jl.
No cyclic order: for i→j→l→i the addition at the flat α_j gives D_ij + D_jl + D_li = D_il + D_li = −P by O1(d). Three positive numbers do not have the sum −P. Order p₁ < … < p_n: D₁ₙ = ΣD_{i,i+1} ≥ (n−1)P and D₁ₙ < kλ/2.
*Uses:* O1, `Lib.N27_3.same_side`, `N27_3FinRule.exists_straight`, `flattening_sides`.

**O3. Finitely many vertices over each point (21.1)** (diff. 2, 350 lines).
*Statement.* A.s. for all p ∈ ℂ and both i: the number of vertices v of the core of colour i with e_i(v) = p is at most N. (Enough for all users: is finite.)
*Proof.* G1 of table 1.1: each vertex over p ≠ mark gives a passage of the ray of a mark; for two of them `LocalRule` at fresh representatives (18.2): `sameIn` ⇒ `matchedOut` ⇒ one vertex. Else `rule`: on one side, signed difference in (−P/2, kλ/2). The heights of rays of one colour in one field differ by Pℤ; zero is a merger. The exchange (i,j) gives the other side. O2.
*Uses:* 18.2, 18.1 (`merge`, `single`), O2. *From IG (through 18.2):* a.s. for all pairs of rays of the countable family, of one angle, all integer translates and **all** pairs of visits: `LocalRule k` for fresh representatives: `n27_5`; for k > 8/3 `n28_2` (and, for two rays from one point, `Lib.N28_4Fin.Rk.ae_localRule_all_contacts`).

**F0. Classes of ∼_i** (diff. 1, 300 lines; pure Brownian).
*Statement.* A.s. for both i: (a) each class of `treeRel (coord i Z)` on ℝ has at most three elements; (b) two local minima in disjoint closed rational intervals have different values; (c) Z^i is unbounded below on both sides; for x ∈ ℝ, h < Z^i_x the component (a,b) of {Z^i > h} around x is bounded and a ∼_i b; (d) `treeRel` is closed.
*Proof.* (a) from (b). (b) 1.2-type independence: the reading of Sections 1 and 2 node A5. (c) recurrence, intermediate values.
*Uses:* 19.3, the reading of Sections 1 and 2 A5, `isClosed_treeRel`.

**T1. Totally disconnected sets do not separate** (diff. 2, 350 lines; pure topology, can go to group the separate task on topology).
*Statement.* Let D ⊂ ℂ be open and homeomorphic to ℂ, E_n ⊂ ℂ compact and totally disconnected, X, Y ⊂ D closed in D, X ∪ Y = D, X ∩ Y ⊂ ⋃E_n. Then D∖(X∩Y) is connected; hence X = D or Y = D.
*Proof.* 2.2. Small open-closed sets: Mathlib `compact_exists_isClopen_in_isOpen`.
*Uses:* `QuantumZipper.CA.Topo.janiszewski`, Baire category theorem (Mathlib).

**F1. Cells of a finite partition** (diff. 3, 800 lines).
*Statement.* A.s. for every finite set t₁ < … < t_m of typical times, with cells c_0 = η((−∞,t₁]), …, c_m = η([t_m,∞)): (a) the cells are closed, cover ℂ, each is the closure of its interior, the interiors are disjoint; (b) a point off all `cut η t_j` is in the interior of one cell and in no other; (c) a point of `cut η t_j` is in a cell before and in a cell after t_j;
(d) *regular point* p: p on some cut, not a mark, and all passages at p of the walks `walk k η t_j i` (all j, both i) are one vertex of one colour, which is no merger of these walks. Then there are a neighbourhood U ≅ ℂ of p and exactly two cells which meet U, and U ∩ (union of cuts) is an arc which crosses U.
*Proof.* As in the text. (a): typical visits are dense and unique. (b): `n32_2`, `GoodWalks.frontier`. (d): passages of one vertex share a neighbourhood in their directed traversal; others have positive distance from p; a flattening of the arc; each side is connected and misses all cuts.
*Uses:* 18.1 (`single`, `frontier`, `tails`), `n32_1`, `n32_2`, continuity and properness of η, `N27_3FinRule.exists_straight`.

**F2. The exceptional set** (diff. 2, 400 lines).
*Statement.* In F1 the points of the cuts which are not regular are contained in a countable union of compact totally disconnected sets.
*Proof.* Countably many marks and mergers. Contacts of two colours, and contacts of two different vertices of one colour, are countable unions of sets α(I) ∩ β(J) with I, J compact, α, β injective there and no common arc; a compact subset of a simple arc which contains no arc is totally disconnected.
*Uses:* 18.1, 18.2. *From IG:* two rays of different or equal angles have no common arc except merged tails: last clause of `LocalRule`, `n28_4`, `n29_11`.

**F3. The graph of cells at a point** (diff. 3, 600 lines).
*Statement.* A.s. for every finite partition as in F1 and every p ∈ ℂ that is not one of the cut points: for every division of the cells containing p into two non-empty groups there are s ∈ [t_a,t_{a+1}] in the first and t ∈ [t_b,t_{b+1}] in the second group (closed time intervals, possibly unbounded) with (s,t) ∈ ∼_L ∪ ∼_R and η(s) = η(t) = p.
*Proof.* U a small disk around p without other cells. X, Y the unions of the groups in U; by F1(a) neither is U; by F2 and T1, X∩Y has regular points in every U: a sequence p_n → p, by G6 of table 1.1 all for one pair of cells and one cut x and one colour. The link at p_n: level h_n = level of the vertex at p_n on the ray of x, (a_n,b_n) from F0(c), η(a_n) = η(b_n) = p_n (20.1), a_n < x < b_n, not cuts, so in different cells, i.e. in the two of F1(d).
Properness: a_n, b_n bounded; limits a ≤ x ≤ b, a ∼_i b (closed), η(a) = η(b) = p.
*Uses:* F0, F1, F2, T1, 20.1.

**F4. Theorem 21.2, plane** (diff. 1, 250 lines).
*Statement.* A.s. for all s,t ∈ ℝ: η(s) = η(t) ⇔ s, t are joined by a finite chain of ∼_L, ∼_R. Every η^{-1}(p) is finite (≤ 6N).
*Proof.* ⇐ 20.1. ⇒ p a mark: one visit. Else let t ∈ η^{-1}(p) be not the only visit. Partition with t in a cell of time interval I_n ∋ t, |I_n| → 0, not containing a second given visit; F3 with {this cell} against the others: I_n contains a time of a class which has two elements and lies over p. By O3 and F0(a) there are at most 2N·3 such times; so t is one of them. Finite: put typical cuts between all visits (typical times are dense and are not visits of p). F3 for all divisions = connected graph, each cell has one visit: chain.
*Uses:* F0, F3, O3.

**H1. Links respect the intrinsic half** (diff. 2, 350 lines).
*Statement.* A.s. for every typical a, both directions e, every r with `IsHalf γ h η a e r`: if s ∼_i t, both on the side e of a, then (s,t) ∈ `halfRel η a e` (section 4: equal points of the intrinsic half).
*Proof.* 2.3. Reduce to a = 0, future (17.1; reversal with exchange of colours). *Uses:* F0, 18.1 (`same`, `other`: contact nullity), 20.1; an open bead B: every visit to B is in its traversal interval: `n34_3`, `n34_4` (`singleDisk`, `onDisks`).

**H2. Records are the banks** (diff. 2, 450 lines).
*Statement.* Setting of H1, future of 0. For x ≥ 0 and T ≥ 0 with Z^i_T = −x = min_{[0,T]}Z^i: η̂(T) = β_i(x), the point of the bank i at length x from the start (for a thin half: length summed over the beads, `bankPos`). The map x ↦ β_i(x) is continuous and onto the bank i. Same for the past at 0 with colours exchanged, and all typical a.
*Proof.* For a.e. x the point of the walk W = `walk k η 0 i` at length x has one passage and is on no other wall (18.1), and the first time T_x of the level −x is a visit of it (20.1 and eq. treeheight); the projection is injective over it, so η̂(T_x) = β_i(x). x ↦ T_x is left-continuous, its right limit T_x⁺ is the last record time; take limits. All records of the level −x are ∼_i related, use H1. (β_i is injective: a bead has positive length on each bank. Other visits of β_i(x), which are not records of colour i, exist for 2 < k < 4; by H3 they are chained to the records.)
*Uses:* H1, 18.1, 20.1, laws and lengths of §4 (bank lengths are sums over beads). **This is what §§24, 25, 27, 34, 38, 41 use.**

**H3. Theorem 21.2 in a half** (diff. 3, 700 lines).
*Statement.* A.s. for typical a and e, all s,t on the side e of a: (s,t) ∈ `halfRel η a e` ⇔ s,t are joined by a chain of ∼_L, ∼_R whose times all are on the side e of a.
*Proof.* ⇐ H1. ⇒ It is enough to treat two visits in one closed bead B̄ with traversal [c,d] (K ≥ 8: closed half-plane, [0,∞)). Point p̂ in the open bead: all physical visits are in (c,d); F3 in a disk inside B. p̂ on the boundary: cells = closures in the closed disk of η̂ of the partition intervals of [c,d]; test set = open half-disk near p̂ inside the open bead, homeomorphic to ℂ, T1 applies as it stands; regular points in it are regular points of the plane, the links lie in (c,d), their limits in [c,d] with landing p̂ by continuity of η̂.
The fibre is finite by F4; typical cuts between the visits. At a pinch every visit in a bead with this pinch is chained to the end c or d of the bead, which is the time of the pinch.
*Uses:* F1–F4, H1, `n34_4` (each bead: closed visit times = [c,d], ordered block), `n33_1` (K ≥ 8).

**H4. The relations are Borel** (diff. 1, 200 lines).
*Statement.* For each n the set of (z, s, t), z ∈ C(ℝ,ℝ²), such that s,t are joined by a chain of at most n links (in a fixed closed set I of times) is Borel; for compact time windows it is closed. *Proof.* Projection along a compact set. *Uses:* `isClosed_treeRel`. Used by 23.3 and 27.

### 3.2 Section 22, thin half and Brownian estimates

**C1. Residual times = simultaneous records** (diff. 3, 600 lines).
*Statement.* 2 < k < 4. A.s. for every typical a, for the future: let F_a = {t ≥ a : Z^i_t = min_{[a,t]}Z^i, i = L, R}. Then F_a = [a,∞) ∖ ⋃(open traversal intervals of the beads of the half at a), each open traversal interval is a gap of F_a, and for t ∈ F_a: η̂(t) is the pinch with bank coordinates (Z^L_a − Z^L_t, Z^R_a − Z^R_t). Two different points of F_a have different pairs. The same for the past with colours exchanged (minimum over [t,a]).
Moreover {bank coordinates of points of F_a} is null in each coordinate, and F_a − a is, as a closed set, the closed range of the area subordinator of the wedge of weight 2 − k/2, the label being its inverse local time up to a constant.
*Proof.* 2.4 for ⊂; converse: H2 puts η̂(t) on both banks, a pinch, or a point of a closed bead on both banks, i.e. one of its two ends; this end is residual, so a simultaneous record; then t and this end have the same pair of values (H2, β_i injective), a rational time between them has the same pair of running minima, and the pair (Z after this time) hits a point known before: excluded by polarity. Bead endpoints: beads accumulate at every end. Null: a pure-jump subordinator without drift has a null range.
*Uses:* 18.1, H2, 19.1 (law of the half), §4.3 (beads of a thin wedge), `InteractingSLE.IsPlanarBrownian.ae_ne_of_ne`, F0.

**C2. Overshoot of a stable subordinator** (diff. 2, 300 lines).
*Statement.* S a subordinator with Laplace exponent c₀u^β, 0 < β < 1 (sum of a Poisson process with intensity c₁x^{−1−β}dx ds). There are 0 < c < C with cε^{1−β} ≤ P(closed range ∩ [1,1+ε] ≠ ∅) ≤ Cε^{1−β}, 0 < ε < 1/2.
*Proof.* As in the text: occupation density x^{β−1}/(c₀Γ(β)), compensation formula, ∫. *Uses:* 2.1/2.2 (the reading of Sections 1 and 2, group B), `Lev.IsPoisson`. (β = 1 − 2/k from (dimarea) of §4.)

**C3. Brownian estimates for small minima; p = 4/k for 2 < k < 4** (diff. 2, 500 lines).
*Statement.* Z a `BrownianPair σ r`, θ = arccos(−r), p = π/θ, b_i(t) = −min_{[0,t]}Z^i, H_i = Z^i_1 + b_i(1).
(a) For every t > 0: P(b_L(t), b_R(t) ≤ δ) ≍ δ^p (δ < 1), and the same for {b_L(1), b_R(1) ≤ δ, 1 ≤ Z^i_1 ≤ 2}; P(H_L, H_R ≤ u) ≍ 1 ∧ u^p.
(b) P(F ∩ [1,1+ε] ≠ ∅) ≤ Cε^{p/2} for F the simultaneous records; if θ > π/2, also ≥ cε^{p/2}.
(c) If F is as in C1 with β = 1 − 2/k, then p = 4/k.
*Proof.* (a) the reading of Sections 1 and 2 C3(c), C3(a) for the box; reversal for H. (b), (c) as in the text, in this order.
*Uses:* C1, C2, the reading of Sections 1 and 2 C0, C3, C6. *Note:* (a) is needed for 0 < k ≤ 2 too.

### 3.3 Section 22, 0 < k ≤ 2, and 22.2

**G1. Exterior maps** (diff. 2, 500 lines; deterministic).
*Statement.* (a) A ⊂ ℂ compact connected, more than one point, F(z) = az + b + O(1/z) conformal from {|z|>1} onto the unbounded component of the complement: |a| ≤ diam A ≤ 4|a|, |b − v| ≤ 2|a| for v ∈ A, and Σn|c_n|² ≤ 1 for F(z)/a = z + b/a + Σc_nz^{−n}. So |F(z) − az − b| ≤ C|a|/|z| for |z| ≥ 2.
(b) A half-plane hull with 0 on it, g hydrodynamic, support interval [A,B] of g^{−1}: diam(hull) ≤ B − A ≤ 8 diam(hull), |A+B|/2 ≤ (B−A)/2, |g(z) − z| ≤ C(B−A)²/|z| for |z| ≥ C(B−A).
*Proof.* As in the text. *Uses:* `Lib/KoebeAreaBound.lean`, `KoebeQuarter.lean` (`quarter_le_norm_of_omitted`), `n29_3` (edges), InteractingSLE `HPHull.*` (`CapacityEstimates.lean`). the reading of Section 23 has a node of the same content as (a) (its "weak covering theorem"): make one node.

**G2. Lemma 22.1** (diff. 3, 700 lines).
*Statement.* K ≥ 8 (true for K > 4), q = (K−4)/2, a chordal SLE_K driver U from 0 in ℍ; x > 0, D_t = g_t(x) − g_t(−x) until the first swallowing time of ±x. (a) For 0 < α < 1 there is C_α with P(D reaches c before) ≤ C_α(2x/c)^{αq}, 0 < 2x < c. (b) There is ε₀ > 0, c₁ > 0 with P(D reaches c before, and at that time U − g(−x), g(x) − U ≥ ε₀c) ≥ c₁(2x/c)^q.
*Proof.* As in the text. Without time change: use the functions D^{−q}… directly: (D/2x)^q h(Y) is a local martingale, (D/2x)^{αq}h(Y)^α a supermartingale in capacity time; the time s = log D is needed only to run the mean estimate for (b).
*Uses:* InteractingSLE `SpaceFilling/SwallowBessel.lean` (`stopped_twoPoint_eq`, `dynkinGen_twoPointF`), QuantumZipper `Proofs/Probability/Girsanov/*` (h-transform).

**G3. Negative moments of the length of a band** (diff. 2, 400 lines).
*Statement.* Y the lateral field on the strip S (law `latH`), ν its length on one edge. For every u > 0: E ν([0,1])^{−u} < ∞. *Proof.* the reading of Sections 3 to 6 A9(a) for the mixed field on a half-disk; the lateral field minus this field is continuous on a smaller band with Gaussian tail of the supremum; Hölder. *Uses:* the reading of Sections 3 to 6 A9, A2.

**G4. Small lengths have small distance: (xmoment)** (diff. 2, 400 lines).
*Statement.* h₀ the first-hit field of a thick wedge with drift d ≥ 0 (d = (2−k)/γ), x_{δ,i} the distance from 0 on the bank i of length δ. If λ₀ > 0, u > 0, γud/2 + (γu/2)² < λ₀, then E(1∧x_{δ,i})^{λ₀} ≤ Cδ^u for 0 < δ < 1.
*Proof.* As in the text. *Uses:* G3, norm representation of R^{2,d} (4.1 and its text; d = 0 is the three-dimensional Bessel process).

**G5. Tilt at a last passage** (diff. 2, 350 lines).
*Statement.* T_y the last time at y > 0 of R = R^{2,d}, d ≥ 0, q > 0, d′ = √(d²+4q). E e^{−qT_y} = e^{−(d′−d)y/2}. Under the law with density e^{−qT_y}/E e^{−qT_y}: R up to T_y is R^{2,d′} up to its last time at y, and (R_{T_y+s} − y)_s keeps its law and stays independent of it.
*Proof.* Reversal 4.1 to first passage of Brownian motion with drift; Girsanov, first for hits before n. *Uses:* 4.1. For d² + 4q = (6−k)²/k, y = (2/γ)log(1/δ) + C₀: ≍ δ^{4/k}.

**G6. K ≥ 8: marks not yet visited, and the chart of the future** (diff. 3, 700 lines).
*Statement.* 0 < k ≤ 2, h₀ first-hit field of the future at 0 in ℍ, ζ the chord in it, independent of h₀ as a curve, η̂ its quantum clock. A.s.: (a) for all t ≥ 0 and i and all y in a countable dense set: b_i(t) < y ⇒ β_i(y) ∉ ζ up to time t; β_i(y) ∉ ζ up to t ⇒ b_i(t) ≤ y; swallowed real points are visited, so "not visited" = "not swallowed".
(b) for t = 1: g = a(φ − U), φ hydrodynamic for η̂([0,1]), U the driver, a > 0, maps the rest to ℍ and h₀ to the first-hit field h_* of the future at 1; h_* is independent of (Z_s)_{s≤1} and has the law of h₀; the support interval, seen from 0, consists of two intervals of h_*-length Z^i_1 + b_i(1).
*Proof.* (a) H2 for "⇐"; the other: a.e. bank point has exactly one visit (`n38_1`, first clause, and Fubini with the independent field), it is at the record time T_y, and b_i(t) < y ⇒ T_y > t. (b) `n29_3`; 19.1, 19.3 for the independence; lengths of the boundary arcs: 19.2, treeheight.
*Uses:* H2, 19.1–19.3, 17.1, `n34_3`, `n33_1`, `n38_1`, `n29_3`. *From IG:* for K ≥ 8 and every fixed boundary point, a.s. exactly one visit; the trace up to time t has connected complement (`noHoles`).

**G7. p ≤ 4/k** (diff. 3, 900 lines; may be cut after the field part).
*Statement.* 0 < k ≤ 2. There are c₁, c₃ > 0 with P(b_L(c₁), b_R(c₁) ≤ δ) ≥ c₃δ^{4/k} for small δ; hence p ≤ 4/k.
*Proof.* As in 30-gap 188–255. Field part: under the tilt G5 the two events (lengths up to x less than δ; all disks of radius ρ₀ with centre in a compact set of ℍ have area ≥ c₁) hold with probability ≥ 1/2. Curve part, given the field: G2(b) with D = 1, then an independent piece which fills a disk B₀ ⊂ ℍ inside a half-disk of radius ε₀/2. The map f = centred inverse at the stopping time: Im f ≥ Im, |f(z) − z| ≤ C/|z| for large z (G1), so |f′(iY) − 1| ≤ 1/2 for one fixed large Y, and Koebe distortion along a chain of disks from iY to B₀ gives |f′| ≥ c on B₀ and f(B₀) in a fixed compact set; by Koebe f(B₀) contains a disk of radius ρ₀. (Explicit; no compactness of families of maps.)
*Uses:* G1, G2, G5, G6(a), C3(a), positivity of area (the reading of Sections 3 to 6 A5), `Lib/KoebeQuarter.lean`, `n34_3` (every time interval contains a disk).

**G8. One test for all charts** (diff. 3, 900 lines; may be cut: edge estimates / conclusion).
*Statement.* I ⊂ (0,∞) compact, 𝒢_I = all maps G(z) = log g(e^z) with g = a(φ−U), a ∈ I, φ as in G1(b) with span ≤ 8. H_* the strip field of a first-hit thick wedge, d ≥ 0. For the test φ_T(x,y) = ϕ(x−T)/π: there is T₀ such that for all T ≥ T₀, with probability ≥ 1/4: (G^*H_* , φ_T) > 0 for **all** G ∈ 𝒢_I, where G^*H = H∘G + Q log|G′|. The pairing is over the whole closed vertical section; it is defined as the limit of tests with compact support in the open strip, which exists a.s. for all G at once and depends only on the field G^*H_* on the open strip.
*Proof.* As in 31-comparison 45–119, constants depending on I only. *Uses:* G1, the expansion of `latH` in cosines (§4.1), Brownian suprema.

**G9. The first piece is not small: (condsize)** (diff. 2, 350 lines).
*Statement.* 0 < k ≤ 2, D₀ = diam η̂([0,1]) in the h₀-chart. There are c, c′ > 0 with P(b_L(1), b_R(1) ≤ δ, D₀ ≥ c) ≥ c′δ^p for small δ.
*Proof.* On {1 ≤ Z^i_1 ≤ 2, b_i(1) ≤ δ} (probability ≍ δ^p, C3(a)) and an independent event of probability ≥ 0.99 for h_*, the scale a is in a fixed I (G1, G6(b)). With G8, probability ≥ 0.24 independent of the first event. But G^*H_* = H₀(· + log D₀) and averages of a first-hit field left of 0 are < 0: T + 1 + log D₀ > 0. *Uses:* G1, G6, G8, C3(a).

**G10. p ≥ 4/k** (diff. 1, 200 lines).
*Statement.* 0 < k ≤ 2: p ≥ 4/k. *Proof.* On the event of G9 the points ±x, x = max_i x_{δ′,i} (δ′ > δ, δ′ = 2δ, which replaces the remark "the laws are diffuse"), are not swallowed up to time 1 (G6(a)), D ≥ D₀ ≥ c (G1). G2(a) given h₀, then G4 with λ₀ = αq. *Uses:* G1, G2, G4, G6, G9.

**C4. Theorem 22.2** (diff. 1, 200 lines).
*Statement.* For γ ∈ (0,2) the pair of 19.3 has r = −cos(πγ²/4), and items 1.9, 1.10 hold with this value; for γ ∈ (√2,2) the ancestor-free time change gives two independent spectrally positive (4/γ²)-stable processes, 4/γ² = K/4 (item 1.13).
*Proof.* p = 4/k (C3(c), G7, G10) ⇒ arccos(−r) = πk/4. Then the reading of Sections 1 and 2 C11; σ² removed by `BrownianPair.rescale`. *Uses:* 19.3, C3, G7, G10, the reading of Sections 1 and 2 C11, `correlation_mem`.

### 3.4 Sum and order

| Group | Nodes | Lines |
|---|---|---:|
| 21, topology | O1 700, O2 400, T1 350 | 1450 |
| 21, plane | O3 350, F0 300, F1 800, F2 400, F3 600, F4 250 | 2700 |
| 21, half | H1 350, H2 450, H3 700, H4 200 | 1700 |
| 22, thin and Brownian | C1 600, C2 300, C3 500, C4 200 | 1600 |
| 22, K ≥ 8 | G1 500, G2 700, G3 400, G4 400, G5 350, G6 700, G7 900, G8 900, G9 350, G10 200 | 5400 |
| **Sum** | **27 nodes** | **12,850** |

- *Can start at once* (no random curve, or only libraries): O1, O2, T1, H4, C2, G1, G2, G5, G8. After the reading of Sections 1 and 2/the reading of Sections 3 to 6 as statements: F0, G3, G4, C3(a),(b).
- *Need 18.1, 18.2, 20.1 as statements:* O3, F1, F2, F3, F4, H1, H2, H3. *Need also 19.1–19.3:* C1, G6, G7, G9, G10, C4.
- Longest chain: O1 → O2 → O3 → F4 → H3. For 22.2 only H1 → H2 → G6 → G7/G9 → C4: **22.2 does not need O1–O3, F1–F4, H3.**

### 3.5 What later sections use from here

| Place | Uses | Node |
|---|---|---|
| 23.3 (33-inverse 95), 23.4 (33a 126) | plane equivalence as a Borel relation of the path | F4, H4 |
| 24, 25 (38-chord 183, 219, 286–306, 375–379), 26 (39, 490, 501) | half equivalence; records = residual times; record = bank point with length | H2, H3, C1 |
| 27 (40-forest 717, 766, 831) | the same, and *finite* fibres | F4, H2, H3 |
| 27.6, 28 (41-unforest 117, 140) | the past at **all** rational times | C1, H3 |
| 34 (34-potential 44–62) | closed range, index β = 1 − p/2, labels, bank totals (−Z^L_T, −Z^R_T) | C1, C3 |
| 37-tight 473 | the arc joining u < w lies in η̂([u,w]) | trivial: each vertex on it is q_i(τ), τ ∈ [u,w]; H1 |
| 36-disklimit 44–47 | negative moments of length on a band, (xmoment) | G3, G4 |
| 32-packing 187, 33-inverse 167–169 | (cap), Σn\|c_n\|² ≤ 1 | G1 |
| 24, 26, 27, 32, 34 | θ = πk/4, p = 4/k | C4 |

---

## 4. Words

| Word of the text | Proposal | Remark |
|---|---|---|
| s ∼_i t | `treeRel (coord i ∘ Z)` (exists, `SfcTree.lean`) | |
| "linked by a finite chain" | `linkRel z I : Set (ℝ×ℝ)`: the least equivalence on the set I ⊂ ℝ containing `treeRel (coord i ∘ z) ∩ I×I`, i = L, R | I is part of the word: "using only times of that half" |
| core, vertex, core vertex | vertex of colour i = class of `treeRel (coord i ∘ Z)` which contains a time of the walk of a mark; e_i(v) = common value of η | no abstract tree. The text uses "core" with and without the terminal rays; with them is right |
| traversal, passage, access, visit, germ, "positive passage" | `Passage` with a time s; two are the same access iff `sameIn` or `matchedOut` | the text changes between these five words without notice |
| offset C, difference D | `Passage.offset`; `incInt α β` = J of O1; D = C_β − C_α + `period k`·J | "D" is also the span g(x) − g(−x), and a diameter |
| cell | `cell η T j`: closed image of the j-th closed interval of ℝ cut at the finite set T | the text also says "block", "interval image" |
| regular point | F1(d), depends on T | |
| intrinsic half, η̂ | from `IsHalf γ h η a e r`: `halfRel η a e` = least equivalence on the times of the side e of a such that s ~ t if both are in the closed traversal interval of one component V and the boundary-continuous chart curve of V has equal values | "same intrinsic image" becomes a relation of times; no quotient space. Chart independence: two charts of V differ by a map of the closed half-plane |
| β_i(x) | the point of the bank i with `bankPos` = x | thin half: at a pinch two prime ends, one point |
| residual time | time of the side e in no open traversal interval | |
| record, running minimum, simultaneous record | `simRec z a e` = {t on the side e of a : z^i_t = min over the interval between a and t, i = L, R}, **weak** minima | the text says "record" and "running minimum" for the same. the reading of Sections 1 and 2 has F_* = `simRec Z 0 right`: one definition |
| bead, disk, component, "current disk" | component of the interior of `halfImage η a e` with its curve | |
| pinch | point of both banks which is an end of beads or a residual point | |
| b_i(t) | `runDepth z i t = −min_{[0,t]}z^i` | not the letter b of the expansion az + b |
| E_δ(t) | {b_L(t) ≤ δ, b_R(t) ≤ δ} | |
| x_{δ,i} | inf{x > 0 : `qLen` h₀ of the bank interval of size x ≥ δ} | "x" is also a cut time in 21.2 |
| cap(A) | leading coefficient of the exterior map; not half-plane capacity | rename to `extCap`; the text itself uses "capacity" for both in one paragraph |
| first-hit chart | the chart of `thickField γ W`: radial part zero for the first time at 0; averages left of 0 are negative | |
| M | bound of 21.1; elsewhere a constant | use N |
| "simultaneously", "a specified deterministic cut" | one null set for all typical times a and both sides e | the text proves one cut, later sections use all rational cuts |

σ-algebras: Z in C(ℝ,ℝ²) (Borel); curves `Curve`; fields `Fld`. No new σ-algebra is needed. The space of relations is not needed: H4 speaks of the set of (z,s,t).
