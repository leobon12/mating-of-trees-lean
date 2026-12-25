# Sections 29 to 35

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

**Verdict in ten lines**

1. **True.** All 11 numbered statements (29.1, 29.2, 30.1, 31.1, 32.1, 33.1, 33.2, 34.1, 34.2, 35.1, 35.2) and the text between them are correct as written, in the whole range 2 < k < 4 to which these sections are restricted (4 < K < 8). I found no error, and nothing that lacks a repair.
2. **Gaps:** seven small ones, all repaired below (§1.3). The most important: 32.1 uses Lemma 2.2, which is stated only for continuous, unmarked paths.
3. **§30 can be dropped, and with it 29.2 and the text proof of 31.1.** §2.1 gives another proof of 31.1 by unique welding. It needs no Palm formula, no moment estimate, no one-point bound, no reverse coupling. With the reading of Sections 14 to 16 2.1 **all of §14 falls away too**, also the reading of Sections 14 to 16's group L. It was found by me and has had no second reader yet: **check §2.1 before the plan is frozen.**
4. **33.1 has a proof by the stable process alone** (§2.2), without wedges, without reversal of SLE, without the ergodic average.
5. With 3 and 4 the statement 34.1 is a corollary: the surfaces for each fixed u, the exposed arcs for all u at once.
6. Order of the new route: 29.1, 32.1, 33.1, 33.2, 35.1, 31.1, 34.1, 34.2, 35.2. There is no circle: none of 32.1 to 35.1 uses 31.1.
7. **Size** (estimate, no Lean was written): 28 nodes, about 17,200 lines, on the new route (list and sum in §3). Two optional nodes, about 1,600 lines, for lengths at all cuts simultaneously.
8. The text's own route is the fallback. It would cost about 3,500 lines more, and in addition 14.4 (the reading of Sections 14 to 16, group L). Its one-point bound for K > 4 is in the library: `IGBlueprint.Lib.ExtBeffara.one_point`, 0 < κ < 8.
9. **Imaginary geometry** enters directly in one place only: the frontier of the chord misses the opposite real ray (`IGBlueprint.n5_1`). Everything else comes through 28.1, 27.6, 23.3 and 12.1.
10. Hardest nodes: B3 and B4 (the map of the welded surface onto the cut domain), L4 (reversed excursions).

What was checked by computer: an exactly solvable model (compound Poisson process with drift), a test file. See §1.4.

---

## 1. The check, line by line

Notation as in the text: p = 4/k ∈ (1,2), b = γ/2, c = 2/γ, w = 2 − k/2, W\* = 3k/2 − 2, α\* = 4/γ − γ/2. X is the positive-jump process of a forest, Y the negative-jump process of the disconnections, τ_x passage of X below −x, τ_r(h) passage after the jump r below X_{r−} + h.

### 1.1 Constants, all recomputed

| Place | Claim | Result |
|---|---|---|
| §29 l. 15 | c = bp, W\* = k + 2 − γα\* | right |
| §29 l. 19 | W\* − k/2 = k − 2 > 0 (thick); exteriors k − 2 < k/2 (thin); 28.1 applies since 0 ≥ K/2 − 4 | right, uses K ≤ 8 |
| §29 l. 140 | frontier forces k − 4 and k/2 − 2 | right: W₂ − 2 and W₁ + w − 2 in the table of §28; equality in the protection is allowed |
| 29.2 | factors ε^{p/2}/(2C_A), pε^p/(2c_p) | right |
| 29.2 | unfinished disks: ε^{−(p−1)/2} (area), ε^{1−p} (perimeter); after normalizing ε^{1/2} and ε | right |
| (29.2) | m_{H+φ} = e^{cφ}m_H since γ·(2/k) = c | right |
| §30 | D = 1 + K/8 = 1 + q, ξ = 8/K − 1 = k/2 − 1 > 0 | right |
| (30.3) | v_y = 2log(1/y) + 4log⁺R + C₂, γQ = 2 + k/2 | right; v_y ≥ 1 follows from y ≤ 8R |
| §30 sum | γQ·q − kq²/2 = D; tilted speed k/2; qγQ = 1 + 2q; kq²/2 = q; result (y/R)^ξ λ^{−q}R²(1∨R)^{4q} | right |
| (30.1) | sum over dyadic R gives Cδ and o(δ) | right |
| 30.1 | K_σ(z,0) has singularity −2log\|z\|; b − 2c = −α\*; Q − α\* = (k−2)/γ | right |
| (32.1) | occupation density constant; overshoots (c_p/p)d^{−p}; index p − 1 | right |
| 33.2 | exterior perimeters const·l^{−p}dl; l dl d(a/l) = da dd gives c_p(a+d)^{−1−p} | right |
| 34.2, lower bound | L + I[0,T] + Y_s − I[s,T] = L + Y_s when I[s,T] < I[0,s] | right |

The value k = 8/3 (K = 6) is not special here: only the two weights k − 2 and w become equal. The end points k = 2 (p = 2, no jumps) and k = 4 are excluded in DMS 1.18 too.

### 1.2 The arguments

* **29.1.** Every step holds. A bounded component of the complement of the past receives no later growth; this gives both directions of "disconnected exactly at τ_r(0)", because length-almost every boundary point is visited once and these visits have essential supremum τ_r(0) (τ_A for an exterior bead). Left disks are swept counterclockwise.
* **29.2 and the text after it.** Holds. For the second field H = G_σ + b log|z| the bound near time zero uses that H − h is bounded *above* near 0; that is the direction needed. (29.4) is right also at cuts chosen from the field, since the areas of open sets inside ℍ are transported.
* **30.1.** Holds. The smoothing identity: for fixed s, m_H(s, s+·] = e^{cC_s}m_{J_s}, so the factor e^{−cC_s} cancels exactly and (J_s, η_s) has the law of (H, η). The domination E[e^{−cC_s}|η,t] ≤ C·E[e^{−cC_t}|η,t] is correct with constants that do not depend on U, since the test disk stays above height 9 and the tip below height 3.
* **31.1.** Holds. A cut by u of the field +L is a shift of the clock by ue^{−cL}. The passage to the wedge uses only agreement on bounded windows.
* **32.1.** Holds. The two sums (of a and of d) are not independent; the text says so and nobody uses independence.
* **33.1.** Holds. The average along the random lengths D_n is legitimate, since on the original sample the averages converge for *every* D → ∞.
* **33.2.** Holds. The point to watch, "no time is lost at the pinches", is right: x ↦ τ_x is a pure-jump subordinator, and its atoms almost surely miss a null set that is independent of it.
* **34.1, 34.2.** Hold. In (34.2) it is essential that the infimum in d_r(s) omits the jump at r. The upper and the lower bound at arbitrary s are both complete.
* **35.1.** Holds, with the infimum over [s,t) (not [s,t]): at t = τ_r(0) the value Y_t is reached only by the jump at t.
* **35.2.** Holds. Both conventions at jumps are right: Y_{−v} = X⁻_{v−} and Y_{(−v)−} = X⁻_v.

### 1.3 Gaps, with repairs

| | Place | Gap | Repair |
|---|---|---|---|
| G1 | 32.1, 46-ladder l. 91 | "Repeat Lemma 2.2": that lemma is stated for *continuous* X and without marks; here the paths have jumps, the final jump must be kept, and each jump carries a disk | Prove 32.1 without marks, with 2.2 restated for càdlàg paths stopped *after* the final jump (node L2). Attach the disks afterwards: they are independent given the path with kernel K_l, and marking a Poisson process gives a Poisson process. The gap is visible in Lean: `gapMark` in `LevRegen.lean` has values in `C(ℝ≥0,E)`, so it cannot carry a path with jumps |
| G2 | §29 l. 300–309 | "Diameters of distinct disks tend to zero" is derived from the forests; the argument for the exterior beads is only indicated | It is a deterministic fact: the components of the complement of a locally connected continuum in the sphere have diameters tending to 0. Apply it to η[0,T] ∪ ℝ ∪ {∞}, a continuous image of an interval. I did not find the statement itself in the libraries. Useful for it: `IS.locallyConnectedSpace_range` (listed in the library map), `InteractingSLE.ulc_of_locallyConnectedSpace`. Proof in node B3 |
| G3 | 29.1 | "Direction counterclockwise" is not defined for a set of accesses | Definition in §4: orientation of three points of the circle |
| G4 | 30.1 | Fubini in (30.7) needs that (s,ω) ↦ F(J_s, η_s) is jointly measurable | Continuous in s for fixed ω, measurable in ω for fixed s. (Falls away on the new route) |
| G5 | 34.1, l. 109–128 | The arcs at all cuts are derived from rational cuts and the continuity of landing maps | Immediate from (35.2), see 2.3 |
| G6 | 33.2 inverse, 35.2 | "Read back by Lemma 33.1" uses that the backward reading, done twice, is the identity almost surely; the text proves it by essential extremities of visits | In node M3 it comes from the equality of laws |
| G7 | 35.2 l. 366–387 | The surfaces at the origins −1, −2, … are taken from the almost sure inverse; that they fit together uses 31.1 between each pair of origins | One event for countably many pairs; the text says it, but Lean needs it as a separate statement (node Z2) |

### 1.4 What the computer test shows

a test file; model: jumps Exp(1) at rate 1, drift −c. Exact identities of the same form as 33.1, 32.1 and 35.1 hold there.

* Rule (35.2) on one path of Y built from exteriors and backward segments: 2142 disks, first encounters and opening marks, 0 failures.
* The backward record against the forward law, 3 parameter pairs, 120,000 samples each, 11 statistics: |z| ≤ 2.3 over all 33. Control: plain time reversal (jumps at S − r) gives |z| from 36 to 226 on the 9 statistics which depend on order.
* The excursion of Y built from an exterior and a backward segment against a directly simulated one: 8 statistics, |z| ≤ 0.6.
* The rearrangement in N pieces of §2.2 on one path: largest error of a jump time 134, 70, 0.013, 0.0006 for N = 10, 100, 1000, 10000 (total duration 176).
* Direction in 34.1 and (35.2): z < d_r(u) iff the point was visited before u, 7,855 cases, 0 failures. Separation (node M1): 67,821 pairs of jumps, always exactly one separating piece (`dir.py`).
* A first run showed a misfit (Kolmogorov–Smirnov 4.2 and 5.5 after scaling by √n). In it I had thrown away 274 segments that were too long. The runs above throw nothing away and show no misfit.

This supports the statements; it is not a proof for the stable process.

### 1.5 After reading `paper/whole-check.md`

I looked at it only after 1.1 to 1.4. Its entries on these sections make the same checks and report no open point. It contains neither G1 nor the shorter routes below.

---

## 2. The shortest valid way

Names F1 to F8, G1 to G4, U3, C1 to C5, O3 are nodes of `the reading of Sections 27 and 28.md`.

### 2.1 A new proof of 31.1, by unique welding

*No second reader yet.* It replaces 29.2 (area counts), the Weyl rule (29.3), all of §30, the text proof of 31.1, and 14.4.

**Statement.** Fix u ≥ 0, s = t(u), D_s the unbounded component of ℍ∖η[0,s], g_s : ℍ → D_s the centered inverse map. Then (g_s^\*h, η_s) has the law of (h, η) up to dilation. Moreover it is almost surely the welding of the marked processes Y^L_{u+·} − Y^L_u, Y^R_{u+·} − Y^R_u.

**Step 1. The middle restarts.** Let M be the middle (weight w = 2 − k/2, critical chord), with the space-filling extension of 25.1 and its Brownian motion Z on [0,∞). T = T_u is the inverse local time of the ancestor-free set, a stopping time. Let T_n ↓ T be dyadic.
 (a) For each dyadic t the half after t is one Borel function 𝓗 of Z_{t+·} − Z_t (23.3 for halves, 19.1). So the half at T_n is 𝓗 of a Brownian motion independent of 𝓕_{T_n}.
 (b) Call σ a record from t if both coordinates of Z on [t,σ] have their minimum at σ. Beads after a record σ are the same whether one starts from T or from T_n, if σ is a record from both. Let σ be the first record from T at a time ≥ T+ε, and σ_n the first one from T_n at a time ≥ T_n+ε. Almost surely T+ε is no record, so σ > T_n+ε for large n. A record from T is a record from T_n, so σ_n ≤ σ. Every limit point of σ_n is a record from T and is ≥ T+ε, so σ_n → σ. Both coordinates satisfy Z_σ < Z_T strictly. So for large n the value Z_{σ_n} is below the minimum of Z on [T,T_n], hence σ_n is a record from T, hence σ_n = σ.
 (c) So the beads after the first record of age ≥ ε converge (they are finally equal). As ε → 0 the records accumulate at T (2.3, since 2 < k < 4). Hence the part M_u of M after T is a wedge of weight w with critical chord.
 (d) Its forests are X^L_{u+·} − X^L_u and X^R_{u+·} − X^R_u with the same surviving disks and roots. By U3 M_u is the same Borel function Rec of them as M is of (X^L, X^R).

**Step 2. The triple has the right law.** E_u (for each side) is the chain of beads which are cut off after u and are not in M_u: disks with first encounter before u and disconnection after u, and the exteriors not finished at u. By 33.1 and 33.2 these are exactly the new-minimum jumps of Y_{u+·} − Y_u; the bead of the jump r has its closing mark at the final root and its opening mark at the length coordinate z = d_r(u). So the triple (E^L_u, M_u, E^R_u) is the same Borel function of (Y^L_{u+·}−Y^L_u, Y^R_{u+·}−Y^R_u) as (E^L, M, E^R) is of (Y^L, Y^R). The shifted pair has the same law; so has the triple.

**Step 3. The welded surface and a map.** Let Ŝ = (ĥ, η̂) be the welding of the triple by the inverse of 28.1. By step 2 it has the law of (h,η) up to dilation. Every open bead of E^L_u, of E^R_u, and the open part M_u, sits in D_s by inclusion, and these sets are disjoint. This defines Π on Ŝ minus the two walls λ̂^L, λ̂^R. Π extends continuously to ℍ (node B3).

**Step 4. Π is conformal from ℍ onto D_s.**
 (a) Π is continuous, and holomorphic and injective off λ̂^L ∪ λ̂^R. Given λ̂^L, the wall λ̂^R is in each component on its right a chord SLE_k(w−2; k−4), and λ̂^L is a chord SLE_k(k−4; w+k−4). Lemma 12.1 asks only for continuity on the patch and for holomorphy and injectivity off the trace. Apply it to λ̂^R in the components on the right of λ̂^L, then to λ̂^L. So Π is conformal onto V = Π(ℍ).
 (b) D_s ⊂ V: every point of D_s lies in a closed bead or in the closure of M_u, and a boundary point of Ŝ on the real line is mapped into η[0,s] ∪ ℝ. Also V ⊂ closure(D_s).
 (c) Let Σ = V ∖ D_s, closed in V. Suppose Σ is not empty. The complement of D_s in the sphere is connected, so (boundary bumping) Σ contains a continuum with more than one point. Then so does Π^{-1}(Σ) ⊂ λ̂^L ∪ λ̂^R. By Baire a part of it is a nondegenerate subarc of one wall, which has positive length. But a point of Σ on a wall is visited after u and lies in η[0,s] ∪ ℝ. By 29.1 such points have length zero. Contradiction. So V = D_s.

**Step 5. Fields.** Π is conformal onto D_s, fixes the two marks, so g_s^{-1}∘Π is a dilation. The fields g_s^\*h and ĥ agree on the open beads; the walls have dimension ≤ 1 + k/8, and a field in H^{-1/8}_loc is determined off such a set (15.4, `n4_7`). The curve is determined by M_u. ∎

*What it uses:* 2.3, 12.1, 15.4, 19.1, 23.3 (halves), 25.1, U3, 28.1, 29.1, 33.1, 33.2. None of these uses 31.1.

*Why this is not a circle with 35.1:* 35.1 uses from §34 only the definition of the coordinate z.

**What should be checked first by a second reader:** step 1(b), step 4(a) (12.1 with a map which is not known to be a homeomorphism), step 4(c).

### 2.2 A proof of 33.1 with the stable process only

Notation: S = τ_a. For a jump r in [0,S]: size l_r, disk D_r, δ_r = τ_r(0) − r, b_r = −inf_[0,r]X, M_rs = H_r(s). The backward record is {(S − τ_r(0), l_r, D_r)} with duration S.

**Rearrangement T_{ε,N}.** Cut [0,S] at the passages τ_{ja/N} and put the N pieces in the opposite order. Then, for each jump of size > ε, in chronological order, cut its descent [r, τ_r(0)] at the passages of the heights jl_r/N and put the N pieces in the opposite order. Finitely many steps. Each step keeps the law of the marked stopped path (strong Markov at exact passages: the pieces are independent, equally distributed). It keeps S, all sizes, disks and all δ_r.

**Limit.** Two jumps, neither inside the descent of the other, are separated by one piece (a circle, or the line) on which they have different coordinates; the later one has the smaller height, or the larger line coordinate. The same holds for a jump and almost every time. So for almost every t the order of t and r is reversed as soon as N is large and ε small. The new start of r is the measure of the times placed before it; by dominated convergence it tends to S − τ_r(0). Also b_r → a − b_r with error a/N, M_rs → l_r − M_rs with error l_r/N.

**Conclusion.** The records after T_{ε,N} all have the law of the forward record, and converge. So

> (r, l_r, b_r, δ_r, M_rs, D_r) ↦ (S − τ_r(0), l_r, a − b_r, δ_r, l_r − M_rs, D_r) keeps the law, jointly with S.

In a forward record b, δ and M are Borel functions of the point measure. Hence the same functions of the backward record give a − b, δ and l − M. In particular the backward reading done twice is the identity: S − (S − τ_r(0) + δ_r) = r. This is G6.

This is all of 33.1, for the record. It uses nothing of quantum surfaces. 27.5 follows with the reading of Sections 27 and 28's O3.

### 2.3 Other savings

1. **34.1, arcs.** By (35.2) the point z of the disk r is visited at sup{v < r : Y_v < Y_r + z}. The cut at u makes it a point of the real line iff it was visited before u, that is iff this supremum is < u, iff z < d_r(u) = (inf_[u,r)Y − Y_r)^+, up to one z (tested: a test file, 7855 cases, 0 failures). This holds for all u at once and replaces the argument with rational cuts.
2. **34.2.** For 1.19 "for each fixed u almost surely" is enough. The statement for all u at once is optional (Z1').
3. **29.2 is not needed.** Natural time is the parameter of the stable processes. That it is a function of the surface follows from the count by perimeter, F8. The count by area is an extra statement.
4. **35.1.** The remark "which list gives the clock" can go.
5. **§31, gauge of the chart:** not needed; the words take the quotient by dilations.
6. **§14 has no user left** if the reading of Sections 14 to 16 2.1 and 2.1 here are accepted: 14.1 to 14.4 were used in 15.x (replaced by the reading of Sections 14 to 16), and in 29.2 and §30.

### 2.4 What the 19 items need from here

DMS 1.18 = 28.1 (first assertion) + 31.1 + 33.2 + 35.1 + 35.2. DMS 1.19 = 34.2 (fixed u) + 35.2. Not needed as statements of their own: 29.2, 30.1, 34.2 for all u, simultaneous charts in 35.2.

### 2.5 Libraries

| Need | Name | State |
|---|---|---|
| wall misses the opposite ray | `IGBlueprint.n5_1` | fits (equality in the threshold is allowed) |
| centered flow: composition, shift of the trace | `QuantumZipper.fwdMap_add`, `QuantumZipper.RS.fwdMapInv_add_shift` | fits |
| D_s as a component | `QuantumZipper.RS.exists_compl_fwdHull_eq_connectedComponentIn_mul_I` | fits |
| field determined off the walls | `IGBlueprint.n4_7`, third part | fits |
| 12.1, local removability | only for global homeomorphisms or finite hulls (`JS.removable_of_shadow`, the library map) | **missing in the form needed**; owner of 12.1 |
| Poisson point processes, stable processes, excursions | none (the library map B2, B4) | the draft of the stable processes and §3 below |

---

## 3. Nodes

Notation: 2 < k < 4, p = 4/k. X = X^j is the process of the forest on the side j (`IsPosStable p 1`), Y = Y^j that of the disconnections (−Y is `IsPosStable p 1`), I_t = inf_[0,t]Y. "Good path": the reading of Sections 27 and 28 4.1. H_r, τ_r(h), τ_x, b as in `LevTree.lean`. Difficulty 1 to 5; lines are estimates of Lean lines. "A.s. for all" is always one null set for all the things named after it.

### A. Section 29: which times sweep a disk

**N1. Contour time and capacity time.** *Statement.* Let η be the chord in ℍ in capacity time, M its middle, η_M(u) = π(q_L(u)) = π(q_R(u)) the contour of M (the reading of Sections 27 and 28 G2). A.s. there is a homeomorphism t : [0,∞) → [0,∞), increasing, with η(t(u)) = η_M(u) for all u ≥ 0. t(u) is a Borel function of (h,η). *Proof.* In the half-plane the chord is the concatenation of the critical chords through the beads of the middle, in order (C1, C2 of the reading of Sections 27 and 28); this is an equality of `Curve`, that is, modulo change of time. Neither path is constant on an interval: η since hulls grow strictly, η_M since rational times have single visits (N2). Two parametrizations of one curve without constant intervals differ by an increasing homeomorphism; both are proper, so it is onto. Borel: u is the limit of the counts of completed disks (F8). *Uses.* C1, C2, G2, F8, N2. *Difficulty 3, 400 lines.*

**N2. Single visits.** *Statement.* A.s.: (a) for each fixed u > 0 the point η_M(u) is visited once and lies on no line; (b) for each jump r of X^j and almost every h ∈ (0,l_r), the point at height h is visited only at τ_r(h), and lies on neither line; (c) for each j and almost every x > 0 the point of the line j at x is visited only at τ_x; (d) the set of times v at which q_j(v) is on the line j is Lebesgue null and is a.s. missed by every countable set of times which is independent of X^j. *Proof.* A visit is a class of the relation generated by q_L(v) ~ q_R(v) (G3). By F7 the class of the time in X^j has one element. The time is fixed, or a function of X^j; in the second case it is independent of X^{j'}, j' the other side, so F7(e) says that its class there has one element and is off the line. So the generated class has one element. Fubini in h and x. (d) P(X_v = inf_[0,v]X) = 0 at fixed v. *Uses.* F7, G3. *Difficulty 2, 300 lines.*

**N3. 29.1.** *Statement.* A.s. for every component D of ℍ∖η:
 (a) circle disk of the jump r of X^j: the open disk D is a component of ℍ∖η[0,t(v)] for v ≥ τ_r(0) and lies in the unbounded component for v < τ_r(0); for almost every h the boundary point at height h lies in ℍ and is visited once, at contour time τ_r(h);
 (b) exterior bead on the side j whose glued bank is the interval (A_−,A) of the line: the same with τ_A for the disconnection and τ_x for almost every x ∈ (A_−,A); its opposite open bank is a real interval and is not visited;
 (c) in increasing time the swept arc runs counterclockwise around a disk on the left and clockwise on the right, and ends at the root, for an exterior at its closing mark.
*Proof.* Times: N2 and 27.3; the bank of the exterior is the line of the forest, by length (C5). Points lie in ℍ: a point of the wall on ℝ is on the line of the forest, or a pinch, and N2(b). Disconnection: let T be the essential supremum of the visits just found; T = τ_r(0), or τ_A. After T the whole boundary has been drawn, so D is a component. Before T suppose D is in a bounded component B of the complement of η[0,t(v)] ∪ ℝ. The tip is on the boundary of the unbounded component and later growth stays in its closure. So no later time visits a boundary point of D for the first time; but a set of positive length of such points has its only visit after v. Contradiction. (b), opposite bank: the wall misses the opposite open ray, and the exterior bank is an excursion interval of the wall. (c) The heights decrease in time (27.1); the side and the orientation of the circle are fixed in 27.3 and `Side` (the reading of Sections 27 and 28 4.3). *From IG*: `IGBlueprint.n5_1`, for the frontier of chordal SLE_K in ℍ, which is SLE_k(k−4; k/2−2): the force k/2−2 is `avoid k`, equality is allowed; a.s. for the whole ray. *Uses.* N1, N2, C5, 27.3. *Difficulty 4, 850 lines.*

### B. Section 32: excursions of Y above its minimum

the draft of the stable processes's `infSet_regen` and `lemma_32_1` (`LevLadder.lean`) are the target. I compared them with the text: they are correct, and the constant is right: Σd has exponent ∫(1−e^{−λd})(c_p/p)d^{−p}dd = λ^{p−1}, and T has q^{1−1/p}; both agree with the local time of `IsLocalTime`.

**L1. The zero set.** *Statement.* F = {t : Y_t = I_t} satisfies `IsRegen` with observed process Y and index 1 − 1/p; F is null; a.s. no jump of Y starts at a height Y_{t−} = I_{t−}; every gap (a,b) of F ends by a jump with Y_{b−} > I_a > Y_b; −I_t is the sum of the drops I_{r−} − Y_r over crossing jumps r ≤ t. *Proof.* Closed: Y has no upward jumps. Adapted: infima over rational intervals. Restart: strong Markov (F3(a)). At an independent exponential time of rate q the height Y−I is, by reversal, the supremum of Y, exponential of rate q^{1/p} (F3(b)): so F is null, and E∫e^{−qt}1{Y_t−I_t ≤ x}dt gives the index. No jump from the minimum: F2(b). Sum of drops: −I is the running supremum of X = −Y, which has no continuous part (in the proof of F4). *Uses.* F2 to F4, LevRegen. *Difficulty 3, 650 lines.*

**L2. The Poisson process of gaps, for paths with jumps.** *Statement.* Let F, Y be as in `IsRegen`, Y càdlàg with values in ℝ^d, and ℓ the local time. The records (v; path of increments of Y on the closed gap [T_{v−},T_v], the final jump included; lifetime) form a Poisson process with intensity dv ⊗ n, n σ-finite. *Proof.* As 2.2. Counting of gaps longer than δ: by the strong Markov property at the ends of these gaps they are independent and equally distributed, and their labels have independent exponential distances; δ → 0. Paths are taken as elements of ℝ≥0 → ℝ^d with the product σ-algebra, constant after the lifetime. *Remark for the draft of the stable processes:* `gapMark` has values in `C(ℝ≥0,E)`; change it to functions, then 2.2 is the special case and this node is no extra work beyond 2.2. *Uses.* 2.1. *Difficulty 4, 750 lines.*

**L3. The final jump by compensation.** *Statement.* For measurable G ≥ 0 of (path before the time, a, d): n(G(V, a, d)) = ∫_0^∞ n(∫_0^ζ c_p(e_s+d)^{−1−p} G(rev_s e, e_s, d) ds) dd. Here rev_s e is the path of e read back from age s with left limits. In words: the measure of (V,a,d) is occupation of (V,a) times c_p(a+d)^{−1−p}dd. *Proof.* F2(a) for Y with F(t, past, z) = e^{−qt}1{z > Y_{t−}−I_{t−}}G. The left side is E Σ over crossing jumps = (1/ψ(q)) n(e^{−qζ}G); on the right split ∫dt over gaps, with L2, and get (1/ψ(q)) n(∫_0^ζ e^{−qs}…ds). Cancel ψ(q); q → 0 by monotone convergence. *Uses.* F2, L1, L2. *Difficulty 3, 650 lines.*

**L4. Occupation and reversal.** *Statement.* For measurable G ≥ 0: n(∫_0^ζ G(rev_s e, e_s)ds) = ∫_0^∞ Ê_a[G(V,a)]da, where under P̂_a V is a + X stopped on first hitting 0. The constant is 1 for the local time with exponent q^{1−1/p}. *Proof.* Fix t. By reversal of increments, Ŷ_s = Y_t − Y_{(t−s)−} has the law of Y on [0,t]. The height R_t = Y_t − I_t is the maximum of Ŷ on [0,t], reached at the age σ of the excursion at t, and rev e = R_t − Ŷ on [0,σ]. So the task is E∫_0^∞ e^{−qt} g(Ŷ|[0,σ_t], S_t)dt, S the running maximum. Ŷ passes upwards without jumps. Cut the levels in intervals of length δ. By the strong Markov property at the passage τ^+_{iδ} the contribution of S_t ∈ [iδ,(i+1)δ) is, up to the oscillation of g on this interval, E[e^{−qτ^+_{iδ}}g] · (1 − E e^{−qτ^+_δ})/q, and E e^{−qτ^+_δ} = e^{−δq^{1/p}}. Let δ → 0: the result is q^{1/p−1}∫_0^∞E[e^{−qτ^+_a}g(Ŷ|[0,τ^+_a],a)]da. The left side is also (1/ψ(q)) n(∫_0^ζ e^{−qs}G ds), ψ(q) = q^{1−1/p}. The factors cancel; q → 0. Take first g continuous (bounded functions of finitely many values at fixed times, continuity points), then a monotone class. *Uses.* F3, L2. *Difficulty 5, 850 lines.*

**L5. The intensity and the two subordinators.** *Statement.* n is the image of c_p(a+d)^{−1−p}da dd ⊗ P̂_a(dV). Σa and Σd are stable subordinators with exponent λ^{p−1}, without drift, strictly increasing, unbounded; T_v is the sum of the lifetimes; −I_{T_v} = Σ_{w≤v}d_w. *Proof.* L3 and L4. Laplace transform: ∫_0^∞(1−e^{−λd})(c_p/p)d^{−p}dd = λ^{p−1}. Drift: F is null and L1. *Uses.* L1, L3, L4, F1. *Difficulty 2, 650 lines.*

**L6. Marks, and the converse.** *Statement.* (a) `lemma_32_1`: with marks on all jumps, independent given Y, of kernel K. (b) Conversely: if a Poisson process of records with this intensity is given, then the concatenation of the reversed V's with their final jumps, in the order of the labels, is a.s. defined, and is a process with the law of Y with its marks. *Proof.* (a) Given Y the marks are independent; attach them to the points of the process of L2 (marking theorem). Enumerate the jumps inside a record by size. (b) Y with marks is a.s. a Borel function of its own list of records, by L5 (T and I are sums); apply the same function to a list with the same law. *Uses.* L5. *Difficulty 3, 500 lines.*

### C. Section 33

**M1. Separation.** *Statement.* For a jump r let N_r = [inf_[0,r]X, X_{r−}] minus the union of the open intervals (X_{a−}, inf_[a,r]X) over the jumps a < r with τ_a(0) > r. A.s. for every pair of jumps r < s with τ_r(0) < s, the number m = inf_[r,s]X is not in N_r, and exactly one of these holds:
 (i) m < inf_[0,r]X. Then b(r) < b(s), and no jump has both r and s in its descent;
 (ii) m lies in (X_{a−}, inf_[a,r]X) for exactly one a. Then a has both in its descent, H_a(r) > H_a(s) = m − X_{a−} > 0, and every other jump whose descent contains both has equal heights at r and s.
The same with a.e. time t in place of s, and with a.e. time t in place of r.
*Proof.* X_{r−} > m, since X falls at once below X_{r−} after τ_r(0). If a < a' are ancestors of r then inf_[a,r]X ≤ X_{a'−}; so the intervals are disjoint, and a contains s iff X_{a−} < m; in that case H_a(s) = min(H_a(r), m − X_{a−}). This gives (i), (ii) if m ∉ N_r. N_r is null by (vertical) in the left-limit form (F5), and is known at time r. After τ_r(0) the process is X_{r−} plus a new copy, whose running minimum at an independent exponential time has a density (F3(b)); by Fubini the minimum is in N_r only for a null set of times. Just before a jump s the running minimum from r is constant on an interval (F2(b)), so m ∉ N_r for all s at once. For a fixed time t in place of r the set N_t is null by (vertical). *Test:* 67,821 pairs in the model, exactly one separating piece each time. *Uses.* F2, F3, F5. This is also the "stack property" in the reading of Sections 27 and 28's O1: one common lemma. *Difficulty 4, 650 lines.*

**M2. Rearrangement.** *Statement.* For a > 0, N ≥ 1, ε > 0 the map T_{ε,N} of 2.2 on marked paths stopped at τ_a is Borel, keeps the law of the marked stopped X, keeps S, and maps jumps to jumps with the same l, D, δ. *Proof.* Let A_N reverse the order of the N pieces between the passages τ_{ja/N}; the pieces are independent and equally distributed marked paths (F3), so A_N keeps the law of the list of pieces, and the path is a function of the list. For the n-th jump of size > ε, r is a stopping time; given the path until r and l_r, the pieces between the passages of the heights jl_r/N (from l_r down) are independent and equally distributed, and the rest is independent. So one step keeps the law. In the new path the (n+1)-st jump of size > ε is again a stopping time of the new path. The number of steps is a.s. finite. *Uses.* F1, F3. *Difficulty 3, 600 lines.*

**M3. 33.1.** *Statement.* Let a > 0 and X with marks of kernel K, S = τ_a. (a) The point measure Σ_{r<S}δ_{(S−τ_r(0), l_r, D_r)} together with S has the law of Σ_{r<S}δ_{(r,l_r,D_r)} with S. (b) The path X^b which belongs to it satisfies a.s., for every jump: the passage of X^b of the jump r at height l_r − y is S − τ_r(y) for almost every y ∈ (0,l_r); its duration is δ_r; its line coordinate is a − b_r; heights are l − H. (c) Reading back twice is the identity. (d) A disk with one mark D_r may be replaced by its record with the other `Side`; the law is that of the forested segment with the other placement. *Proof.* 2.2 with M1 and M2. In (b): δ, b, H, τ_r(·) are Borel functions of the point measure by F1; the joint law is kept in the limit, so the same functions give the listed values. *Uses.* M1, M2, F1, F8. *Difficulty 4, 750 lines.*

**P1. An exterior as a disk with two marks.** *Statement.* The beads of a wedge of weight k−2 with bank lengths (a,d) (a on the glued bank, d on the real bank) and labels v are a Poisson process of intensity C dv ⊗ (a+d)^{−1−p}da dd ⊗ (disk of perimeter a+d with one uniform mark, second mark at length d from it, in the direction of the side). *Proof.* 24.5 and (diskexact) of §4: the disk of weight 2 with two independent uniform marks, weighted. l dl d(a/l) = da dd. *Uses.* 24.5, §4. *Difficulty 2, 350 lines.*

**P2. Nothing is lost at the pinches.** *Statement.* Let E be a wedge of weight k−2 with beads of glued lengths a_v, A_v = Σ_{w≤v}a_w, independent of the marked X. A.s. Σ_{v≤V}(τ_{A_v} − τ_{A_{v−}}) = τ_{A_V} for all V, and every jump of X lies in one interval (τ_{A_{v−}}, τ_{A_v}). *Proof.* The closure of the range of A is a null set, independent of X. x ↦ τ_x is a subordinator without drift, so it is a pure jump function; its atoms, at the values b(r), are independent of the null set and a.s. miss it (F3(b)). *Uses.* F3, L5 for A. *Difficulty 2, 350 lines.*

**P3. The two lists have the law of Y.** *Statement.* (33.2, first half.) For each side list the disks by contour time of disconnection, with perimeter, disk and final root: circle disks at τ_r(0), exteriors at τ_A. The two lists are independent, and each is the marked jump list of a process Y with −Y `IsPosStable p 1`. The exteriors are the jumps at which Y reaches a new minimum. *Proof.* C5: sides independent. In one side, for each exterior v the segment of X on (τ_{A_{v−}},τ_{A_v}) is a forward segment of length a_v, and the segments are independent given the a_v (F3, P2). By M3 the list read by disconnection times, S − τ_r(0) ↦ reversed, is the time reversal of a forward segment with other placement: this is V from a_v to 0, read from its zero to its pre-jump height. Then comes the exterior, at height a, with drop to −d; by P1 the triple (a, d, V) with marks has intensity (ladder). L6(b). The labels: C dv against dv is a change of the label by a factor, which does not change the concatenation. *Uses.* N3, C5, L6, M3, P1, P2. *Difficulty 4, 650 lines.*

**P4. Length removed.** *Statement.* A.s. for all u ≥ 0: the length of the original bank between the origin and the last point disconnected up to u equals −inf_[0,u]Y. *Proof.* Sum of the d of the completed exteriors; L1. The pinches carry no length. *Uses.* P3, L1. *Difficulty 2, 400 lines.*

**P5. The inverse.** *Statement.* (33.2, second half.) There is a Borel map Θ with Θ(marked Y^L, marked Y^R) = (h,η) up to dilation, a.s. *Proof.* From Y take the excursions (L6), split each final jump into (a,d) with the exterior bead (closing mark = root, opening mark at length d), read the reversed V as a forward segment (M3(c)), concatenate to X; this gives both sides as forested wedges; then the Borel map of C5. *Uses.* L6, M3, P3, C5 (28.1, inverse). *Difficulty 3, 500 lines.*

### D. Section 35, one side

**S1. The two-sided process.** *Statement.* Let X^- be a marked copy of X, independent of Y, and Y_t = X^-_{(−t)−} for t < 0. Then (Y_t)_{t∈ℝ} is right continuous with left limits, has stationary independent increments, only downward jumps, and conditionally independent marks. For each fixed u ∈ ℝ the marked process Y_{u+·} − Y_u has the same law. *Proof.* Reversal of increments on [−n,0]; no jump at a fixed time. *Uses.* F1. *Difficulty 2, 400 lines.*

**S2. The fibres.** *Statement.* Let P(t) be the contour of the forest of X at t ≥ 0, that of X^- at −t for t ≤ 0. A.s. for all s < t: P(s) = P(t) iff Y_s = Y_t = inf_[s,t)Y. *Proof.* Three cases. Both ≤ 0: (zeroX) for X^-, with left limits after reversal. Both ≥ 0: P(s) = P(t) iff d_X(s,t) = 0. If s, t are in the segment of one exterior, use M3(b): the relation of X on the segment is that of X^b read backwards; this is the claim, since Y there is X^b read backwards. If they belong to different exteriors, P(s) ≠ P(t) unless both are the common pinch; and Y has a new minimum in between, so the right side fails too; at the ends of the segments compare values directly: the final jump lands at the new minimum. s < 0 < t: the exterior beads separate; P(s) = P(t) can only be a point of the original bank, which belongs to the contour of X^- (its line) and to that of X (pinches only); on the right side Y_t = inf_[0,t]Y, a record, hence a pinch, and s the passage of X^- at the same length (P4). *Uses.* F5, M3, P2 to P4. *Difficulty 4, 850 lines.*

**S3. The attachment rule and all exposed arcs.** *Statement.* A.s. for every jump r ∈ ℝ of Y and almost every z ∈ (0,l_r): the boundary point of the disk r at length z from its final root (z = l_r − h', so z increases along the sweep) is P(sup{v < r : Y_v < Y_r + z}). So for all u < r at once: the part of this boundary visited before u, which is real boundary after the cut at u, is {z < d_r(u)}, d_r(u) = (inf_[u,r)Y − Y_r)^+, up to one point. *Proof.* Circle disk: M3(b) with y = l_r − z; exterior: the first a of the lengths come from the segment, the other d from X^-, or from the bare bank (P4). Second part: the supremum is < u iff Y_v ≥ Y_r + z for all v ∈ [u,r), iff z ≤ inf_[u,r)Y − Y_r. Compare with N3 for the times. *Uses.* N3, M3, P3, P4, S2. *Difficulty 3, 500 lines.*

**S4. The space.** *Statement.* (35.1.) The doubly forested side is the quotient of ℝ and of the closed disks by S2 and S3; it is a proper metric space with the explicit metric of the reading of Sections 27 and 28 2.1.2; the contour P is continuous and proper. *Proof.* Two filled forests (F6) glued to the chain of beads along the two banks; F6(f). *Uses.* F6, S2, S3. *Difficulty 3, 650 lines.*

### E. Section 31, by §2.1

**B1. The middle restarts.** *Statement.* Fix u ≥ 0. Let A(M,Γ) = (X^L, X^R; marks) be the two forests of the middle. Then a.s. the part of (M,Γ) after contour time u, as a chain of beads with its chord, is Rec(X^L_{u+·}−X^L_u, X^R_{u+·}−X^R_u; the marks of the jumps after u). In particular it has the law of (M,Γ). *Proof.* §2.1, step 1. *Uses.* U3, G4, 2.3, 19.1, 23.3 for halves, 25.1. *Difficulty 4, 850 lines.*

**B2. The triple.** *Statement.* Fix u. For each side let E^j_u be the ordered chain of the components of ℍ∖η which are disconnected after u and are not part of M_u, as disks with closing mark = final root, or closing mark of the exterior, and opening mark at z = d_r(u). A.s. (E^L_u, M_u, E^R_u) = Ξ(Y^L_{u+·}−Y^L_u, Y^R_{u+·}−Y^R_u; marks), with the Borel map Ξ for which (E^L, M, E^R) = Ξ(Y^L,Y^R; marks). So the two triples have the same law. The glued bank of E^j_u agrees by length with the line of the forest of M_u: the arcs of the disks r < u < τ_r(0) follow each other at the lengths H_r(u), in the order of decreasing r, and then the rest of the line. *Proof.* The members of E^j_u are the jumps t > u of Y with Y_t < inf_[u,t)Y, by S3 and P3. Their glued lengths are l_r − d_r(u) = H_r(u). In the coordinate of the line of X_{u+·}−X_u the disk r fills the interval of lengths (X_u − inf_[r,u]X, X_u − X_{r−}), as X first passes these levels after u; the intervals are disjoint with full total length by (vertical). Equality with Ξ: M3 and P5 applied to the shifted processes, whose law is that of Y^j at the fixed time u. *Uses.* B1, F5, M3, P3, P5, S3. *Difficulty 4, 750 lines.*

**B3. The map Π.** *Statement.* Let Ŝ be the welding of the triple of B2 (inverse of 28.1), in ℍ. A.s. there is a continuous map Π from ℍ into the closure of D_s in ℂ, s = t(u), which on each open bead and on each open component is the inclusion in D_s. For almost every point of the walls, by length, the image is visited by η after u, once, and lies in ℍ. *Proof.* (a) On a closed bead: the Riemann map extends to the closed disk, since the boundary is locally connected. (b) On the closed middle: G2. (c) Both agree on a glued arc: at almost every length both give η(t(v)) for the same contour time v (N3, and the lengths in B2), and both are continuous. (d) Continuity at a point of a wall where infinitely many beads accumulate: the diameters of the images tend to 0. This is the following fact. *If K is a locally connected continuum in the sphere, then for each ε > 0 only finitely many components of the complement have diameter > ε.* Proof: otherwise choose in infinitely many components U_n boundary points x_n, y_n at distance ≥ ε, converging to x ≠ y. Take three concentric circles around x with radii smaller than ε/4; U_n connects the smallest to the largest, so it contains a crosscut of the annulus. Between consecutive crosscuts (cyclic order, passing to a subsequence) there are points of K on the middle circle, as the U_n are different; they converge to a point z of K. A connected small neighbourhood of z in K cannot cross the crosscuts, but contains points of K on both sides of one of them. Contradiction. Apply it to K = η[0,T] ∪ ℝ ∪ {∞}. *Uses.* N3, B2, G2, 28.1; `InteractingSLE.ulc_of_locallyConnectedSpace`. *Difficulty 5, 850 lines.*

**B4. Π is conformal onto D_s.** *Statement.* As said. *Proof.* §2.1, step 4. *Uses.* B3, 12.1 for the chords SLE_k(k−4; k/2−2) in ℍ and SLE_k(−k/2; k−4) in the components on its right (**patchwise, for maps that are only continuous on the trace**), C2, N3; `QuantumZipper.RS.exists_compl_fwdHull_eq_connectedComponentIn_mul_I`. *Difficulty 5, 750 lines.*

**B5. 31.1 and 34.1.** *Statement.* For each fixed u ≥ 0, with s = t(u): (g_s^*h, η_s) = Θ(Y^L_{u+·}−Y^L_u, Y^R_{u+·}−Y^R_u; marks) up to dilation, a.s.; so (g_s^*h, η_s) and (h,η) have the same law up to dilation. In the disk of the jump r > u the real boundary after the cut is the arc 0 < z < d_r(u), up to length zero. *Proof.* B4: Π is conformal and fixes 0 (tip) and ∞, so g_s^{-1}∘Π is a dilation. Fields: equal on the open beads, 15.4 / `n4_7` across the walls. Curve: B1. Arc: S3. *Uses.* B2, B4, S3, `QuantumZipper.fwdMap_add`, `QuantumZipper.RS.fwdMapInv_add_shift`. *Difficulty 3, 500 lines.*

### F. The conclusions

**Z1. 34.2 at a fixed time.** *Statement.* Fix u ≥ 0. A.s. for all x beyond the outermost real hit of η[0,t(u)] on the side j: ν_{g^*h}([0, g_s^{-1}(x)]) − ν_h([0,x]) = Y^j_u, where g = g_{t(u)}. *Proof.* Beyond the outermost hit g_s^{-1} is smooth across the real line, so the length of a real interval there is the same before and after; it is enough to take x a closing point of a later exterior, disconnected at T > u, I_T < I_u. By P4 ν_h([0,x]) = −I_T. By B5 and P4 for the cut surface ν([0,g_s^{-1}(x)]) = −inf_[u,T](Y − Y_u) = Y_u − I_T. *Uses.* P4, B5, 3.1. *Difficulty 3, 500 lines.*

**Z1' (optional). All u at once.** *Statement.* Z1 on one event for all u, with the length of the open banks at every cut. *Proof.* Text, §34: upper bound by finite covers, lower bound by complete exteriors. *Difficulty 4, 1000 lines.*

**Z2. 35.2 (DMS 1.18, full picture, and 1.19).** *Statement.* Let 𝒞 be the configuration (upper surface with chord; two independent forested lines on its real banks), coded by the two marked two-sided processes Y^L, Y^R. (a) 𝒞 is a.s. a Borel function of (Y^L,Y^R) and conversely. (b) For each fixed u ∈ ℝ let 𝒞_u be the configuration of (Y_{u+·}−Y_u). For u ≥ 0 it is the one obtained by the actual cut at contour time u, with the hull part of the disks added to the forests. For u < 0 it is the one obtained by zipping, and cutting 𝒞_u at the time −u gives 𝒞 back. The law of 𝒞_u is that of 𝒞. (c) For u ≥ 0 the net length changes are (Y^L_u, Y^R_u): independent K/4-stable with downward jumps. For u = −v < 0 they are Y_{−v} − Y_0 = X^-_{v−}, and with the right-continuous convention X^-_v: independent K/4-stable with upward jumps. *Proof.* (a) P5 and 27.4 (record form). (b) u ≥ 0: B5 for the upper part, S4 for the sides. u < 0: 𝒞_u is defined through Θ, by S1 it has the law of 𝒞; apply the case ≥ 0 to it at the time −u. All origins −n, n ∈ ℕ, and rational times are put on one event (G7). (c) Z1. *Uses.* P5, S1 to S4, B5, Z1, L1 of the reading of Sections 27 and 28. *Difficulty 3, 750 lines.*

**Z2' (optional).** One chart for all u at once, from the origins −n: 600 lines.

### Table and order

| Node | Lines | Needs | | Node | Lines | Needs |
|---|---:|---|---|---|---:|---|
| N1 | 400 | C1 C2 G2 F8 N2 | | P3 | 650 | N3 C5 L6 M3 P1 P2 |
| N2 | 300 | F7 G3 | | P4 | 400 | P3 L1 |
| N3 | 850 | N1 N2 C5, n5_1 | | P5 | 500 | L6 M3 P3 C5 |
| L1 | 650 | F2–F4, 2.1 | | S1 | 400 | F1 |
| L2 | 750 | 2.1 | | S2 | 850 | F5 M3 P2–P4 |
| L3 | 650 | F2 L1 L2 | | S3 | 500 | N3 M3 P3 P4 S2 |
| L4 | 850 | F3 L2 | | S4 | 650 | F6 S2 S3 |
| L5 | 650 | L1 L3 L4 | | B1 | 850 | U3 G4, 2.3 19.1 23.3 25.1 |
| L6 | 500 | L5 | | B2 | 750 | B1 M3 P3 P5 S3 |
| M1 | 650 | F2 F3 F5 | | B3 | 850 | N3 B2 G2, 28.1 |
| M2 | 600 | F1 F3 | | B4 | 750 | B3, 12.1, C2 |
| M3 | 750 | M1 M2 F8 | | B5 | 500 | B2 B4 S3, 15.4 |
| P1 | 350 | 24.5, §4 | | Z1 | 500 | P4 B5 |
| P2 | 350 | F3 L5 | | Z2 | 750 | P5 S1–S4 B5 Z1 |

Sum of the 28 nodes: 17,200. Optional Z1', Z2': 1,600.

**Can begin at once, on the words of the draft of the stable processes alone:** L2, S1, and the deterministic halves of M1, M2; after the reading of Sections 27 and 28's F1 to F5: L1, L3, L4, M1 to M3. The fact in B3(d) is plain topology and can begin at once.
**Longest chain:** F1 → F3 → F2 → L1 → L3 → L5 → L6 → P3 → P4 → S2 → S3 → B2 → B3 → B4 → B5 → Z1 → Z2.

| Statement | Nodes | | Statement | Nodes |
|---|---|---|---|---|
| 29.1 | N1 to N3 | | 33.2 | P1 to P5 |
| 29.2 | only F8 (count by perimeter); by area not proved | | 34.1 | B5, S3 |
| 30.1 | dropped | | 34.2 | Z1, (Z1') |
| 31.1 | B1 to B5 | | 35.1 | S1 to S4 |
| 32.1 | L1 to L6 | | 35.2 | Z2 |
| 33.1 | M1 to M3 | | | |

### What is taken from Imaginary Geometry

| Node | Object | Range | Form |
|---|---|---|---|
| N3 | right (left) frontier of chordal SLE_K in ℍ, a path SLE_k(k−4; k/2−2); it misses the opposite open real ray | 2 < k < 4 | one path, a.s. for the whole ray: `n5_1` |
| N1, B4 | law of the walls and of the critical pieces between them | 2 < k < 4 | through C1, C2 |
| B4 | local removability and zero area of the walls | forces k−4, k/2−2, −k/2 | 12.1, a.s. for all patches at once |
| B5 | a field in H^{−1/8}_loc is determined off the walls | dimension ≤ 1+k/8 < 7/4 | `n4_7`, through 15.4 |

33.1 needs **no** Imaginary Geometry now (the text uses the reversal, IG III 1.2). Nothing rests on 69.2–69.4, 70.1, 76.2–76.5.

**If 2.1 fails:** the text's own proof. Rough estimate: 29.2 with both counts and the Weyl rule 1,000; the moment estimates (30.2), (30.3) and the sum 1,900; smoothing and Palm formula 1,500; 31.1 1,500; 34.1 by itself 500. That is 6,400 instead of 3,700 for B1 to B5, and the reading of Sections 14 to 16's group L (1,000) on top. If 2.2 fails: 33.1 by wedges, about 800 more than M1 to M3. Together the 3,500 of the verdict.

---

## 4. Words

### 4.1 Definitions

| Word | Proposal for Lean |
|---|---|
| the setting of §29 | (h, η): h of law `rawWedge γ (3k/2−2)` (one bead), η of law `adjLaw K 0 0`, independent, in (ℍ;0,∞). Everything is up to dilation of both |
| capacity time t, contour time u | t is the time of the chord in ℍ. u is the time of the two processes X^L, X^R. t(u) is the homeomorphism of N1. Do not use one letter for both |
| **quantum natural time** | contour time u, with E e^{−λX_u} = e^{uλ^p}: the same constant on both sides. DMS leave the constant free; the statements hold for every constant, by scaling |
| unbounded component D_s, cut map g_s | D_s = component of ℍ∖η[0,s] with ∞ on its boundary; g_s : ℍ → D_s conformal, g_s(z) − z bounded at ∞, tip ↦ 0: `fwdMapInv` centered |
| **actual cut at u** | (g_{t(u)}^\*h, η_{t(u)}), where η_s is the curve with driver U_{s+·} − U_s, that is, the continuation from the tip. It is *not* the image of η under a map: on the hull the map is not defined |
| disconnection time of a component D | inf{t : D is a component of ℍ∖η[0,t]}. For a chord in ℍ the same as "lies in a bounded component of the complement of η[0,t] ∪ ℝ" |
| circle disk, exterior bead | circle disk: component of ℍ∖η between the walls. Exterior bead: component outside a wall. Both are "disks" in the lists of §33 |
| the list of one side | marked point measure on (contour time) × (0,∞) × (disk with one boundary mark): the disconnection times, perimeters, disks with final root |
| final root | the last point of the boundary of D which η visits: the root for a circle disk, the closing mark for an exterior |
| coordinate z on ∂D | length from the final root in the direction of the sweep, 0 < z < l_r. Circle disk: z = l_r − h'. Exterior: 0 < z < d is the real bank, d < z < l_r the glued bank |
| swept arc, its direction | "counterclockwise": for almost every triple of heights h₁ > h₂ > h₃ the boundary points are in counterclockwise order on ∂𝔻 in the closed disk chart. No topology of accesses is needed |
| Y, −Y, X^- | Y has downward jumps. −Y is `IsPosStable p 1`. X^- is the code of the added forest, a new independent copy; the minus is an index, not a sign |
| d_r(u) | max(inf_{u≤v<r}Y_v − Y_r, 0). The infimum leaves out the time r; in Lean `sInf (Y '' Ico u r)` |
| forward record, backward record | forward: (Σ_{r<S}δ_{(r,l_r,D_r)}, S), S = τ_a. Backward: (Σ_{r<S}δ_{(S−τ_r(0),l_r,D_r)}, S) |
| two-sided process | Y : ℝ → ℝ, Y_t = leftLim X^- (−t) for t < 0. the draft of the stable processes's words have time ℝ≥0; take one word for ℝ, or the pair (Y, X^-) with a shift operation on pairs. I recommend the pair for the statement and ℝ inside the proofs |
| doubly forested wedge | (wedge of weight k−2, forested line on each bank); as code: the two-sided marked process |
| signed shift of the configuration | for u ∈ ℝ the configuration coded by Y_{u+·} − Y_u with all marks. For u ≥ 0 it is a theorem (Z2) that this is the actual cut |
| net length change | ν_{g^\*h}([0,g^{-1}(x)]) − ν_h([0,x]) for any x beyond the outermost hit; independence of x is part of the statement |
| K/4-stable, downward jumps | `IsAsymStable`; or say more: −Y is `IsPosStable p 1`. The second gives the constant as well; I recommend it |

### 4.2 Where the text changes a word silently

1. **"Clock"** is local time in §2 and §32, the count of disks in §29, capacity in §30.
2. **"Disk"** is a circle disk in 29.1(1), any component in §33, a disk with two marks in §24.
3. **"Exterior"** is a region (all outside a wall) in §28 and one bead in §§29 to 35.
4. **Letters.** q = 2/k in §§29 and 30, a Laplace variable in (passstable), q₀ in 32.1. c = 2/γ here, c_p is the jump constant. H is a field in §30 and a height in §27. U is the driver, 𝒰_u the cut operation, `eq:upper` speaks of the upper surface. T is a passage time, an inverse local time, and a map in 12.1.
5. **Direction of the chord.** 27.6: inward. §29: outward. So left and right of the forests change (the reading of Sections 27 and 28 4.3).
6. **"With the same marks"** in 34.1: the marks of the disks, each with its final root. The *opening* mark of a disk changes with u: it is the point z = d_r(u).
7. **"The surface after the cut"** is the upper surface in 31.1 and 34.1, and the whole configuration with the lower forests in 35.2.
8. **"Reversal".** In 33.1 it is the reading by disconnection, not the reversal of time. Plain reversal of time puts the jumps at S − r and has another law of the record (§1.4, control).
9. **"Simultaneously"** in 34.2 means all u; in 35.2 it also means one chart for all u.
10. **"Zipping"** has two conventions at a jump, left limit or right value. The theorem says both; DMS say one. The Lean statement should contain both lines.

### 4.3 Remarks on files that exist

* `LevLadder.lean`: `infSet_regen` and `lemma_32_1` agree with the text and with nodes L1 to L6, with the right constants. I read them; I did not compile them.
* `LevRegen.lean`: `gapMark` in `C(ℝ≥0,E)` is too narrow for §32 (G1, L2).
* Missing words for §§33 and 35: backward record, two-sided marked process, d_r(u), the coordinate z.
* No statement file for 1.18 and 1.19 contained these numbers when I looked (12-24). The form I recommend is Z2, with (a), (b), (c) as three theorems.
