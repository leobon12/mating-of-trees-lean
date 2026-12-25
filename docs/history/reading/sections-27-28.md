# Sections 27 and 28

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

## 0. Verdict

1. **All eight numbered statements (27.1 to 27.6, 28.1, 28.2) are true as written.** I re-derived every step by hand. No error without a repair.
2. **No false step in the proofs.** Constants, weights and heights were recomputed (list in 1.1).
3. **Four gaps, all in what is taken from earlier sections**: four facts used here stand there only inside proofs or in running text (1.2, GapA to GapD). They must become numbered statements there. All four are true.
4. The proofs also use many facts proved here *outside* the numbered statements; later sections use them too. They are nodes of their own below.
5. **Range**: §27 is 2 < k < 4 only (K in (4,8), p = 4/k in (1,2)). 28.1 holds for 0 < k < 4, its second half for 2 < k < 4. 28.2 is 2 < k < 4. Endpoint weights W_i = 0 and W = w, and the critical weight k/2, are covered.
6. **Savings**: no measurability on spaces of compact sets (27.4), no infimum over chains (topology), no geodesics, no "least closed relation", 27.5 in 250 lines instead of 1000 once 33.1 is there.
7. **Library**: IG I Theorem 1.4 (both parts), 3.2, 5.3, 17.3, 53.5 and 76.6 cover the geometry of §28. Stable processes and looptrees are nowhere in our libraries.
8. **Size**: 23 nodes that are needed, about 16,400 lines (§27: 11,500, §28: 4,900), and 4 statements to be added to earlier sections, about 1,200. 5 optional nodes, about 2,900.
9. **Hardest**: F2 with F4 (compensation and vertical identity), G2/G3 (the gluing), C1 (the bridge from IG I to the draft of the surfaces).
10. **One decision for the owners of the words**: is a forested line the *record* (path and rooted disks) or the *surface* (contour forgotten)? See 4.2. I recommend the record, with one bridge theorem.

What was not done: nothing compiled, no Lean written. The proofs of earlier sections were read only where 27 and 28 lean on them. In `whole-check.md` I read, after my own reading, only the remarks on these sections. They agree with mine; they go through the arguments behind GapC and the cancellation in GapB, but do not say that the statements are missing.

---

## 1. Line by line

### 1.1 Recomputed and found right

| Place | Check |
|---|---|
| normalization | c_p Γ(-p) = 1 with Γ(-p) = Γ(2-p)/(p(p-1)); tail c_p ε^{-p}/p; remainder second moment ~ 2^{-(2-p)n}, summable |
| passage | exp(-λX_t - tλ^p) ≤ e^{λx} up to τ_x, value e^{λx - τλ^p} there, so E e^{-qτ_x} = e^{-x q^{1/p}} |
| supremum moves by jumps | ∫(z-a)^+ Π(dz) = c_p a^{1-p}/(p(p-1)); E Y^{1-p} = λ^{p-1}Γ(2-p) for Y exponential of rate λ; total λ^{p-1}/q = 1/λ, as q = λ^p |
| (vertical) | the supremum jump of the reversed path at the place of r is (inf_[r,t]X - X_{r-})^+ = H_r(t) |
| extension to all t | old intervals are cut at m, new ones lie in [m,X_t]; change ≤ max(X_s,X_t) - m |
| (dloop) bound | d(s,t) ≤ X_s + X_{t-} - 2m; line part included; a jump at t costs 0 |
| (zeroX) both directions | also for s = 0 and for a jump at s or at t |
| two descents | they end at one point: the strict passage from s below m is after t |
| 27.2 | all cases; the bottoms of the covering intervals accumulate at m only |
| 27.3 | link test for (T_{s-},T_{t-}); links in and out of a gap, all four combinations with the two ends |
| 27.4 | stack property; order on any third circle |
| 27.5 | segment i has heights [l-il/N, l-(i-1)l/N] before, [(i-1)l/N, il/N] after; other rows unchanged |
| 27.6 | cancellation of the preceding bank lengths; E ⟂ of B and C given A |
| 28.1 heights | πχ = wλ = (δ_K+2)λ', λ' = kλ/4. All four entries of the table come out. For W_1 = 0, H_+ = -λ'; for W_2 = 0, H_- = λ' |
| 28.1 thin test | 0 < W_i < k/2 iff K/2-4 < ρ_i < K/2-2; the printed index in DMS is indeed wrong |
| 28.2 | r = Wλ, r/λ'-2 = 4W/k-2; r ≥ half a period iff W ≥ w; ρ = 2+K-2α√K |
| counterexamples | k = 2; k = 1 with ρ = 5; the coupled fair bits (area exponent 1-2/k, first jump rate c_p/p) |

### 1.2 Gaps (true facts that are not in any statement which is cited)

**GapA. Extension of the disk map to the circle** (40-forest, proof of 27.3, "this map extends continuously by the edition, lines 33685"). 27.3 needs: the conformal map of the open unit disk onto a swallowed component, read in the closed disk of its host bead, extends continuously to the closed disk, simultaneously for all components. 25.1 says only "prime-end disk"; 26.1 speaks of "this closed disk".
*Repair*: add to the statement of 25.1: "a.s. for every swallowed component D of a bead, a Riemann map 𝔻 → D extends continuously to the closed disk; the timed filling β_D of the closed disk satisfies g_D∘β_D = η on the closed gap." Library: n49_4, n60_1, n60_3 (our own notes on the library).

**GapB. The local rule of increments** (41-unforest, "we first record a local consequence of the proof of Lemma 19.2"). It is a new statement, used once, with a proof of a few lines that points into the proof of 19.2.
*Repair*: a numbered statement 19.2': there is one Borel function g such that a.s., for every rational q and every bead E of the past at q, with traversal interval (c,d'), for a.e. pair z,z' in (c,d'): Z_z - Z_z' = g(E with its two marks and its area-timed filling; d'-z, d'-z'). Proof: 19.2 gives, for a.e. mark, D = (new length) - (old length inside the bead) - (bank lengths of the preceding beads). The first two are functions of the bead; the last is the same for z and z' and cancels. Stationarity (17.1) for each rational q; Fubini for pairs.

**GapC. Who visits a swallowed disk** (41-unforest, "∂D is already contained in F_{b'}"; 39-transfer, running text). Needed: a.s. for every gap (a,b') with component D: η(t) ∈ D implies t ∈ (a,b'); the closure of D lies in η([a,b']); every point of ∂D has a visit in [b',∞).
*Repair*: a statement in §26. Proof of the last part, using the second of the two arguments in the text only (the first, by "shore points", is not needed): x ∈ ∂D has a visit u ∈ [a,b'] and a visit outside (a,b'), because the chord traces ∂D. If no visit is ≥ b', then x is not the root, so u ∈ (a,b') and some visit t is < a. By 21.2 a finite chain of links joins u to t. Its first link that leaves (a,b') goes from u' ∈ (a,b') to some t'. If t' ≥ b' we are done. If t' ≤ a, then Z^i_{t'} = Z^i_{u'} is the minimum over [t',u'], so Z^i_{u'} ≤ Z^i_a, against the strict positivity of the excursion.

**GapD. Beads of the past at rational cuts** (41-unforest, "by §22 in the reverse order"). Needed: a.s. for every rational q the complement in (-∞,q) of the simultaneous records seen from q is the union of the open traversal intervals of the beads of the past at q.
*Repair*: number the assertion of §22 for the future half at 0, then transfer by stationarity and by the reversal with exchange of colours.

### 1.3 Smaller remarks

| No. | Place | Remark | Repair |
|---|---|---|---|
| S1 | after 27.1 | "X_{r-} is strictly above the infimum since any earlier time" is used in 27.2 to 27.6, 29.1, 33 and 35, and has no number | node F2 |
| S2 | 27.1 | "compensation formula for nonnegative predictable tests" is one sentence, but the central probabilistic tool. Tests may depend on the past and on the jump size | node F2, one general form |
| S3 | 27.1 | the jump measure is taken from Lévy–Itô. With the Laplace exponent given, a simpler way suffices: build the compensated Poisson sum, check its Laplace exponent, then both paths have one law | node F1 |
| S4 | 27.2 | closedness of the relation at ∞ is not said. If (s_n,t_n) are related, t_n → ∞ and s_n → s < ∞, then b(s_n) = b(t_n) → ∞, a contradiction | one line |
| S5 | 27.3 | "prescribed positive time" is applied to times of one process and the contour of the other. This is Fubini over the independent process, for countably many times enumerated measurably | say so |
| S6 | 27.4 | the measurability paragraph (compact families of continua, dense selections) is correct but very costly | replaced, 2.1 |
| S7 | 27.4 | the coordinate h on a circle uses orientation *and* placement. The placement has to be part of the data | in the definition |
| S8 | 27.6 | the recovery must be a.s. for one Borel map under the product law. Two conditional copies give it, as in the text | node U3 |
| S9 | 28.1 | "independent component by component" concerns only 2 < k < 4: for k ≤ 2 every W ≥ w is thick | say so |
| S10 | 28.1 | the counterflow of IG I runs towards the opening of the flow lines. Both walks and the traversals have to be turned: n3_2 for the walks, n17_3 for the middle chord (K < 8 only, as the text says) | node C2 |
| S11 | 28.2 | the outward law needs the reversal of whole-plane SLE_K(ρ), K in (4,8), ρ ≥ K/2-4. The text cites IV 1.20 "with the dependencies supplied in 16.2" | n76_6, second case; nothing of §16 |
| S12 | 28.2 | for W = w the two walls have the same projection but are two neighbouring lifts. The lift must be kept | n53_5, last clause |

---

## 2. The shortest valid way

### 2.1 Replacements

1. **Separate the paths from the probability.** Define a *good path* (4.1). Everything in 27.1 is then deterministic. Probability enters once: "a.s. the path is good". The same definition serves 29, 32, 33, 35.
2. **An explicit metric for the filled forest.** Instead of the infimum over chains take
   d̂(x,y) = |b(x) - b(y)| + Σ_r |π_r(x) - π_r(y)|,
   where π_r(x) is the projection to the closed Euclidean disk D_r of circumference l_r: the point itself if x ∈ D_r, the point of the circle at height H_r(t) if x = q_X(t), and the root position of the disk s on the circle r if x ∈ D_s, s ≠ r.
   It is visibly a metric. On D_r it is the Euclidean distance. On the skeleton it lies between (2/π)d_X and d_X. It is at most the chain metric, and both are compact on the stages [0,τ_n], so the topology is the same. "Distinct disks shrink" is immediate, since diam D_r = l_r/π.
3. **27.4 without measurability.** Prove injectivity: there is a Borel set 𝒢 of records of full measure such that two records in 𝒢 with equivalent surfaces are equal. An invariant function of a record is then a function of the record, and conversely up to null sets. "Determined by the surface" follows without selecting continua measurably.
4. **27.5 from 33.1.** Let b be the line positions, H the matrix of heights in the clockwise coordinate. 33.1 gives (a - b, H) = (b, -H) in law on a segment of length a. Cut the segment into n equal pieces and reverse their order: (b, H) becomes (a - b, H) up to a/n, and the law does not change. Hence (b, H) = (b, -H) in law. There is no circle: 33.1 uses 27.3, 27.6 and §29, not 27.5. The proof in the text is longer, but it is pure probability and can be done at any time.
5. **No geodesics.** "Geodesic" is used only for (i) local constancy of H_r mod l_r off the circle, (ii) a connected set that joins y to a circle and meets it only at the projection. For (i): if X_{t-} > inf_[r,t]X then H_r is constant near t; if X_{t-} = inf_[r,t]X then q(t) = q(τ_r(h)) lies on the circle, by (zeroX). For (ii): the descents y ↦ q(ρ_v(y)) suffice.
6. **"Least closed relation" (27.2, minimality) can be left out.** The four assertions of 27.3 (4.4) describe the gluing completely: contour, disks, banks, exact fibres. The minimality only says that the cut can be described without the process. Keep the singleton assertions, which 27.3, 29.1 and 33.1 use.
7. **K ≥ 8 in 28.1**: "the critical chord fills the middle" is not part of the statement. Leave it out.

### 2.2 What the 19 items do not need

| Text | Reason |
|---|---|
| no further simple loops; infinitely many circles between two circles | remarks |
| Hilbert cube presentation; end marks can be dispensed with; measurability details of 27.4 | see 2.1 |
| "shrinking is forced"; physical closure is wrong; half-jump example | remarks; the last serves only 25.3 |
| four pieces of the cone; two losses of information | captions of figures |
| 28: independence in the beaded cases; bounded components | counterexamples |
| walls read from the directed chord by adding tails | only if the draft of the surfaces defines "left of the curve" by components; then node C3, which is short |

### 2.3 Which strength is really used later

| From here | Used in | Form |
|---|---|---|
| (stableproj), (vertical), (dloop), (zeroX), strict pre-jump inequality | 29.1, 32.1, 33.1, 35.1 | for all times at once, on good paths |
| (passstable); τ_x has independent increments | 29.1, 29.2, 32.1, 33.2 | fixed x, then rational x |
| singletons at fixed time, fixed line point, fixed fraction of a jump | 29.1, 33.1 | a.s. for a.e. height of every jump |
| (forestclock) | 29.2, 33.1, 33.2, 35.2 | locally uniform in t |
| 27.3 | 29.1, 33.1, 35.2 | the full gluing with contour, banks, sides, orientation |
| 27.4 | 28.1 | only "the forested wedge determines wedge and forest" |
| 27.6 | 28.1, 28.2, 33.1 | a Borel map that recovers wedge and chord |
| 28.1 | 29, 33.2, 35.2 | only ρ_1 = ρ_2 = 0: W_1 = W_2 = k-2, thin, W = 3k/2-2, thick |
| table of weights in 28.1 | 29.1 | walls have force k-4 on their own side, k/2-2 towards the other |
| compact stages, properness, closed gluing | 35.1 | as in F6 |

### 2.4 Library

| Need | Theorem | State |
|---|---|---|
| walls of a chordal counterflow line, any two weights, 0 < k < 4 | `InteractingSLE.IsCenteredCounterflowDriver.boundaryWalks_frontiers`, `.componentKernels`; literal forms `literalCounterflowFrontiers_holds`, `literalCounterflowComponentKernels_holds` | fits; the heights in the components are explicit in `IsComponentBoundaryData` |
| second wall given the first | `IGBlueprint.n5_3` | fits |
| reversal of SLE_k(a;b), a,b > -2, k < 4, in every chart | `n3_2` (`AdjacentReversal`) | fits |
| reversal of the critical chord, 4 < K < 8 | `n17_3` | fits |
| whole-plane counterflow, its lift, walls, disks, kernels | `n53_5` (`conicalConclusion`, with `occupiedLow`, `sectorShape`, `sectorFrontiers`, `conicalTraceLaw`) | fits for p.r ≥ period/2, that is W ≥ w |
| conical rays; second ray in the slit of the first | `n21_2`, `n29_8`, `n29_5` | fits |
| reversal of whole-plane SLE, k < 4 and 4 < K ≤ 8 | `n76_6` (`ordinaryReverse`) | fits, with zero drift |
| shrinking of swallowed disks, rooted fillings | `n49_2`, `n49_4`, `n60_1`, `n60_3` | for GapA |
| stable process, looptree, marked Poisson process of jumps | none found (index search: looptree 0 hits) | to be written; words from the draft of the stable processes |

`n76_6` still shows `sorry` in `ig-next/src`; in the merged tree it is proved (`ig-merge/IGBlueprint/S76Limit.lean:50`, from `n74_0` and `n74_3`). 76.2 to 76.5 are not used.

---

## 3. Nodes

Notation: 2 < k < 4 and p = 4/k where nothing else is said. X is `IsPosStable p 1`. b(t) = -inf_[0,t]X, X_{0-} = 0. J is the set of jump times, l_r the size, H_r(t) as in (stableproj), τ_x and τ_r(h) the strict passages. "Good path": 4.1.
Difficulty 1 (easy) to 5. Lines are my estimates of Lean lines.

### A. Paths and stable processes (the draft of the stable processes states 27.1, 27.2, 27.5; these are proof nodes)

**F1. Jumps of the stable process.** *Statement.* For 1 < p < 2 and X `IsPosStable p 1`: the point measure Σ_{r∈J} δ_(r,l_r) is Poisson with intensity dt ⊗ c_p z^{-1-p}dz; X has no negative jumps; there is one measurable function Φ of point measures with X = Φ(jumps) a.s., namely the limit of the compensated sums over jumps > 2^{-n}, locally uniform. *Proof.* Build N Poisson with this intensity. The compensated sums S^n are martingales; E sup_[0,M]|S^{n+1}-S^n|² ≤ 4M∫_0^{2^{-n}} z²Π(dz), summable, so S^n converges locally uniformly to a càdlàg X' with independent stationary increments whose jumps are the points of N. Its Laplace exponent is ∫(e^{-λz}-1+λz)Π(dz) = λ^p. One-dimensional laws are determined on λ ≥ 0, since E e^{-λX_t} is finite there; so X and X' have the same finite-dimensional laws, hence the same law on càdlàg paths, and "jumps are Poisson" and "X = Φ(jumps)" are events of the path. *Uses.* Mathlib (Doob in L², Laplace uniqueness), `IsPoisson`. *Difficulty 3, 900 lines.* Shared with 2.4 and 32.1.

**F2. Compensation and the strict pre-jump inequality.** *Statement.* (a) For X with marks m_r independent given X, of kernel K_l, and measurable F ≥ 0 of (time, path before the time, size, mark), predictable in the first two: E Σ_{r∈J} F(r,X_{<r},l_r,m_r) = E∫_0^∞∫ F(t,X_{<t},z,y)K_z(dy)Π(dz)dt. (b) A.s. for all r ∈ J and all 0 ≤ a < r: X_{r-} > inf_[a,r)X. *Proof.* (a) Step functions on left ends and sizes in (δ,∞), by independence of Poisson counts from the past; monotone class; δ → 0. (b) For rational a and sizes > 1/n take F = 1{X_{t-} = inf_[a,t)X}. The time integral vanishes: at fixed t the reversed path u ↦ X_t - X_{(t-u)-} has the law of X, so it is positive at arbitrarily small u. For real a choose a rational a' in (a,r). *Uses.* F1. *Difficulty 4, 900 lines.*

**F3. Passage, oscillation, strong Markov.** *Statement.* (a) For every a.s. finite stopping time S of a filtration as in `IsIncrFilt`, the marked increments after S are independent of 𝓕_S and have the original law. (b) E e^{-qτ_x} = e^{-xq^{1/p}}; a.s. for all x ≥ 0: τ_x < ∞, X_{τ_x} = X_{τ_x-} = -x. (c) A.s. X takes both signs in every [0,ε]; for every r ∈ J and ε > 0, inf_[r,r+ε]X < X_r. (d) X_t has a density for t > 0. (e) X is unbounded above and below. *Proof.* As in the text. (a) by dyadic times and right continuity. (b) by the stopped exponential martingale; q → 0; rational x; no negative jumps. (c) P(X_t>0) and P(X_t<0) do not depend on t and are positive (mean 0, not constant); germ 0-1 law; stopping times at jumps > 1/n. (d) |E e^{iξX_t}| = e^{-Ct|ξ|^p} with C > 0. (e) from (b) and scaling. *Uses.* F1. *Difficulty 3, 1100 lines.* Large overlap with 32.1.

**F4. A stable path is good.** *Statement.* Almost every path of X is a good path. *Proof.* What remains is (vertical): X_t - inf_[0,t]X = Σ_{r≤t}H_r(t) for all t. Let M be the running supremum, ξ exponential of rate q = λ^p. -inf_[0,ξ]X is exponential of rate λ, by F3(b). By reversal so is M_ξ - X_ξ, hence E M_ξ = 1/λ. By F2, E Σ_{r≤ξ}ΔM_r = (c_p/(qp(p-1)))E(M_ξ-X_ξ)^{1-p} = 1/λ. So the continuous part of M vanishes. Reversal at fixed t gives (vertical) at rational t. Both sides are right continuous: the intervals (X_{r-},inf_[r,s]X] of positive length are disjoint and lie in (inf_[0,s]X,X_s], which gives |S(t)-S(s)| ≤ X_s+X_t-2inf_[s,t]X. *Uses.* F1 to F3. *Difficulty 4, 900 lines.*

**F5. The pseudometric (deterministic).** *Statement.* For a good path: d_X is finite, a pseudometric, jointly continuous; d_X(s,t) ≤ X_s+X_{t-}-2inf_[s,t]X for s < t; (zeroX); X_t - inf_[0,t]X as a sum, also in the left-limit form X_{t-}-inf_[0,t]X = Σ_{r<t}H_r(t); at τ_x all H vanish and b = x; at τ_r(h) the older heights and b are as at r, H_r = h, the later ones 0; d_X(τ_x,τ_y) = |x-y|; d_X(τ_r(h),τ_r(h')) = d_{l_r}(h,h'). *Proof.* That of the text, 1.1 above. *Difficulty 3, 800 lines.*

**F6. The skeleton and the filled forest (deterministic).** *Statement.* For a good path: (a) S = [0,∞)/{d_X = 0} is a proper metric space, q_X : [0,∞) → S continuous, proper, onto. (b) Circles of different jumps are disjoint and do not meet the line. (c) π_r = H_r mod l_r and b are locally constant off the circle r, off the line. (d) For t outside the circle r there is a connected compact set that contains q(t), meets the circle, and meets it only at π_r(q(t)); the same for the line. (e) (Ŝ,d̂) of 2.1.2 is a proper metric space, S and each closed disk are closed subsets with the topology above; for x_n in distinct disks of a stage [0,τ_N], d̂(x_n, root) → 0; the stages are compact. (f) A map from Ŝ to a metric space is continuous if it is continuous on S and on each closed disk and the diameters of the images of distinct disks of each stage tend to 0. *Proof.* (a) b is 1-Lipschitz, tends to ∞; q([0,τ_n]) is compact. (b) For v < r: Σ_{v<r'<r}H_{r'}(r) = X_{r-}-inf_[v,r)X > 0, some 0 < H_{r'}(r) < l_{r'}, while every point of the circle v has H_{r'} = 0; the line in the same way from 0. (c),(d) by 2.1.5; for t in (r,τ_r(0)) descend from t to the level inf_[r,t]X; for t after τ_r(0) descend from t to inf_[r,t]X and go up the descent that starts at τ_r(0); for t before r descend from t to inf_[t,r]X and go up the same descent from τ_r(0). (e),(f) direct; finitely many l_r > ε before τ_N. *Uses.* F5. *Difficulty 3, 1000 lines.*

**F7. Times with one or two partners.** *Statement.* (a) For fixed t > 0 a.s. {s : d_X(s,t) = 0} = {t}, and q(t) is not on the line. (b) A.s. for every r ∈ J: {s : d_X(s,r) = 0} = {r, τ_r(0)}, and r ≠ τ_r(0). (c) A.s. for every r ∈ J and a.e. h ∈ (0,l_r): the class of τ_r(h) is {τ_r(h)}. (d) For fixed x > 0 a.s. the class of τ_x is {τ_x}. (e) If C ⊂ (0,∞) is a countable random set, enumerated measurably, independent of X, then a.s. all t ∈ C have (a). *Proof.* (a) oscillation on both sides, by reversal and by F3(c), then (zeroX). (b) An earlier partner contradicts F2(b). The first time at which X ≤ X_{r-} after r is a stopping time with immediate fall, so it equals τ_r(0); a contact before it with a jump away contradicts F2(b). (c) the same with the level X_{r-}+θl_r, θ fixed; Fubini in θ. (d) as (c). *Uses.* F2, F3, F5. *Difficulty 3, 700 lines.*

**F8. The clock.** *Statement.* A.s., locally uniformly in t, (forestclock) and its version for sizes in (ε,2ε]. If the ordered set of jumps with their sizes is given, X is a Borel function of it. *Proof.* Poisson counts with tail c_pε^{-p}/p: strong law along ε = n^{-1/p}, monotonicity in t and ε; then F1. *Uses.* F1. *Difficulty 2, 350 lines.* The same argument as (gapclock); one lemma for both.

**F9 (optional). Geodesics.** (S,d_X) is geodesic. Proof of the text. *Difficulty 3, 400 lines.*

**F10 (optional). Minimality in 27.2.** The relation d_X = 0 on [0,∞], ∞ alone, is the least closed equivalence relation that contains all (r,τ_r(0)). Extra property of the path: disjoint rational intervals have different infima (F3(d)). Proof of the text with S4. *Difficulty 3, 500 lines.*

### B. The forested line and the gluing

**L1. The law.** *Statement.* For each side s the forested line of side s is a probability law on records (4.2): X, and given X independent rooted disks D_r of law `diskAt` with perimeter l_r and one uniform root. The areas of the disks with r ≤ t have finite sum. *Proof.* Poisson process with marks. Finite sum: the area at perimeter l is l²V with E V^{p/2} finite, so Σ min(l_r²V_r,1) has finite mean on [0,t]; or by 26.1, since the areas are the durations of the gaps. *Uses.* F1, 24.5, kernels of §4. *Difficulty 2, 500 lines.*

**G1. Links and labels (deterministic).** *Statement.* Let z : [0,∞) → ℝ² be continuous, F closed with right inverse T of its clock, gaps (T_{v-},T_v), and x^j_v = z^j(T_v) good for j = L,R. In each gap z^j > z^j(T_{v-}) for both j; one coordinate returns to its value at the opening and the other ends at height l_v > 0; and no v is a jump of both. Then for s < t: T_{s-} and T_{t-} are linked in z^j iff d_{x^j}(s,t) = 0. A link between two retained times, T_{s-} or T_s and T_{t-} or T_t with s < t, gives d_{x^j}(s,t) = 0. For a jump r of colour j and 0 < h < l_r, the last time in the gap at height h is linked in z^j to T_{τ_r(h)-}. A link from inside a gap to outside is of the jumping colour, goes forward, at a height 0 < h < l_r, to a retained time t', and T_{τ_r(h)-} ≥ t' is linked to t'. *Hypothesis to keep*: a suffix minimum inside the gap is < l_r (it stands in 26.1). *Proof.* 1.1 and the text. *Uses.* F5. *Difficulty 3, 700 lines.*

**G2. The map from the two forests to the wedge.** *Statement.* In the coupling of 25.1, 26.1, a.s. there is a continuous proper onto map π from the disjoint union of the two filled forests to the intrinsic wedge (closed chain), with: π(q_L(v)) = π(q_R(v)) = η(T_v) for all v ≥ 0; on the closed disk r it is the closed disk map of the component; x ↦ π(q_j(τ_x)) is the bank j with its length. *Proof.* η(T_{v-}) = η(T_v), as both ends of a gap are at the root (25.1). The quotient maps exist by the first link test in G1 and 21.2. On the circle: the filling at the last visit of height h is at length h from the root (26.1) and has the same image as T_{τ_r(h)-} by G1. Continuity by F6(f): the image of a closed disk is η([T_{r-},T_r]), of small diameter as the durations are summable. Proper: bounded visits, by properness of η. Onto: every time is retained or in a gap. Banks: τ_x is a record of depth x (text of §22). *Uses.* G1, F6, 19.1, 21.2, 25.1 with GapA, 25.2, 26.1. *Difficulty 4, 900 lines.*

**G3. The fibres.** *Statement.* π(x) = π(y) iff x and y are joined by a finite chain of the identifications q_L(v) ~ q_R(v). So the wedge is the quotient. *Proof.* Lift every time: retained T_{v-}, T_v to the class of q_j(v), interior times to the disk. 21.2 for the half gives a chain of links; G1 and "a link inside a gap is an equality in the closed disk" (26.1) carry each link to the forests. Closed map, so quotient topology. *Uses.* G1, G2, 21.2, 26.1. *Difficulty 3, 500 lines.*

**G4. 27.3 as a statement about laws.** *Statement.* Let (𝒲,Γ) be the weight-w wedge with independent critical chords. There is a Borel map A = (A_L,A_R) with: A(𝒲,Γ) has the law forested line(L) ⊗ forested line(R); G2 and G3 hold, η(T_v) being the chord read from 0 outwards; the disks of A_L are the components on the right of the inward chord, those of A_R the components on its left. Each root is visited by the chord exactly twice, and a.e. point of each circle exactly once. *Proof.* Laws by 2.4 and 26.1: given the two paths the disks are independent with kernels that use only their own jump. A is read from the chord: components in the order of swallowing, perimeters, roots, sides; time by F8. Visits by F7(b),(c),(e) and G3. *Uses.* F7, F8, L1, G2, G3, 2.4, 25.1, 26.1. *Difficulty 3, 600 lines.*

**O1 (optional, for the surface reading). The order is intrinsic.** *Statement.* There is a set 𝒢 of full measure of records of side s such that a homeomorphism between the filled compactified forests of two records in 𝒢, which respects the two ends and is on each open disk an equivalence of quantum surfaces, forces equality of the records. *Proof.* 27.4 without measurability. The line is the intersection of all compact connected sets that contain both ends; the projection of y to a circle is the common point of all compact connected sets that contain y and meet the circle (F6(c),(d)); both notions are preserved. Order: different line projections; or one circle projects to a nonroot point of the other; or the *stack property*: if r < s are jumps with b(r) = b(s) and H_r(s) = 0, there is a jump a < r with 0 < H_a(s) < H_a(r) < l_a. Then F8. The stack property a.s.: with N_r = [inf_[0,r]X, X_{r-}] minus the union of the open intervals (X_{a-}, inf_[a,r]X), a < r, which is null by (vertical) and known at time r, inf_[r,r+e]X is X_r minus an exponential variable for e exponential, so inf_[r,·]X spends no time in N_r; just before s it is constant, by F2(b). *Uses.* F2, F3, F6, F8. *Difficulty 4, 1000 lines.*

**O2 (optional). The same for forested wedges.** Singly or doubly forested wedge of weight W > 0: an equivalence of the surfaces that respects the two ends gives an equivalence of the background wedges and equality of the forests. *Proof.* Text: a closed disk is a background disk iff it meets every compact connected set that joins the ends; a.s. no forest disk projects to a residual point of a thin bank (F2(a) with b(ξ) exponential). *Difficulty 3, 700 lines.*

**O3 (optional). 27.5, one law for the two placements.** Surface code (4.3): (b(r), l_r, D_r, H_{r_i}(r_j) mod l_{r_i}) has the same law as with -H. *Proof.* Either 2.1.4, *250 lines* after 33.1, or that of the text, *1000 lines*, from F3 and F5 alone. *Difficulty 2 or 4.* The optional total counts 300 lines.

### C. The forests determine the wedge

**U1. The remaining bead lies in the loop.** *Statement.* A.s. for every gap (a,b') with component D and every [s,t] ⊂ (a,b'), s < t: for all rational q < b' near enough to b', [s,t] lies in the open traversal interval of one bead E of the past at q; the open bead is contained in D; it is the component of D minus the filling on [q,b'] that contains η(u) for a.e. u ∈ [s,t]; its closed traversal interval lies in [a,q] and is the closure of the times at which the filling is in it; its marks and its area-timed filling are functions of the filled disk (D,β_D), a, b' and q. *Proof.* The returning colour satisfies Z^i_q < min_[s,t]Z^i for q near b', so no record seen from q lies in [s,t]; GapD. ∂D ⊂ F_{b'} ⊂ F_q by GapC. Text for the rest. *Uses.* GapC, GapD, 19.1, 21.2, 25.2. *Difficulty 4, 700 lines.*

**U2. Path from forests and loops.** *Statement.* Let A be the two forests and B the area-timed fillings of their disks. There is a Borel map that gives Z on [0,∞) from (A,B) a.s. *Proof.* T_v is the sum of the areas of the disks with label ≤ v, for both colours (T is a pure jump subordinator, 2.1), so Z is known on F. Take two samples of Z which are independent given (A,B). By U1 and GapB the increments inside every gap agree for a.e. pair, hence for all by continuity. So the samples agree a.s., and Z is a Borel function of (A,B). *Uses.* U1, GapB, 2.1, F8. *Difficulty 3, 500 lines.*

**U3. 27.6.** *Statement.* There is a Borel map Rec with Rec(A(𝒲,Γ)) = (𝒲,Γ) a.s.; so under the product law of two forested lines, A∘Rec = id a.s. *Proof.* The half, with its chord, is a function of Z (23.3, half version), so C = (𝒲,Γ) is a function of (A,B). By 25.1 the law of B given C depends on A only, so B and C are independent given A. For bounded f: E[f(C)|A] = E[f(C)|A,B] = f(C). A countable separating family gives Rec. *Uses.* U2, G4, 23.3, 25.1. *Difficulty 3, 450 lines.*

### D. Counterflow lines on wedges (28.1)

Here 0 < k < 4, W_i = k-2+kρ_i/4 ≥ 0, W = W_1+w+W_2, δ_K = K/2-4.

**C1. Walls and middle of SLE_K(ρ_1;ρ_2) in ℍ.** *Statement.* Let ρ_1,ρ_2 ≥ δ_K and η' of law `adjLaw K ρ1 ρ2`. A.s. there are two simple proper curves w_L, w_R from ∞ to 0, w_L weakly left of w_R, contained in the range of η', which lies between them, with laws: w_R has weights (W_2-2; W_1+w-2) and w_L has (W_2+w-2; W_1-2), left and right as seen from ∞; if W_i = 0 the wall is the corresponding half-line. Given w_L, w_R has weights (W_2-2; w-2) in the components on the left of w_L (seen from ∞). Given both walls, η' runs through the components between them in order from 0 to ∞, and its pieces are independent of law `critical K`. *Proof.* Use the field with heights H_- = πχ-λ'(1+ρ_2), H_+ = -πχ+λ'(1+ρ_1) and the walks of angle ±π/2. `boundaryWalks_frontiers` gives position and inclusion. `componentKernels` with `IsComponentBoundaryData` gives the heights ±λ' on both sides of each component, on connectors too, since then b = ∓λ' there (1.1); this is the critical word. Given one wall: `n5_3` with height difference πχ. *Uses.* also the bridge between the curves of InteractingSLE and `IGBlueprint.Curve`, and between `IsLiteralCounterflowDriver` and `adjLaw`. *From IG*: law of field and curve jointly, a.s. for one field; no uniformity in the angle. *Difficulty 5, 1300 lines* (most of it bridge).

**C2. Walls in the direction of the counterflow line.** *Statement.* For W_1,W_2 > 0, read from 0 to ∞, w_L has law SLE_k(W_1-2; w+W_2-2), and given w_L the wall w_R has law SLE_k(w-2; W_2-2), independently in the components on the right of w_L. If W_1 = 0 or W_2 = 0, only the other wall remains, of law SLE_k(w-2; W_2-2) or SLE_k(W_1-2; w-2). For 4 < K < 8 the middle pieces read backwards are critical chords from exit to entry. *Proof.* `n3_2` for each wall, in every component chart; `n17_3`. *Uses.* C1. *Difficulty 3, 500 lines.*

**C3. Left and right of the curve.** *Statement.* A.s. every component of ℍ∖η' lies outside w_L, or outside w_R, or in one component between the walls, and in the last case it is left or right of the critical piece there. The walls are functions of η'. *Proof.* Inclusion and emptiness from C1: the open left side of w_L contains no point of η' and w_L ⊂ η' ∪ ℝ, so its components are components of ℍ∖η'. *Uses.* C1. *Difficulty 3, 400 lines.* The form depends on the word `sector` of the draft of the surfaces.

**C4. 28.1, first half.** *Statement.* For 0 < k < 4, ρ_i ≥ δ_K, η' independent of 𝒲_W, bead by bead if W < k/2: the exterior left of w_L, the part between the walls with its critical pieces, and the exterior right of w_R are independent, of laws 𝒲_{W_1}, 𝒲_w with independent critical chords in its beads, 𝒲_{W_2}. 𝒲_0 means no open bead. Lengths match along each wall. *Proof.* 15.4 for the first wall, then for the second in the remaining wedge, independent of the first exterior (normalization rule of §13); the pieces are independent of the field given the walls. *Uses.* C2, C3, 15.4, §13. *Difficulty 3, 600 lines.*

**C5. 28.1, second half, 2 < k < 4.** *Statement.* The left side (left exterior with the components left of the middle) and the right side are independent forested wedges of weights W_1, W_2: background 𝒲_{W_i} and an independent forested line, of side L on the right bank of the left exterior, of side R on the left bank of the right exterior, glued by length. There is a Borel map which recovers (𝒲_W,η') from the two sides. *Proof.* Reverse the critical pieces (C2) and apply G4: L is right of the inward chord, so left of η'. The line of the forest j is the bank j of the middle (G2), matched by length with the exterior. Inverse: U3 for the middle, then the inverse of 15.4 twice, then join the pieces of η'. *Uses.* C2, C4, G4, U3, 15.4. *Difficulty 3, 500 lines.* For the surface reading add O2.

### E. Counterflow lines on cones (28.2)

2 < k < 4, W ≥ w, ρ = 4W/k-2.

**K1. The two banks and the middle.** *Statement.* Let η' have law `wpTrace K ρ 0`. A.s. a lift of η' to the logarithmic cover has two proper simple walls, lifts of curves a, a' from 0 to ∞. a has law `wpTrace k (W-2) 0`. If W > w, then given a the curve a' runs through the slit of a with independent chords SLE_k(W-w-2; w-2). If W = w, a' = a and the two lifts are neighbours. The components between the two selected lifts are bounded, project injectively and disjointly, and given the walls η' crosses them, in order, with independent critical chords. *Proof.* `Seed` with p.q = k, p.r = Wλ and zero logarithmic coefficient; p.sector K holds iff W ≥ w. `n53_5`: `conicalTraceLaw` gives ρ = r/λ'-2; `occupiedLow` the kernels; `sectorShape` and `sectorFrontiers` the geometry; its last clause the case r = period/2. Laws of the walls: `n21_2`, `n29_8`, common phase. The path of 53.5 runs from ∞ to 0; `n76_6` (case 4 < q ≤ 8, q/2-4 ≤ ρ) turns it, and `n17_3` turns the middle chords. *From IG*: one field, two angles at distance π, a.s. *Difficulty 4, 900 lines.*

**K2. 28.2.** *Statement.* For a weight-W cone and η' independent of it: the components surrounded by the lift on its left form a forested line of side L, those on its right one of side R, the remaining components a wedge 𝒲_{W-w} (nothing open if W = w); the three are independent, and a Borel map recovers cone and η'. *Proof.* 16.2 for a gives 𝒲_W; if W > w, 15.4 for a' gives 𝒲_{W-w} ⊗ 𝒲_w, the second between the walls; G4 with reversed chords in 𝒲_w. Inverse: U3, then 15.4, then 16.2. *Uses.* K1, 15.4, 16.2, G4, U3. *Difficulty 3, 700 lines.* (Includes the sorting of the components, by injectivity of the projection on the disks between the walls.)

### Table and order

| Node | Lines | Needs | | Node | Lines | Needs |
|---|---:|---|---|---|---:|---|
| F1 | 900 | – | | G4 | 600 | F7 F8 L1 G3, 2.4 25.1 26.1 |
| F2 | 900 | F1 F3(c) | | U1 | 700 | GapC GapD, 19.1 21.2 25.2 |
| F3 | 1100 | F1 | | U2 | 500 | U1, GapB |
| F4 | 900 | F1–F3 | | U3 | 450 | U2 G4, 23.3 25.1 |
| F5 | 800 | – | | C1 | 1300 | IG I 1.4, n5_3 |
| F6 | 1000 | F5 | | C2 | 500 | C1 |
| F7 | 700 | F2 F3 F5 | | C3 | 400 | C1 |
| F8 | 350 | F1 | | C4 | 600 | C2 C3, 15.4 |
| L1 | 500 | F1, §4 | | C5 | 500 | C4 G4 U3 |
| G1 | 700 | F5 | | K1 | 900 | n53_5 n76_6 n29_8 |
| G2 | 900 | G1 F6 GapA, 19.1 21.2 25.1 25.2 26.1 | | K2 | 700 | K1 G4 U3, 15.4 16.2 |
| G3 | 500 | G2 | | GapA to GapD | 1200 | §§19, 22, 25, 26 |

Sum of the 23 nodes: 16,400. The four gap statements belong to other sections and come on top: 17,600.
Optional: F9 400, F10 500, O1 1000, O2 700, O3 300: 2,900.
**Can begin at once, without any quantum surface**: F1, F3, F5, F6, G1, then F2, F4, F7, F8. **At once from the IG library**: C1, C2, C3, K1.

### Which nodes give which statement

| Statement | Nodes |
|---|---|
| 27.1 | F4, F5, F6, (F9) |
| 27.2 | F7, (F10) |
| 27.3 | G1, G2, G3, G4 |
| 27.4 | (O1, O2) |
| 27.5 | (O3) |
| 27.6 | U1, U2, U3 |
| 28.1 | C1 to C5 |
| 28.2 | K1, K2 |

---

## 4. Words

### 4.1 Good path (for the draft of the stable processes)
x : ℝ≥0 → ℝ, càdlàg, x 0 = 0, no negative jump, unbounded below, and
(i) for every jump r and ε > 0: inf_[r,r+ε]x < x r;
(ii) for every jump r and a < r: inf_[a,r)x < x_{r-};
(iii) for every t: x t - inf_[0,t]x = Σ_{jumps r ≤ t}H_r(t).
Always inf_[0,t] includes the value x_{0-} = 0. Passages are strict: τ_x = inf{t : x t < -x}. The convention for 0-: `Function.leftLim` at 0 gives x 0 = 0, as wanted.
From these, exactness of passages follows (no negative jump). It is a class of functions, so it can be used for left and right, for shifted paths and for X^- in 35.1.

### 4.2 Forested line: two meanings, to be fixed now
- **Record** (recommended for the items): (side s; path x; for each jump r a quantum disk with one boundary mark), up to equivalence of each disk. Law: L1. σ-algebra: that of the path and of the marked list of disks. Contour, line, heights are functions of it.
- **Surface**: the filled space with its disks, contour and time forgotten. σ-algebra: the invariant events. By O1 it has the same information up to null sets.

DMS define the forested line from the process and glue "according to the natural time parameterization of the outer boundary", so the record is a faithful reading. The surface reading is stronger in "determine" and needs O1, O2; it is also the only reading in which 27.5 has a content.

**The text changes between the two silently**: 27.3 "forested lines", "outer contours": record. 27.5 and the statement of 27.6, "common oriented beaded-surface law": surface. 28.1, "read … by Lemma 27.4": from surface to record.

### 4.3 Side, placement, orientation
The clockwise coordinate from the root on the disk r is h for side L and l_r - h for side R, h the remaining height. In increasing contour time h decreases: L is swept counterclockwise, R clockwise. In area time inside the gap the visits on the circle go the other way (h increases). Side L lies on the **right** of the inward chord and on the **left** of the outward one. Put `Side` into the type of the record. For the surface code use the clockwise coordinate only.

### 4.4 The gluing (statement of 27.3, 27.6)
"The chord cuts the wedge into two forested lines with boundaries identified at equal times" is to be written as: there is π from the disjoint union of the two filled forests to the closed chain of the wedge, continuous, proper, onto; conformal with equality of fields on each open disk, onto the components of the complement of the chord, by sides; π∘q_L = π∘q_R = the chord read from 0, in natural time; the fibres are those generated by q_L(v) ~ q_R(v); the lines go to the banks by length. All with one Borel map A.

### 4.5 Others
- **Filled forest**: (Ŝ,d̂) of 2.1.2. Its one-point compactification only in O1.
- **Forested wedge of weight W ≥ 0**: triple (wedge of weight W, side of the bank, independent forested line). W = 0: no bead, only the line. Doubly forested: two independent forests. Glued by length on the closed bank, residual points of a thin bank included.
- **Inward, outward**: outward is from the tip 0 (opening) to ∞. The critical chord of 27.6 is inward, the counterflow line of 28.1 outward. Never write "chord" without the direction.
- **Determines**: a Borel map R with R(observation) = object a.s.; `IGBlueprint.Recovers`.
- **Independent chords in the beads**: product law *given* the wedge. `rawDecorated` in the draft of the surfaces.
- **τ** has two meanings: τ_x from time 0, τ_r(h) from the jump r. **F**: the set of ancestor-free times; **F_t**: the image η([t,∞)). **k**: γ²; the edition uses the same letter. Use different names in Lean.
- **Natural time**: the local time with E e^{-λX_t} = e^{tλ^p}. The *same* constant on both sides. Every other normalization multiplies both clocks by one factor.

### 4.6 Comparison with `MoT/LevTree.lean` (read 12-24, not compiled by me)
The words agree with the text and with this report: `height` = H_r(t), `lineCoord` = b, `lineTime` = τ_x, `circleTime` = τ_r(h), `loopDist` = d_X, `contour` = q_X, `linePt`, `circlePt`, `contourRel` = the relation on [0,∞]. `lemma_27_1`, `lemma_27_2`, `lemma_27_2_time`, `lemma_27_5_stable` are true as written there, by the proofs above. Three remarks:
- `IsLooptreePath.geodesic` and the minimality clause of `lemma_27_2` make F9 and F10 (900 lines) necessary. No later statement uses them. Move them to separate optional theorems.
- **Missing there, and used in 27.3 to 27.6, 29, 33, 35**: the strict pre-jump inequality (F2(b)), immediate fall after every jump (F3(c)), disjointness of circles and line and local constancy of the projections (F6(b),(c)), the values of all coordinates at the passage times (F5), singletons at line points (F7(d)), and the clock (F8).
- `lemma_27_5_stable` is exactly the surface code of 4.3. It is the self-contained form of O3 (1000 lines). With 33.1 the short way is open.

`IsPosStable p 1` is the normalization of 4.5.
