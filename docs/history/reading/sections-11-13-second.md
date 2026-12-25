# Second reading of the shorter ways in Sections 11 to 13

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

| | Subject | Verdict |
|---|---|---|
| 1 | 11.5, 11.6 without weak limits (11-J, 11-S, 11-M, 11-C) | **HOLDS**, every w > k/2 and the mirror case. Four details to write into the nodes |
| 2 | Section 13 in one half-plane wedge (13-F, 13-A, 13-B, 13-U, 13-T, 13-V) | **HOLDS WITH REPAIR.** 13-F lacks one clause (independence of the two sides of a ray). It is proved below. No circle |
| 3 | Critical weight by decreasing sectors (13-K) | **HOLDS WITH REPAIR.** The continuity of the wedges at k/2 must be a statement of its own; proof below. Of 11.7 only the hull bound (11-H) remains |
| 4 | Local removability (12-R1 to 12-R4) | **HOLDS WITH REPAIR.** The statement is true for all k < 4. The last step of 12-R3 uses 12-R1 where its hypothesis fails; 12-R4 "as 12-R3" uses a neighbourhood property which is false for k > 8/3. Both repaired below |

I found no counterexample to any *statement* of the reading of Sections 11 to 13. The text's way can be dropped once the repairs are in the nodes.

*Method.* I derived each argument myself, then compared it with the reading of Sections 11 to 13 and the text. The definitions behind `n5_3` and `n4_5`, and the library statements named here, were read in the sources. Nothing was compiled. Numerical checks: a test file (Section 5).

Letters as in the reading of Sections 11 to 13: k = γ², W_w wedge, "(l;r)" = `adjLaw k l r`.

---

## 1. 11.5 and 11.6 without weak limits: HOLDS

### My derivation
Terminal picture: J = K₀−C, curve η independent of K₀, slit η[0,T], f: ℍ → ℍ∖η[0,T], H = f^*J, height b = b_N.

1. **The scale.** J+b = K₀+(b−C). Since b is independent of (K₀,η,T,C), replacing b−C by b costs E min(1,|C|/N) for the *whole* record (K₀,η,T,·). After this ε₀ is a function of (K₀,b) alone. So η/ε₀ has exactly the law of η and is independent of the zoomed field. This is an exact identity before the limit. Only the field on a window has a limit (11-Za), in total variation. T is a function of η, and t_N = T/ε₀² → ∞ because T > 0.
2. **Exact normalization.** Put F_N(z) = f(−1+ε_L z)/ε₀. All heights are the same b, so F_N^*J_N is the zoom at −1. Outer lengths are transported, so ν_J([f(−1−ε_L),0]) = e^{−γb/2} = ν_J([−ε₀,0]), hence F_N(−1) = −1. Also F_N(0) = 0 at the left access, F_N(∞) = ∞. So F_N is *equal* to the map F_{t_N} of 11-J for the curve η/ε₀.
3. **The two charts.** ψ_t = F_t^{-1}∘F maps ℍ onto the part of ℍ left of the simple curve F_t^{-1}(η(t,∞)), which goes from a_t > 0 to ∞. This is a Jordan domain; ψ_t is real and increasing on (−∞,u_t) and reflects to a univalent map on B(0,u_t) fixing 0 and −1.
   *Elementary bound* (instead of Borel–Carathéodory): for g univalent on the unit disk, g(0) = 0, g'(0) = 1, growth gives |g| ≤ 2 on |z| = 1/2, so |a_n| ≤ 2^{n+1} and |g(z)−z| ≤ 16|z|² for |z| ≤ 1/4. With g(−1) = −1 after scaling, for u_t ≥ 32 and |z| ≤ u_t/4:

   |ψ_t(z)−z| ≤ 32 |z|(1+|z|)/u_t, **real points included.**

   The right side depends only on u_t, and u_t → ∞. As η/ε₀ has a *fixed* law and t_N → ∞ in probability, the error tends to 0 in probability.
4. **Passage to the limit.** Couple so that J_N = h on B(0,R_N), the whole curves are equal, R_N → ∞, with probability → 1. Then (F_N^*J_N, G_N^*J_N) → (F^*h, G^*h) in probability, tested on countably many tests. By 11-P the laws of the left sides tend in total variation on windows to W_w ⊗ W_2. Hence the law of (F^*h,G^*h) *is* W_w ⊗ W_2.
5. **Lengths.** 11-L is right (Lusin, Polish space ℝ^ℕ). The quantiles are functions of the field on a window with probability → 1.

### Answers to the questions
* *Is total variation real?* Yes, in the two places where it is used: 11-P (pair) and 11-T (field on a window together with the whole curve). It is **not** claimed, and not needed, for the triple of the three zooms together.
* *Both banks:* F_N = F∘ψ^{-1} also at real points, so F_N(q_N) → F(q) if q_N → q, on the outer ray and on the slit.
* *Terminal root:* ψ fixes 0; lengths have no atom at 0; s = 0 is included by continuity.
* *Every w > k/2:* α = (k+2−w)/γ < Q exactly then, and θ_* = α−2/γ < Q. The reverse gap has dimension 3−2w/k < 2 and dies; the forward gap has 1+2w/k > 2 and is transient. Dimensions ≤ 0 (w ≥ 3k/2) and negative α are harmless.
* *Mirror:* reflect W_{w+2} (invariant) and the curve ((w−2;0) becomes (0;w−2)). Passing from the unit left to the unit right chart is a dilation read from the field; the independent curve is invariant.
* *11-M:* `theorem1_3_proved` has exactly the needed field, (2/√k)log|f_T|+Q log|f_T'|+X∘f_T with X free modulo constants, independent of the driver. The extra term −α log|f_t−Z_t| has equal values at paired points, so it weights both images by the same function on the slit. Pairs identified at time t stay identified later. Every interior pair is identified before T.

### Details to write into the nodes
* **a (11-C).** F_N^*J_N is tested on supp φ. One needs supp φ ⊂ ψ_N(ℍ), true for large N because ψ_N → id near supp φ (Rouché). The transported tests converge with all derivatives (Cauchy), with supports in a fixed compact subset of D.
* **b (11-C, right side).** G_N(1) = p_N, the point with ν_{J_N}([0,p_N]) = 1. In the coupling p_N equals p = p(h) with probability → 1. State the mirror half of 11-J for maps with G(1) = p, p > 0 arbitrary; then ψ fixes 0 and 1.
* **c (11-J).** State the bound of point 3, not only convergence. It makes the random time t_N trivial: P(u_{t_N} ≤ M) ≤ P(t_N ≤ t)+P(u_t ≤ M).
* **d (library).** `Lib/Koebe.lean: norm_ratio_sub_one_le` bounds g²/(z²g')−1, not g(z)−z. For c only the growth bound is needed.

---

## 2. Section 13 in one half-plane wedge: HOLDS WITH REPAIR

### What `n5_3` says
`theorem n5_3 (P) (k d) (hk : ordinary k) (hd : 0 < d) (wL wR : Word) (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR) (h4 : k = 4 → …) (h L R) (hl : PathOf k wL P h L) (hr : PathOf k wR P (shift h (−d)) R)`

* **Weights, force points:** any finite words, any positions, all partial sums > −2 on both sides (`legal`). More than we need: ours have one mark on each side, at 0.
* **Angles:** only d > 0, **no upper bound**. So large T is allowed.
* **Range:** 0 < k ≤ 4; `h4` is void for k < 4.
* **Conclusion:** given L, in *every* pocket on the right of L at once, R is the path of the pocket field with weight d/λ−2 towards L and `wR`'s weights on the ray; it is a function of the pocket field; the fields are independent over the pockets **on that side**. The same for L given R.
* **Our case:** position x has heights (1−x)λ, (T−1−x)λ. For x < y: d = (y−x)λ, weights (y−x−2; T−y−2), and (x−2; y−x−2). This agrees with (eq:fan).
* Passing from "a word with the same partial sums" to `adjLaw`: `Lib/N14_1Cum.lean: chordal_eq_of_cum`. Existence of the fan as functions of one field: `Lib/N15_6.lean: exists_fieldGraph`, `fieldGraph_graphPath`.

### The missing clause
13-U cuts cell j by the ray a+b (right of ray a+2j) and also uses the rays to the left of a+2j. It needs that, given a ray, what is on its left and what is on its right are **independent**. `n5_3` says this for one side at a time. 13-F (a) to (c) does not contain it, and the reading of Sections 11 to 13's sentence "the only input for the laws is `n5_3`" is right only with the argument below.

**13-F(d).** *Given R_i, the family (R_j)_{j<i} and the family (R_j)_{j>i} are independent. Hence x ↦ R_x, over any finite set of positions, is a Markov chain in both directions; also given independent quantum data.*

*Proof A (shortest).* The second clause of `n4_5`, `Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w)`: given the path, the fields of all eligible pockets, **of both sides**, are independent. For a legal word every pocket is eligible. By `n5_3` the left family is a function of the left pocket fields, the right family of the right ones. Finite choices of pockets generate the two σ-algebras.
*Proof B (from `n5_3` alone).* Reveal the rays from right to left. Under the conditional law given R_n apply `n5_3` in each left pocket to its own field, and so on. Each time the kernel of the next ray in normalized charts depends only on the last ray. So the sequence is a Markov chain, and past and future of a Markov chain are independent given the present. □

Use A; add `n4_5` to the inputs of 13-F.

### My derivation
* **P_w for w ≤ k/2 (13-A).** In W_{4+w}, rays at 2 and 2+w. The two single cuts have ambient w+4 and widths (2,w+2), (w+2,2). Both widths exceed k/2, because w+2 > 2 > k/2; this is where k < 4 enters. So 11-C applies, and the outer domains U, V are single Jordan domains. A ⟂ (B,C) and (A,B) ⟂ C give independence of all three. P_w = law of B; no cone. Reflection invariance follows from the kernels alone: (w;0) for R and (0;w−2) for L given R reflect to (0;w) for L and (w−2;0) for R given L.
* **13-B.** Widths u, 2−u, u in W_{2+u}. Both outer cuts have weight 0 on one side, so U and V are single domains even if u < k/2. The right marginal is known for all u; reflect for the left one. Correct.
* **13-U.** Grid from the right: remaining width a+2i+2, cut at a+2i, right width 2. Cell j is cut at u with (u−2;−u), 0 < u ≤ 2, j+1 ≤ ⌈b/2⌉ ≤ m−2. Each union [a+2i,a+b] has width s+2 > 2 > k/2, so its two bounding rays meet only at the ends: a Jordan domain. For [0,a+b] use the grid from the left; its remaining widths are ≥ 2, and if a union is formed then a+b > 2, so the ray a+b misses the negative ray.
* **The union is the wedge.** Orientation of 12.2: the *inverse sample* is the first (removable) configuration, the actual one the second, which needs only "Weldable". I checked its conditions:
  - *middle ray:* beside the ray a+2i+2, cell i and [0,a+2i+2] are the same surface, and cell i+1 and [a+2i+2,·] are the same surface. The cut at a+2i+2 (13-A) matches, so the two lengths agree;
  - *ray a+b:* its measure is *defined* as the sum over the components of [a+2i+2,a+b], so contacts are null by definition. No earlier law of this bank is used; afterwards it is identified as the ordinary length;
  - *field recovery in every dilation:* 3.3, given the geometry, in the Jordan chart. The wedge field is locally GFF plus continuous. No law of the sector is used;
  - *independence of [0,a] and of the unused cells:* by 13-F(d).
* **13-T.** Given (h, R_{a+b}) the ray a has kernel (a−2;b−2) in the components on the left of R_{a+b}. Each left component of ℍ∖R_a lies in one bead of [0,a+b]. At a pinch of the ambient chain all three curves pass through the point.

### Answers to the questions
* **Change of ambient wedge, refinement:** consistent, because the law of [x,y] is always *computed* to be P_{y−x}. For general T cut W_T by 13-T at x, then the right part at y−x.
* **All real positive weights:** each pair (a,b) has its own T = a+2m and its own finite grid. No limit in the weight, no additivity argument, **no measurability or monotonicity of w ↦ P_w** is needed.
* **Circles:** none. Order: 11-C → 13-A → 13-I (12-E3) → 13-B → 13-I → 13-U → 13-T → 13-V, 13-K. 12.2 is deterministic; 13.4 is used only afterwards; 15.4 is not used. At w = k/2 the letter P_{k/2} is a definition until 13-K, and nothing before 13-K uses P_{k/2} = W_{k/2}.
* **Strength for later sections:** full.

| Used in | What is used | Supplied by |
|---|---|---|
| §15 (21-thin) | 13.3 for (w, w+2), or for (w, k+2−w) in the reading of Sections 14 to 16's way; 13.4 with O_L ∪ O_R; 12.2; finitely many cuts "by induction" | 13-T, 13-V, 12-E2, 13-T iterated |
| §16 (22-zip) | 15.4, 12.1 and 12.2 as method; `s:circle` only in a remark on the order of use of IG IV, which becomes empty | nothing new |
| §28 (42-general) | order of the two cuts of (eq:fan); "conditional normalization observation" | 13-F(b),(c),(d) |

  No label of 13.1 or 13.2 is cited outside Sections 11 to 13. Section 16 still needs 9.1 for itself.

---

## 3. The critical weight by decreasing sectors: HOLDS WITH REPAIR

### My derivation
1. **Laws.** Fix T > k/2+3 first, then y ∈ (1,2), x_n ↓ k/2 with x_n < k/2+1/2. By 13-T at y in W_T, then at x_n in P_{T−y}, [y,y+x_n] ~ P_{x_n} = W_{x_n} and [y,y+k/2] ~ P_{k/2}. (Take it from 13-T, not from 13-U, whose T depends on y; the exceptional set of y depends on T.)
2. **Choice of y.** For fixed T, g_z(x) = P(z left of the ray x) is a function of the law alone and monotone in x. All but countably many y make y+k/2 a continuity point for all rational z. Then almost surely a rational z which is left of all rays y+x_n is left of the ray y+k/2.
3. **Kernel.** The interior of ∩S_n has its rational points in S, so lies in the interior of the closure of S, which is S (Jordan domain; the rays y and y+k/2 do not meet since k/2−2 = `avoid k`, and `n5_1` includes equality).
4. **Charts.** In the chart of the right side V of the ray y, reflect in the negative ray and normalize −1 ↦ p, positive derivative, where p is the point at length 1 from 0. p is **the same for all n**, because the bank of S_n on the ray y is the bank of V. The maps fix 0 and ∞ by symmetry and monotonicity. `InteractingSLE/Foundations/Complex/Kernel.lean: tendsto_deriv_of_antitone` gives the locally uniform convergence for decreasing domains directly (transport the ball to ℂ∖[0,∞)).
5. So the fields in the unit left chart converge almost surely on tests, the laws are W_{x_n}, and with 13-W below P_{k/2} = W_{k/2}.

### The statement which must be added
**13-W.** *As W ↓ k/2, W_W in the unit left chart converges in law, on finitely many tests, to W_{k/2} (first-hit description) in the unit left chart.*
*Proof.* d = (W−k/2)/γ ↓ 0. Couple in the first-hit chart: the same lateral field Y, X^d(−t) = −|B⃗_t+d t e|, X^d(t) = √2 B_t+d t. Then |X^d(x)−X^0(x)| ≤ d|x|.
(i) *Bands.* On a compact band the length measure is multiplied by exp(γ(X^d−X^0)/2) → 1 uniformly.
(ii) *Root.* Unit lateral bands have finite mean length (5.1). By (eq:Rdecay) with λ₀ = γ/2, E ν^d((−∞,−J]) ≤ C Σ_{j≥J}(1+j)^{−3/2} ≤ C'J^{−1/2}, uniformly for 0 ≤ d ≤ 1.
(iii) So ν^d((−∞,x]) → ν^0((−∞,x]) in probability for each x. The limit is continuous, strictly increasing and unbounded in x (also at d = 0). Hence the place x_d where the length from the root is 1 converges to x_0.
(iv) The field translated by x_d, tested on φ, converges, since translation is continuous on tests and X^d → X^0 on bands. □

This is G10 of the reading of Sections 11 to 13 with its proof. Size: about 200 to 300 lines on top of 13-K, if (eq:Rdecay) is available from Section 6.

### What Section 15 still needs of 11.7
Only the hull bound, at one place (20-incoming, line 130: the new driver is bounded on bounded times, so the capacity goes to infinity). I verified 11-H: K_t ⊂ [−M,M]×[0,2√t]; in the reverse flow the height grows by at most 2√t, and (X−M)² decreases at rate at most 4. The convergence of the critical curves, (eq:near), and the convergence of (F,v,p) are cited nowhere else. 11.8 is not cited outside Sections 11 to 13. The uses of the weight k/2 in 15.4 (either width, or the sum) are covered: 13-T and 13-V hold for P_{k/2}, then 13-K.

---

## 4. Local removability: HOLDS WITH REPAIR

### The statement is true
For all 0 < k < 4: (i) l, r > −2, c ~ `adjLaw k l r`, every open U ⊂ ℍ; (ii) whole-plane SLE_k(ρ), ρ > −2, every open U ⊂ ℂ∖{0} (a mark inside U is then removed as an isolated point). Almost surely for all U at once: S: U → ℂ continuous, holomorphic and injective off the trace, is holomorphic and injective on U. The cover by arcs depends only on the curve, so "all U at once" costs nothing.

Checked in the proof: a_I² ≤ C area(F(box)); boxes of one level overlap boundedly; Σc_I² < ∞ from injectivity off the trace; ‖diam F(I)‖_{ℓ²(level n)} = O(2^{−δn/2}), which also gives area A = 0, so that need not be assumed; Σ_{I: F(I)∩L≠∅} c_I < ∞ for almost every line; |S(b)−S(a)| ≤ ∫_{[a,b]∖A}|S'|; Cauchy–Riemann weakly, then Weyl. Exponents: any ε < 1−k/8 serves; the library's 1/8 (`ae_measure_infDist_le_pow`) is enough because 1−k/8 > 1/2. Rohde–Schramm Hölder holds for k < 4 (`RevMapHolder`: for each fixed time, in the reverse form, which has the law of the inverse map at that time).

### Failure 1: the last step of 12-R3
12-R1 assumes the *whole* arc A = F(I₀) ⊂ U and S holomorphic on U∖A. In the Baire step the set B of bad points satisfies B∩V ⊂ A, but A is **not** contained in V, and S is not known to be holomorphic at points of A outside V. So 12-R1 does not apply; for a smaller arc A' ⊂ A∩V it does not apply either, since A goes on inside V beyond the ends of A'.

**12-R1' (use this form).** *Let U be open, S: U → ℂ continuous and bounded, N ⊂ U relatively closed, S holomorphic and injective on U∖N. Let J₁, …, J_r be compact intervals, F conformal on the boxes J_ν×(0,3|J_ν|], continuous up to J_ν, with the boxes mapped into U∖N, and Σ_{I⊂J_ν, |I|=2^{−n}|J_ν|} a_I² ≤ C2^{−δn}. Let V' ⊂ U be open with N∩V' ⊂ ∪F(J_ν). Then S is holomorphic on V'.*
*Proof.* That of the text. The box sums use only the boxes, where S is injective. The line argument uses only segments in V', and there N is covered by the F(J_ν). □

**End of 12-R3.** Let b ∈ B∩V, B∩V ⊂ A = F(I₀), V bounded with S bounded on it (shrink V). Then S is holomorphic on V∖A, and injective there (open mapping, V∖c dense). Let x = F^{-1}(b), and let J be the one or two dyadic subintervals of I₀ of level n which contain x. For large n their boxes go into V∖A, by continuity of F at x. The compact set F(I₀∖int J) (interior relative to I₀) does not contain b, since F is injective on I₀. So a disk V' ⊂ V about b misses it, and A∩V' ⊂ F(J). Apply 12-R1' with U = V, N = A∩V: S is holomorphic near b, a contradiction. The case that b is an end of A needs nothing special. □

### Failure 2: 12-R4 "as 12-R3"
12-R2 gives each arc "a neighbourhood in which c coincides with A off the ends", and boxes off the whole trace. For whole-plane SLE_k(ρ) with −2 < ρ < k/2−2 this is **false**: the later trace returns to the arc. This is not a side case: the frontiers of Section 23 have ρ = 2−k, and 2−k < k/2−2 exactly when k > 8/3.

**Repair.** The property is not needed. In 12-R1' the boxes must avoid only N = A∩V, not the trace. So for 12-R4 ask only for a cover of c∖{0} by countably many compact arcs A = F(I₀) with F conformal above I₀, continuous and injective on I₀, boxes off A, and the sum condition.
*Construction.* Let p ∈ c∖{0} be first visited at time t. The force gap is positive at t, for otherwise the tip is at a point visited before. Choose rational s < t < t' with the gap ≥ 1/n on [s,t']. The point p is not on c(−∞,s], so it lies in the domain D_s left at time s, where the inverse chart f_s is conformal. In that chart the piece on [s,t'] is absolutely continuous with respect to an ordinary chord (bounded drift, small cap, radial to chordal), and p is an interior point of a slit side at time t'. Take F = f_s∘(slit map of that piece). Its boxes avoid A because they lie in the complement of the slit. The sums keep their bound because f_s is conformal near the arc. □
Later returns of the trace to A play no part. In the Baire step the bad set lies locally in *one* arc, and off it S is already holomorphic, also across the other strands.

### the reading of Section 23, G2 (finite unions of frontiers)
Correct. S on Ω, conformal off closed A₁ ∪ … ∪ A_n: apply the local statement of A₁ on the open patch Ω∖(A₂ ∪ … ∪ A_n), then of A₂ on Ω∖(A₃ ∪ … ∪ A_n), and so on. This is why "every open patch" is indispensable. Additions: (a) treat the two rays of one frontier as two sets, they may touch; (b) a closed part of a removable set is removable, so stopped pieces and pieces after a merger are covered; (c) first take out the finitely many launch points and tips, and restore them at the end (continuous, holomorphic off a point).

---

## 5. Numerical checks (a test file)
* `sectors.py`: about 60,000 random (k,a,b) in exact fractions, with the cases a = k/2, b = k/2, a+b = k/2, b even. All cuts of 13-U and 13-T are of an allowed form, legal, with Jordan unions and room in the grid. No failure. It tests the bookkeeping of weights, not the probability.
* `slit.py`: 11-J on straight slits (explicit maps), both banks and interior points, |z| ≤ 2: the error times u_t/(R(R+1)) stays between 0.07 and 0.38 for u_t from 18 to 70,000. The bound of 1.3 has the right order. Cases with u_t < 8 were left out, as outside the statement.
* `ranges.py`: insertions, Bessel dimensions, and "2−k < k/2−2 iff k > 8/3" on 100,000 samples.
* `removal.py`: kernel step on explicit sectors: the difference of the normalized maps is proportional to the gap of angle.
* `wedge.py`: 13-W, radial part only, 300 samples, drift 0.4 to 0.02: P(|x_d−x_0| > 0.1) falls from 0.82 to 0.32. Consistent with convergence but slow, as the bound J^{−1/2} suggests. This is no proof.

## 6. Changes to the node list of the reading of Sections 11 to 13
| Node | Change |
|---|---|
| 11-J | state the explicit bound; right side normalized at an arbitrary p > 0 |
| 11-C | details a and b of point 1 |
| 13-F | add clause (d); add `n4_5` to the inputs |
| 13-U | cite 13-F(d) for the independence |
| 13-K | laws from 13-T; library: `tendsto_deriv_of_antitone` |
| **13-W (new)** | continuity of the wedges at k/2 |
| 12-R1 | replace by 12-R1' |
| 12-R2 | for the arcs ask only for boxes off the arc; drop the neighbourhood property |
| 12-R3 | new last step, as above |
| 12-R4 | cover by arcs at first visits; no neighbourhood property |
