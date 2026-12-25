# Second reading of the shorter ways of 15.4 and 16.1

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

Referee's report. Everything was derived again from the text (Sections 2 to 13) and from the Lean statements, then compared with the reading of Sections 14 to 16.
Letters as in the text: γ² = k, ρ = w−2, β = w/γ, p = 2w/k, X = Y−U = g_t(x)−U_t, G = V−U.

## 0. Verdict

| Argument | Verdict |
|---|---|
| **2.1** (15.4 by the local time; nodes A1 to A6, B1) | **HOLDS**, for all 0 < k < 4 and 0 < w < k/2. Four places need a sentence more (1.6); no statement changes. |
| **2.4** (16.1 from two rays; nodes C1 to C3) | **HOLDS WITH REPAIR**, for all W > 0. One step does not follow as written: the length of the shore of A which faces *away* from the contact. The repair is short and makes the proof simpler (2.3). |
| What later sections take | Comes out in full strength, with three corrections to the reading of Sections 14 to 16: the group L nodes belong to **§§29, 30**, not 33, 34; L1 and L3 are stated too narrowly for their use there; 28.2 needs `n76_6` for K = 16/k, not C1 (Section 3). |

No circle: 2.1 uses 2.1, 3.x, 6.3, 8.2, 11.1, 13.1, 13.3 of the text; none of them uses §§14 to 16. 2.4 uses 9.1, 13.3, 2.1 and the IG library.

---

## 1. Argument 2.1

### 1.1 The force −4 (A2)

dU = γdB − (ρ/G)dt, dV = (2/G)dt, dY = (2/X)dt. So dX = (2/X + ρ/G)dt − γdB, d(Y−V) = −2(Y−V)/(XG) dt, d log g' = −2/X² dt.
For N = g'^q X^{ξ/k}(Y−V)^{ρξ/(2k)} the terms 1/(XG) cancel, and the rest vanishes iff **q = ξ(4−k+ξ)/(4k)**.
* q = 1 is (ξ+4)(ξ−k) = 0.
* At a contact (V = U) N = g' X^{(2+ρ)ξ/(2k)}. For ξ = −4 the power is −2w/k = −p. For ξ = k it is +w/2, which contradicts scaling. So ξ = −4.
* Weight at the old target: k−6−ρ+4 = k−w > 0. Seen from the new target the inert point has k−6−(ρ+k−w) = −4 again, as it must.
* At w = k/2 the text's ξ = k−8−2ρ equals −4.

*True martingale.* dN/N = (4γ/(kX))dB. Up to σ_n = n ∧ inf{X ≤ 1/n} the coefficient is at most 4γn/k, so N is a true martingale there, through all collisions V = U (the coefficient does not contain G; Y−V stays positive because ∫dt/G < ∞). Nothing is claimed beyond ζ = lim σ_n, and nothing is needed: A2(c) uses only {T_v < σ_n} ∩ A ∈ F_{T_v∧σ_n} and monotone limits.

*No loss of mass at ζ.* Q_x(T_v < ζ) = P(s > v | x_s = x) for all rational v. The array argument A2(d) then gives lim T_v = ζ < ∞, X → 0 and path → x under Q_x.
Under ds⊗P: x_s is not swallowed before T_s; Y increases and is bounded, U is continuous, so X has a limit at T_s; it is 0, else x_s would not be swallowed there. And T_{s−} = T_s for almost all s. Right.

*Library.* `n2_1` asks only `w.ordered`, not `legal`. It covers the word right [(0,ρ),(x,−4)], whose cumulative weight at x is w−6 < −2, up to its lifetime.

### 1.2 The clock (A1)

* *Existence, support:* 2.1 for the zero set of the Bessel process G/γ of dimension 1+p ∈ (1,2). ℓ is a function of the zero set ((gapclock)), and its support is the whole zero set.
* *Conformal covariance:* the clock is read from the driver, so the future after T_v has exactly the clock of the fresh copy. There is no factor |f'|^d at all. This is why §14 disappears.
* *Scaling:* index 1−(1+p)/2 = (1−p)/2 in time, so 1−p in space. x_s has the law of s^{1/(1−p)} x_1, and x_1 > 0.
* *Finiteness:* f_s(1) = ∫_{x_s}^1 g' ≤ 1 at a contact, so S = inf{s : x_s > 1} has an exponential tail and μ((0,1]) = E S < ∞.
* *Disintegration:* μ(dx) = C x^{−p}dx, and strong Markov at T_v gives A1's formula; its density at x is C·N_{T_v}(x). So P(A, v < s | x_s = x) = E[1_A 1{x_v<x} N_{T_v}]/N_0. This is A2(c).
* *Measurability:* s ↦ T_s is right continuous and η is continuous, so (s,ω) ↦ x_s and the stopped path are jointly Borel. Fix one null set of x for a countable determining class.

### 1.3 Reading 1

8.2 is about the forward block run to the inverse local time of a **deterministic** label u ("inverse T of a deterministic positive label", §7, case 2). A fixed s is exactly this case; the text's own 15.3 needs the harder random label.
* *Field:* the mean at a collision is ((2−r)/γ)log|z| = −β log|z| since r = w+2. So h itself, modulo constants.
* *Constant:* C_s = −((f_s^{−1})^*h, σ), the pin in the chart after mapping out η[0,T_s]. A function of h and η[0,T_s].
* *Labels:* the reverse exploration starts at x_s, so label 0 is at x_s and the chain runs to 0. It is the prefix of Π up to a finite D_s, and D_s > 0. The real bank is y = π, the left one. The chart 1−x/z also sends (0,x) to the left ray.
* *Conditioning on x_s < 1:* the law of Π given x_s < 1 has a density with respect to the law of Π. Its projections on the labels (0,δ) tend to 1 in L¹ (independent increments over dyadic label rings, reverse martingale).
* *Order of the limits:* first b_N − C_s → b_N at cost E[min(1,|C_s|/N) | x_s<1]; then, for fixed δ, N → ∞ (B_L is read on (0,δ), as this has positive left length); then δ → 0 (density → 1, P(D_s < δ) → 0). Under the unbiased law S_bΠ is Π up to labels, so the limit is B_L under W_w, exactly.
* *Integration in s:* bounded by P(x_s < 1), which is integrable by 1.2.

### 1.4 Reading 2

* *No insertion.* 𝒫' weights by ds, and ds is a function of η. h is independent of η. So under 𝒫' h is still independent of (η,s) and is G_1 plus a smooth function near x_s < 1. In the text the insertion 2c comes from m_h, which contains h. θ = 0 gives weight k+2.
* *The two arms.* The past is Q_x. The future is, in the chart f_s, a fresh SLE_k(0;ρ) independent of the past (strong Markov at T_s, s fixed; 1{x_s ∈ dx} depends on the past only). Only the past arm is used.
* *Change of target.* z/(x−z) gives the word left [(−1,k−w)], right [(0,ρ)]. Legal, one separate mark. `n6_5` gives `check` = left [(0,ρ)], right [(0,k−w),(1,−(k−w))]; I recomputed this from the definitions of `checkSide` and `IsTilt`. The composite chart is 1−x/z.
* *Near the launch.* The force at 1 is a bounded drift until its gap is 1/2 or time 1. So the arm is locally absolutely continuous to SLE_k(w−2;k−w), and w + (k+2−w) = k+2.
* *Germ.* Given x, field and arm are independent, so each λ_j ⊗ field is absolutely continuous to the product model near 0, whose joint germ is trivial (text §11).
* *Limit.* 13.3 with (a,b) = (w,k+2−w) gives P_w.

**The same limit on both sides:** both readings speak of the same random list B_L of (h+b_N; η,s) under the same finite measure 𝒫'. Its law, divided by μ((0,1)), has the two limits; so they are equal for every L. The lists B_1, B_2, … determine the chain. So P_w = W_w.

### 1.5 Critical and thick weights

Nothing remains to be done. For W ≥ k/2 the text *sets* P_W = W_W, and 13.1 with 11.6 (W > k/2) and **11.8 (W = k/2, zero drift, one bead)** proves that the cuts agree with it. 13.3 holds for all a,b > 0 in terms of P. With P_w = W_w for w < k/2 it is 15.4 for all W₁,W₂ > 0, also for W₁+W₂ < k/2 and for W_i = k/2.

### 1.6 Four sentences to be added

1. **A3, infinite lifetime.** "It goes to ∞" is not enough: a path can go to ∞ along the real line with bounded capacity. Add: the new word is legal, so its driver is defined and continuous for all time. If the image of the path had finite capacity time S, the hull at S would lie within the bound of 11.7 (driver range, height 2√S). But the image is unbounded.
2. **A1(a).** P(x_t ≤ 1) → 0 uses x_1 > 0 a.s. (0 is left at once by the clock: T_1 > 0, and contacts increase strictly.)
3. **A5, A6(d).** It is enough to have the limits tested on one fixed bounded Borel function of B_L (`Setwise` in the library). Then no measurability in s of the couplings of 8.2 is needed; the extension of 8.2 is made for each s separately, with b_N independent of it.
4. **B1(c) must say more** than nullity of contacts: *the outer bank lengths of the two chains are the ambient bank lengths, as measures on the ambient banks*. This is part of "matches" in §13, and 2.4 needs it.

### 1.7 Numerical test

A1 and A2 together predict: the law of ζ under Q_1 equals the law of T_1/x_1² under P weighted by x_1^{−(1−p)}. The two sides were computed in different ways (a test file).
* *Q side, exact:* X² + αG² + βXG with β = −2ρ/w, α = ρ/(2w) has constant drift, so **E ζ = w/(24−3k−10w+wk/2+w²)**. The denominator is positive for all w ≤ k/2, k < 4 (at w = k/2 it is (4−k)(12−k)/2). Higher moments: `moments.py`. A simulation of the diffusion agrees (`qside.js`).
* *P side:* Poisson excursions of the gap and the reverse flow of the contact; the force −4 is not used (`pside.js`).

| k, w | P side, mean | exact, force −4 | P side, 2nd moment | exact |
|---|---:|---:|---:|---:|
| 0.6, 0.2 | 0.00988 | 0.00985 | 2.03e-4 | 1.84e-4 |
| 0.6, 0.1 | 0.00463 | 0.00471 | 4.97e-5 | 5.86e-5 |
| 1, 0.3 | 0.01653 | 0.01645 | 6.39e-4 | 6.39e-4 |
| 1, 0.2 | 0.01064 | 0.01045 | 3.55e-4 | 3.11e-4 |

The means agree within 2%, about the spread between runs (three per line, 1 to 6%); the second moments are rougher. A first version was 5 to 15% too high. The cause was mine: excursions were cut at their first exit from a window, and with small drift they return. The closed form of the occupation shows the loss; a wide window removes it. For k ≥ 1.5 the tails are too heavy for a sharp test (moments of ζ exist only below order (1+4/k)/2), so large k rests on the proof and on the identities, which `exact.py` confirms in rational arithmetic at 2,000 random (k,w).

---

## 2. Argument 2.4

### 2.1 What the Lean statements say

`PairParameters` ⟨q,r,d⟩ with q = k, r = W·lam k, d = r/2: `good` for 0 < k < 4 and every W > 0; left = right = W/2−2; ρ = W−2; `swap` = itself.
* **`n74_0`** at β = 0: both marginals of M = `canonicalPair p 0` are `wpTrace k (W−2) 0`, and M is invariant under `swapReversed`. Range: every W > 0. Right.
* **`n77_1`**: `OrderedResampling p P` iff there is *exactly one* probability η with P = ∫ canonicalPair dη. For P = canonicalPair p 0 take η = δ₀. Uniqueness has to be proved: under `canonicalPair p β` the marginal has μ = −β/√k, so by `n76_7` its winding rate is −β. So η-almost every β is 0. Right as in the reading of Sections 14 to 16.
* `pairComponents` gives, given A: every component between the held lift a and a+1 is a `Lens`; the parts of b in the lenses are independent `chordal k (adjacent (W/2−2) (W/2−2))` from entry to exit, in the common order. `orderedLifts` gives a ≤ b ≤ a+1 (with closures) and no shared arc.
* **Status:** the statements are the same in both trees we use. In the older one 74.0, 77.1, 76.6, 76.7 are still `sorry`; in the last commit they have proofs. I read the source and did not run `#print axioms`.
* **Simplification:** for q < 4 `n74_0` alone gives the reversal: P = (snd M), and fst(M.map swapReversed) = P.map invertedReverse, so **P.map invertedReverse = P**. C1 does not need `n76_6`.

### 2.2 Direction of time

`wpTrace` runs from 0 to ∞. 9.1 cuts by the inward curve and orders from 0 to ∞; the inward curve read backwards is `invertedReverse` of an outward one, so it has the law P. Hence the cone cut by the outward A, ordered along A, is W_W. The opening of the first beads (of the one bead, if W ≥ k/2) is at 0, the end of finite length. Entry and exit of a lens are in the order of A, and B crosses from entry to exit. This is "from opening to closing" in 15.4. For the inward curve (P* in 16.1) read the same two measures on the reversed time line. All right.

### 2.3 The gap and the repair

**The step which does not follow.** the reading of Sections 14 to 16: "On the contacts with B both shore lengths of A vanish (cut at A)." Let a be a lift of A, b−1 ≤ a ≤ b the neighbours of B. In the slit of A the chord b touches the *upper* shore of a, and touches a+1 from below, that is, the *lower* shore of a+1. So nullity of contacts in the cut at A gives
 upper length {t : a(t) ∈ b} = 0 and lower length {t : a(t) ∈ b−1} = 0.
It says nothing on the **upper** length of {t : a(t) ∈ b−1}, nor on the lower length of {t : a(t) ∈ b}. These sets are not empty for W < k. "Off the contacts" the two charts agree, but these times are contacts. So equality on them, and nullity of repeated points on both shores, is not proved.

**Repair (full proof of 16.1).** Let h be the cone field, independent of (A,B). Let λ₊, λ₋ be the upper and lower shore measures of A on its time line: lengths in the surface S_A cut at A, and 0 at times not on an open shore. Let R₁ be the ordered chain of components between a and b, and R₂ that between b−1 and a (equivalently between b and a+1). Let m₁ and m₂ be the bank lengths of R₁ and R₂ along a, as measures on the time line of A, with 0 at pinches.

1. *Cut at A.* S_A has law W_W, and given (A,h) B is the independent chord of 15.4 with W₁ = W₂ = W/2 in each bead. The chains on its two sides are R₁ and R₂. By 15.4 the outer bank lengths of the two chains are the ambient ones, and contacts have ambient length 0. So **λ₊ = m₁ and λ₋ = m₂** on the *whole* time line.
2. *Cut at B.* By `swap` S_B has law W_W, and A is the independent chord. The two sides of a in the slit between b−1 and b are R₂ and R₁. Their *inner* banks agree by 15.4: **m₁ = m₂**.
3. So λ₊ = m₁ = m₂ = λ₋.
4. *Nullity.* m₁{a(t) ∈ b} = 0 and m₂{a(t) ∈ b−1} = 0, since such times are pinches of R₁, R₂. As m₁ = m₂, both sets are null for both measures.
5. *Repeated points.* Lifts are simple, so A(t) = A(t') with t ≠ t' means a(t) ∈ a+i with i ≠ 0. If i > 0, then a(t) is in the closure of the part below b and in the closure of the part above b (a+i lies above b), so a(t) ∈ b, because b is a proper simple line. If i < 0, then a(t) ∈ b−1. By 4 these times are null. This is (i).
6. *Clock.* Each λ is diffuse (3.1). A bounded part of the time line lies in finitely long prefixes (§4: for W < k/2 there are beads arbitrarily late), the prefix tends to 0 at the end 0, and the total is infinite. *Full support:* if a mapped an interval of times into a+1, then into b by 5, and a and b would share an arc, against `¬ sharedAny`. So every open interval contains an open piece of shore, which has positive length. Hence the cumulative length is a homeomorphism onto (0,∞). This is (ii).

R₁ is *one* chain, seen in both cuts, with the same charts and the same lengths. So the "local agreement near an occurrence" of 2.4 is not needed at all. The proof uses B1(c) in the form of 1.6, point 4, and works without change for W < k/2, W = k/2, k/2 < W < k (S_A is one bead, but R₁, R₂ are chains) and W ≥ k (no contacts).

**Pairs of clocks (last part of 16.1, node C4).** Right. The contact set of a and a+1 is closed and ordered in both parameters; its complementary intervals are the bead intervals, dense by 6. So every contact is an endpoint pair or a limit of such, in both clocks. The converse is closedness.

---

## 3. What later sections take

| Used in | Needs | Comes out? |
|---|---|---|
| 19.1 (25-halves:31, 38, 101) | 16.2; 15.4 with 2−k/2 twice | Yes. For k = 2 this is the critical weight, covered (1.5). Bank equality "in either order of the cuts" is 2.3, steps 1, 2 |
| 18.1 (24-ray:13, 553–620) | common length of outward rays with W = 4−k, repeats null, full support, finite prefixes; then other Gaussian laws | Yes. The text carries it over from an auxiliary cone by continuous factors, so the cone statement is enough. C3 should add: *(i) also holds for every field which is the cone field plus a function continuous off 0* (3.1) |
| 27, caption of DMS (41-unforest:208) | inverses of 15.4 and 16.2 | Yes: B1(d), C6 |
| 28.1 (42-general:149, 189) | 15.4, repeated cuts, inverse | Yes: B1, B4 |
| 28.2 (42-general:294, 318, 358) | 16.2, 15.4; projection of one slit; **and the reversal of whole-plane SLE_K(ρ), K = 16/k ∈ (4,8), ρ = 4W/k−2 ≥ K/2−4, drift 0** | Yes, but the last is **not** C1: it is `n76_6`, second range. the reading of Sections 14 to 16's table should say so |
| 29 (43-sweep:310) | proof of the Weyl rule for counts | L1, but restated (below) |
| 30 (44-clockmean:150) | the sum with speed γQ, noise γ, power q | L2 as stated: D = qγQ−kq²/2, tilted speed k/2 > 0, 0 < q < 1. Checked. It is used with random A; condition on it and take E A^q |
| 30.1 (44-clockmean:221) | Laplace tilt | L3, but restated (below) |
| 34 (48-bank:119) | extension of a component map when the seam is locally connected | Yes: the general clause of C5 |
| 33 | nothing directly | |

* the reading of Sections 14 to 16 calls group L "for §§33–34". The parts 43, 44 are **§§29 and 30**. (the reading of Sections 29 to 35 proposes a route which does not need §30 or 14.4 at all; if it is accepted, group L falls away.)
* **L1, repaired.** In §29 the objects are not intervals on the line which carries the measure: disks D_i in the half-plane are attached to capacity times t_i. *Statement:* let e : T → S be continuous from an interval to a metric space, t_i ∈ T, D_i ⊂ S, m_i > 0, such that for compact I ⊂ T and r > 0 only finitely many i with t_i ∈ I have sup_{z∈D_i} d(z,e(t_i)) > r. If ε^a Σ_{m_i>ε} δ_{t_i} → m vaguely with m diffuse, then for all continuous φ on S and all m'_i between e^{κ inf_{D_i} φ}m_i and e^{κ sup_{D_i} φ}m_i the limit exists and is e^{aκ φ∘e}m. *Proof:* partition I; on a small interval, off finitely many i, φ on D_i differs from φ(e(t)) by at most δ; compare with the counts at ε e^{±κδ}e^{−κφ}; refine. The case e = id gives the reading of Sections 14 to 16's L1.
* **L3, repaired.** Same reason: let m_G be a measure on T and e : T → closed half-plane continuous, with m_{G+Kψ} = e^{c(Kψ)∘e}m_G for all ψ at once and Λ = E m_G locally finite. Then E∫F(G,t)m_G(dt) = ∫E F(G+cK(·,e(t)),t)Λ(dt). The proof is the same.
* 15.4, 16.1, 16.2 themselves: law, matching, inverse, uniqueness of the conformal structure (B2, B3), field in H^{−1/8} (O1), closed incidences, shrinking beads, homeomorphic clock are all there. If one of the clauses "slit given just by its banks" (15.4) or "competing continuous curve" (16.2) is wanted in full, the text's proof has to be added; no later section cites them.

## 4. Changes to the nodes

| Node | Change |
|---|---|
| A1, A3, A5, A6(d) | the sentences of 1.6 |
| B1(c) | add: outer bank lengths of the chains = ambient bank lengths, as measures |
| C1 | use `n74_0` (two lines) instead of `n76_6` |
| C3 | proof 2.3; drop the local agreement; add the clause on continuous changes of the field |
| K2 of the reading of Sections 27 and 28 (28.2) | `n76_6` with K = 16/k |
| L1, L3 | restated with the map e; "§§29, 30" |

The sizes in the reading of Sections 14 to 16 stay; C3 becomes shorter. Files: a test file (`exact.py`, `moments.py`, `qside.js`, `pside.js`).
