# Sections 17 to 20

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

*Reader's report, written in pieces. All checks were made by hand (reading and re-deriving). No Lean run was made, nothing is proved in Lean here.*

## 0. Verdict

1. **True?** Yes. The seven statements 17.1, 18.1, 18.2, 19.1, 19.2, 19.3, 20.1 and the running text are true as written for all γ in (0,2),
   with the critical values k = γ² = 2 and k = 8/3 included. (k = γ², K = 16/k.)
2. **Errors:** none found. **Gaps that I cannot repair:** none.
3. **Gaps with repair:** six, list in 1.1. The largest one, G1: the proof of 17.1 uses an *interior* cone zoom which is only sketched.
4. **17.1 has a shorter, exact proof** without any limit (2.1): root the field at an area point, integrate over the additive constant; the
   identity is exact, and the cone law is invariant because the root process is stationary under right translation of the affine group.
5. **The proof of 18.2 (337 lines) can be left out.** Its content is in the library: `n27_5`, and `n28_2` for k > 8/3, plus lattice arithmetic.
6. **18.1:** the contacts are first Lebesgue null in the side chart (`n36_1`, `n4_3`), then quantum null by independence. No bump argument.
7. **20.1** needs no abstract real tree; the containment of the joining arc has a purely topological proof (2.6).
8. **Hardest places for Lean:** N19.4 (arms of an increment read from one block alone) and N18.3 (contacts null in side charts).
   The Lean statements of the draft of the space-filling curve for 17.1, 18.1, 19.1–19.3, 20.1 were compared with the text: they agree (3.0); one statement should be added.
9. **Outside these sections the nodes need:** 3.1, 4.1, 15.4, 16.1, 16.2. The new proofs 2.1 (17.1), 2.3 and 2.6 are mine and have had no second reader.
10. **Size:** 27 nodes, my estimate about 15,000 lines (between 12,000 and 18,000); two more nodes are optional (1,200 lines).

---

## 1. Check of every line

### 1.1 Gaps, with repair

| No. | Place | What is missing | Repair |
|---|---|---|---|
| G1 | 23-clock, proof of 17.1, lines 180–202 | "Interior version of Lemma 11.1": convergence in total variation of the zoom at an area-typical interior point, and triviality of the germ at the point, jointly with the independent H. It is described, never stated or proved | State it as a lemma with proof as in 11.1, or better: replace it by the exact identity of 2.1 |
| G2 | 24-ray, proof of 18.1 | "length null at a time t sampled by area": Fubini in H alone is not enough, since sampling by μ_h changes the law of h | One-point insertion formula: under μ_h(dz)P(dh) the field is h + γK(·,z), absolutely continuous away from z (as measure on every compact set which avoids z); then exhaust. For statements which involve only H and not lengths, plain Fubini is enough, as h and H are independent |
| G3 | 24-ray, 18.1/18.2 | a statement for the contacts of a countable family of rays is transferred to all pairs of rational *times*; the order of quantifiers (first the field, then the times) is not said | times are fixed first; a countable family of prescribed times is countable; statement "for a.e. sample, for all pairs in the family". For times selected later (landing times) see 2.6, node N20.2 |
| G4 | 25-halves, 19.2 | the proof is made for the whole half; 41-unforest §27.6 uses it for one bead alone ("each bead alone gives the increments between a.e. pair of its times") | state the bead form as the statement, the half form as a corollary (node N19.6) |
| G5 | 26-tree, 20.1 | containment of the joining arc in η([s,t]) is derived with the length measure; 32-packing §23.1 uses it for the curve alone | topological proof, 2.6 (S6) |
| G6 | 26-tree, 20.1 | "the rays at all times" after the proof for typical times: closure of the relation and the finite tree property are given in one sentence | node N20.5/N20.6 with proof |

### 1.2 Section 17 (23-clock): line by line

- **Constants.** P = 2πχ = (4−k)λ and 2λ−πχ = kλ/2: right. Outward future: left bank L, right bank R; outward past: left bank R, right bank L.
  Adding P/2 to H exchanges the colours and reverses the order of the curve; the reflection z ↦ −z̄ with the field negated exchanges the colours and keeps
  the order. Both checked with the library (`n48_1`, `Lib.N48_1Fin…turn_ae`).
- **Cone.** Weight w₀ = 4−k, drift d = w₀/(2γ) = Q−γ: right. The log singularity is γ, so the origin is area-typical. This is what makes 17.1 possible.
- **(gammaambient), lines on Γ_t.** P_s ∆ P_t ⊂ η([s,t]) gives: off η([s,t]) the sets Γ_s and Γ_t agree. Right. Both traces are removable; their union
  is removable (remove one after the other: the second is removable for maps which are conformal off itself). Right, given 12.1.
  The reading of Section 23 says that 12.1 for these frontiers is not in the libraries. **With 2.1 nothing in Sections 17 to 20 needs removability**; 23.3 does.
- **Multiple points.** Every point visited twice at times u<v lies in Γ_q for every rational q in (u,v). Right. So the set is contained in a countable union of
  marked frontiers, each of area zero for μ_h (closed, independent of h, Lebesgue null). Right.
- **Quantum clock.** μ_h has no atoms, is positive on open sets, finite on compact sets; the contour is proper, every η([s,t]) with s<t contains a ball. So
  t ↦ signed area is an increasing homeomorphism onto its image; the image is ℝ as both halves have infinite area (scaling e^{γb}, zero-one law or law
  of μ_h(P_0) invariant under multiplication by e^{γb}). Right.
- **17.1.** Right, with G1. The equality of the two limit fields is tested at both punctures: the uniform cutoff estimate is needed at 0 and at the new
  root, otherwise a point mass or derivative of it could remain. The text does it at both.
- **Not needed for the 19 items:** lines 76–95 (range of the projection in DMS), 37–42 (remark on K ≥ 8), the comparison with the order convention of DMS.
  The convention there is the opposite one; the text turns to it by H + πχ. Right.

### 1.3 Section 18 (24-ray)

- **18.1.** Right. For k ≤ 2 rays of opposite colours from different points do not meet (P/2 ≥ kλ/2 there; at k = 2 equality, and the window of
  contact is open, so excluded). Rays of one colour merge at the first contact for all k ≤ 8/3 (P ≥ kλ/2, equality at 8/3, excluded in the same way).
  For k > 8/3 a non-merging contact of one colour exists, and the text treats it.
- **Bump argument (lines 637–701).** Right, but can be left out (2.3).
- **18.2.** Right. The window (−πχ, 2λ−πχ) for the signed difference Δ, crossing for Δ<0, merging for Δ=0, bouncing for Δ>0; possible
  differences lie in P·ℤ (one colour) or P/2 + P·ℤ (two colours). Neither meets (−P/2, 0). So no crossing. Right.
- **"Measures tested against the other passage".** Right: first fix one passage with its chart, then the measure is independent of the closed test set.
  The order of conditioning matters and is given in the right order.
- **All visits.** For k > 8/3 a ray may come back to a contact point. The statement counts visits, not points. The library does this too (`n28_2`).

### 1.4 Section 19 (25-halves)

- **Weights.** L₀ is SLE_k(2−k); cut along it the cone of weight 4−k is a wedge of weight 4−k. Given L₀, R₀ is SLE_k(−k/2; −k/2), and
  4−k = (2−k/2) + (2−k/2). The wedge 4−k is thin iff 4−k < k/2, that is k > 8/3. The halves (weight 2−k/2) are thin iff k > 2, at k = 2 thick
  (critical). Right.
- **Filling.** +λ' on the negative, −λ' on the positive axis: agrees with `plainHeights` in `n34_3`, `n34_4`. In each block an independent chordal space-filling SLE_K. Right.
  For K > 8 the past *in its forward direction* is SLE_K(K/2−4; K/2−4), only the outward version is the plain one (`n36_2`, `wideBlocks`): the
  remark is right and must not be lost in the Lean statement.
- **Winding example** (thin half, beads and plane topology): right. It only justifies the formulation; not needed later.
- **19.2.** Right. The attaching corners have probability zero for a fixed pair of times. See G4.
- **19.3.** Right. Independence by cutting at the end of the first interval. Fatou gives an integrable increment; the expansion
  gives EV = 0, hence b = 0 and EV² = 2a. Not degenerate: a bump in the annulus moves one length alone (point with 1/4 < |η(t)| < 1/2).

### 1.5 Section 20 (26-tree)

- **20.1.** Right, with G5, G6. The possible point mass A of the length at the merger time satisfies A_v(h+f) = e^{γ f(z_v)/2} A_v(h). With cutoffs f_n of
  energy O(1/n), equal to one at the point, the laws of h+f_n and h converge to each other in total variation. So A and e^{γ/2}A have the same law, A = 0. Right.
- Z^i has infimum −∞ on both sides, so the tree has no missing root. Right (16.2: infinite length of the walls).

### 1.6 Degenerate cases which I tested

k = 2 (critical halves, first contact excluded), k = 8/3 (4−k = k/2, critical future walls), K = 8 (k = 2), k → 0 and k → 4 (all constants stay finite and
nonzero inside the open interval; nothing uniform is claimed), s = t, s or t = 0, points at time zero, coinciding marks (probability zero).

`paper/whole-check.md` was read only after this. Its entries for these sections agree with the above; no contradiction.

---

## 2. The shortest valid way

### 2.1 (S1) Exact proof of 17.1

Let G be the whole-plane field with mean zero on the unit circle, covariance K(x,z) = −log|x−z| + log⁺|x| + log⁺|z|. Let m be the law of
h = G − γlog⁺|·| + c where c has the measure e^{−γc}dc (σ-finite). The insertion formula gives
  μ_h(dz) m(dh) = ∫dz ∫dc law(G − γlog|·−z| + c).
Check of the weights: normalizing μ_h at z gives |z|₊^{γ²}, the drift −γlog⁺|·| at z gives |z|₊^{−γ²}; the product is 1. The factor e^{γc} cancels
e^{−γc}. The remaining constant γlog⁺|z| is absorbed by the shift of c. As G mod constants is translation invariant, the right side is
  Λ := ∫dz ∫dc law(τ_z(G − γlog|·| + c)).
In the cylinder around z (x = log of the distance) the radial part is B_x + dx + c, d = Q−γ, with c from Lebesgue measure. This measure is
invariant under shifts of x. Let S be the first zero, coming from x = −∞. With M_x = sup over y ≤ x of (B_y + dy) we have S ∈ (a,b] iff −c ∈ (M_a, M_b],
so S has the intensity E(M_b − M_a) = d(b−a). Seen from S the field is `coneField γ (4-k)` in its first-hit chart: after S by the strong Markov
property, before S by Lemma 4.1 (reversal). So
  Λ ⊗ law(H) = d · (dz ds) ⊗ P_cone(dX), in the frame (z,s): translation by z, dilation by e^s.
Now move the root along the curve by quantum time u. This keeps μ_h(dz), as μ_h is the image of dt; so it keeps Λ ⊗ law(H). In the frame it is
(z,s,X) ↦ ((z,s)·g(X), Θ_u X) with g(X) in the affine group, and dz ds is a right Haar measure there. So for a test function φ on the group with
∫φ = 1 the integral over the group splits off and P_cone(Θ_u X ∈ A) = P_cone(X ∈ A). This is 17.1, **jointly for field and curve, for all k in (0,4)**.
It replaces the interior zoom, the germ statement and the weak limit. It needs neither the recovery of the field nor the ergodic theorem.

### 2.2 (S2) Which times are needed

a.e. time (Fubini) → every fixed time by scaling (adding b multiplies time by e^{γb}; the law of cone and curve is unchanged) → every fixed pair (s,t) by 17.1.
As dense marks take 0 and independent times with a positive density. All statements of 18–20 are for pairs or finite families, and are then
true for a countable dense family simultaneously. So the insertion of many Gaussian marks is not needed.

### 2.3 (S3, S4) 18.1

(S3) At time 0 the two walls have by 16.1/16.2 one common length from both sides, without atoms, positive on every arc, finite on finite pieces,
infinite in total. By 17.1 the same at every fixed time, also jointly for countably many times.
(S4) Contacts. Use in `n36_1` the test T w = {(trace, field) : Lebesgue measure of (trace ∩ ℝ) is zero}; it is typical by `n4_3` and Fubini.
So each fresh contact has a neighbourhood in a side chart of the tested ray in which the contact set is Lebesgue null. Returning contacts: helpers of
`n28_2`. Lindelöf gives a countable cover; the change from the local chart to the slit chart is analytic up to the line by reflection, so the whole contact set is
Lebesgue null in the slit chart. It is a function of H. Given H, the boundary length in the slit chart has a mean which is absolutely continuous to Lebesgue measure. So
its length is zero. Points of L_t ∩ R_t: the zero set between the beads, also Lebesgue null, or directly 16.2.
**General rules for measures on contacts are needed only for the Minkowski content (23.5, 23.6).** They can wait to the end.

### 2.4 18.2 from the library

k ≤ 8/3: rays are simple, every visit is fresh, `n27_5` is the whole statement. k > 8/3: `n28_2` gives helper rays for every visit, `n27_5` for the helpers,
`localRule_tr` (`Lib/N28_2FinRuleB.lean`) transfers. Then the lattice arithmetic of 1.3.

### 2.5 (S5) Section 19

- Equal variances: `turn_ae` (H + πχ) gives that (L,R)(t) and (R,L)(−t) have one law; with 17.1 the variances are equal. No reflection is needed.
- The weaker statement of 19.1 which is used later: laws of the two halves *as ordered chains of beads with walls, curve and clock*, and their independence;
  plus the landing map as a function of the pair. The remark on winding and the plane topology of thin halves can be left out.

### 2.6 (S6, S7) Section 20

(S6) *Containment, topological.* Let s<t, m the first permanent merger of the colour-i rays from s and t. Take p on the i-ray of s before m,
not on L_t ∪ R_t. Then p ∈ Γ_s ⊂ P_s ⊂ P_t and p ∉ Γ_t, so p ∉ F_t; and p ∈ F_s. So p is visited at a time in [s,t]. Such p are dense in the arc, since the contacts
contain no interval (`n31_5`, `n28_4`). η([s,t]) is closed. The other ray in the same way with the past.
(S7) *20.1.* (1) For fixed s<t: min_{[s,t]} Z^i = Z^i_s − ν^i_s[s,m]. By 17.1 it is enough to take s = 0 or t = 0. The landing time τ at m is chosen by H alone; the
difference A ≥ 0 is the limit of lengths of shrinking arcs; A = 0 by the shift argument of 1.5. (2) The pieces of length < δ at the start of all typical rays
have diameter → 0 (finite partition by time, uniform continuity on a finite tree). (3) Hence s ∼_i t implies η(s) = η(t). (4) For every t let
ρ^i_t(ℓ) = η(inf{u ≥ t : Z^i_u = Z^i_t − ℓ}); it is continuous, equals the ray in length parametrization for typical t, and Γ_t is the union of the two
traces for every t. (5) For every t and ℓ > 0 some typical time has the same ray beyond ℓ. The words `treeRel`, `treeDist`, `lengthWalk` of
`MoT/SfcTree.lean` are enough; no quotient space.

### 2.7 Left out for the 19 items

Comments on DMS (23-clock 76–95, 37–42), the winding example of Section 19, the 337-line proof of 18.2, the bump argument in 18.1, the general measure rules at contacts (only for
23.5 and 23.6), the completed real tree of Section 20.

---

## 3. Nodes

### 3.0 The target statements in Lean (`lean/MoT`, written by the draft of the space-filling curve)

I compared them with the text, by reading only.

| Text | Lean | Result |
|---|---|---|
| (17.2) | `Sfc.quantum_clock` | agrees |
| 17.1 | `Sfc.thm17_1` | agrees; it is a statement on surfaces, so the first-hit chart of `coneField` does no harm |
| 18.1 | `Sfc.lemma18_1`, `GoodWalks` | agrees. `lowMerge` is asked for k ≤ 2; it is true for k ≤ 8/3 |
| 18.2 | no statement | not needed as a statement: node N18.1 below is a corollary of library theorems |
| 19.1 | `Sfc.prop19_1`, `IsHalf`, `halfLaw` | agrees, also for K > 8, as `outward` reverses the past |
| 19.2 | `Sfc.lemma19_2` | agrees. **To add:** the form for one bead (N19.5 below; GapB of the reading of Sections 27 and 28). §27.6 cannot be proved from `lemma19_2` as a black box |
| 19.3 | `Sfc.thm19_3` | agrees |
| 20.1 | `Sfc.thm20_1`, `TreeOf` | agrees; the completed tree is replaced by `treeRel`, `treeDist`, `lengthWalk`. All clauses are true and are what 21 and 23 use |

Notation in the nodes: k = γ², `Coupled γ P h ξ`, η = `quantumCurve γ h ξ`, A^i_t = `walk k η t i`, ν^i_t = `wallLen γ h A^i_t`, m = `Curve.merger`,
H = the plane field modulo P = 2πχ with ξ = `planeContour k H`. By `n32_3` curve and H determine each other, so a coupling with H exists for every `Coupled`.
"Mark" = prescribed point z_n or independent sampled point. "Typical time" = 0, a prescribed quantum time, or almost every time.
Libraries: IG = `IGBlueprint`, QZ = `QuantumZipper`, LM = `LQGMetric`. Difficulty 1 to 5.

### A. Section 17

**N17.1 Facts on the contour.** *Statement.* For ξ of law `curveLaw γ`, almost surely: (a) each `ξ.interval s t`, s<t, is the closure of its interior; (b) for
all t: P_t ∪ F_t = ℂ, P_t and F_t are closures of their disjoint interiors, Γ_t = P_t ∩ F_t = ∂P_t = ∂F_t; (c) P_t \ P_s ⊂ ξ([s,t]) and Γ_s, Γ_t agree
off ξ([s,t]); (d) if ξ(u) = ξ(v), u<v, then ξ(u) ∈ Γ_q for every q in (u,v); (e) Γ_q has Lebesgue measure 0 for a.e. q, and for the visits of prescribed points;
so the multiple points are a Lebesgue null set, and for a prescribed z the visit is unique and ξ(t) ≠ z for t ≠ `through z`; (f) Γ of a visit of a mark = union of the two walks.
*Proof.* (a) `n32_2` `realizes` for a dense list gives it for intervals between marks; general intervals are closures of increasing unions, by continuity. (b), (c) from (a)
and onto. (d) by definition. (e), (f) `n32_3` (`commonBoundary`); the walks have area 0 since each point is avoided almost surely, then Fubini. *Uses*
`n32_1`, `n32_2`, `n32_3`. *Difficulty 2, 500 lines.*

**N17.2 Symmetries.** *Statement.* (a) For a in ℂ∖0 and b: the law of ξ is invariant under z ↦ az + b with change of area clock and re-rooting at the visit
of the new origin; walks go to walks. (b) The law of ξ under time reversal t ↦ −t is the same, with the colours of the walks exchanged: jointly
(ξ(−·), A^L, A^R) ~ (ξ, A^R, A^L). *Proof.* (a) law of the whole-plane field modulo P under similarities, uniqueness clause of `n32_2`. The constant χ arg a is
absorbed as the law modulo P is invariant under constants. (b) `IGBlueprint.Lib.N48_1Fin…turn_ae` with `ctr_two`: field H + πχ. *Difficulty 3, 400 lines.*

**N17.3 Quantum clock** = `quantum_clock`. *Statement.* As there, and in addition: μ_h is the image of Lebesgue measure under η, and all of N17.1 holds with μ_h-null
in place of Lebesgue null. *Proof.* μ_h (the reading of Sections 3 to 6, 3.1): no atoms, positive on open sets, finite on compact sets, and for fixed Lebesgue null N μ_h(N) = 0 (N depends on H only).
Each interval contains a ball and the multiple points are null, so `clock` is strictly increasing, continuous, additive. Both halves have infinite mass: μ_h(P_0) = m has the same
law as e^{γb}m (cone up to scale, N17.2 a), so m ∈ {0,∞}, and m>0. `clocked_unique` is proved in `SfcCurve`. *Uses* N17.1, N17.2, 3.1. *Difficulty 2, 500 lines.*

**N17.4 Rooting identity.** *Statement.* Let G be the whole-plane field with mean zero on the unit circle, m the law of G − γlog⁺|·| + c under P_G ⊗ e^{−γc}dc. For all
measurable F ≥ 0: ∫∫F(h,z) μ_h(dz) m(dh) = ∫dz∫dc E F(τ_z(G − γlog|·| + c), z), τ_z g = g(·−z). *Proof.* One-point insertion for G on a ball where the
chaos is defined: E∫F(G,z)μ_G(dz) = ∫E F(G+γK(·,z), z) e^{γ²log⁺|z|}dz; the density from E e^{γG_ε(z)}ε^{γ²/2}. Then the calculation of 2.1. Translation
invariance modulo constants: LM `IsWholePlaneGFF.affineComp`. Exhaust ℂ by balls. *Uses* 3.1 in the plane, Cameron–Martin (LM, QZ `PalmFormula`, `PalmFree` as
model). *Difficulty 4, 600 lines.* (the reading of Sections 3 to 6 has Palm formulas among its nodes: only the plane version is needed here.)

**N17.5 Lebesgue start.** *Statement.* Let W_x = B_x + dx + c, B two-sided standard with B_0 = 0, c Lebesgue, d>0, S the first zero of W (from −∞). Then the image of the measure under
(S, W_{S+·}) is d·ds ⊗ law of `firstHit 1 d`. With an independent lateral part, stationary in x, the same for the field: the image of ∫dc law(G − γlog|·| + c) under
(S, field in the frame e^S) is d·ds ⊗ `coneField γ (4-k)`. *Proof.* 2.1: S and the shift invariance give the intensity and a product form. The shape: after S strong
Markov; before S Lemma 4.1. *Uses* 4.1 (the reading of Sections 3 to 6), radial and lateral decomposition of the plane field (`latC`). *Difficulty 3, 500 lines.*

**N17.6 Stationarity** = `thm17_1`. *Proof.* 2.1. In frames the root change is (z,s,X) ↦ ((z,s)·g(X), Θ_uX), where (z,s)(z',s') = (z+e^s z', s+s'). For each X, right
translation preserves dz ds (Jacobian 1). Take F(z,s,X) = φ(z,s)1_A(X), ∫φ = 1, sum over a partition if the measure is only σ-finite. μ_h(dz) = image of dt (N17.3) gives the
invariance under t ↦ t+u. H enters through its similarity invariance only. *Uses* N17.2 to N17.5. *Difficulty 3, 500 lines.*

**N17.7 Typical times.** *Statement.* Let E be a measurable property of (surface, curve, t) which is invariant under similarity and under adding constants to h (with the clock
changed). If E holds almost surely for a.e. t, then for every fixed t ≠ 0. If a property of (s,t) holds for (0,u) for every fixed u, it holds for every fixed pair and for all pairs of a
countable set, and for a.e. finite tuple. *Proof.* t ↦ e^{γb}t; the law of the surface is kept by h ↦ h+b. Then N17.6, Fubini. *Difficulty 2, 250 lines.*

### B. Section 18

**N18.1 Rule at all visits** (= 18.2). *Statement.* For marks z,w (equal or not) and colours i,j, almost surely at every pair of visits (a,b), 0<a,b<1, of A^i_z and A^j_w at one
point, except the matched pairs on a common tail (for z=w, i=j: a ≠ b): there is a local chart in which one walk stays on one side of the other, two-sided in time, meeting
it with the signed difference Δ>0 of the rule `LocalRule`; no common piece, no crossing. Two walks of one colour have a first permanent merger, and if k ≤ 8/3 this is the
first contact. If k ≤ 2 walks of different colours from different marks do not meet, and those from one mark meet only at the ends. *Proof.* k ≤ 8/3: rays are simple, so every visit is fresh: `n27_5`. k > 8/3: helpers from `n28_2`, `n27_5` for
them, transfer `localRule_tr`, `local_pair`, `ae_localRule_of_return_node`. Merger: `n28_4`. Then N18.2. *Difficulty 3, 500 lines.*

**N18.2 Arithmetic.** *Statement.* 0<k<4, λ>0, P=(4−k)λ. No element of Pℤ ∪ (P/2+Pℤ) lies in (−P/2, 0). If k ≤ 2 no element of P/2+Pℤ lies in (−P/2, kλ/2). If k ≤ 8/3 no nonzero
element of Pℤ lies there. *Proof.* P/2 ≥ kλ/2 iff k ≤ 2; P ≥ kλ/2 iff k ≤ 8/3. *Difficulty 1, 150 lines.*

*Correction, 24 December.* The proof of N18.5 below does not work: with the walk fixed and only h averaged, the mean of the length on a walk is singular to Lebesgue measure in a side chart. So N18.3 does not give N18.5 and is
not needed. N18.5 is proved as in the text ("Measures tested against the other passage"): given the tested line its length is a known measure, every fixed point is missed by the other line, and the integral has mean zero; the test of
`n27_5` on gate pairs sees both lines.

**N18.3 Contacts are Lebesgue null in side charts.** *Statement.* A, B two walks as in N18.1, or A = B. For a visit a of A, a contact on side e is a pair of visits as in N18.1 with B locally on side e. Almost surely for every
`ShoreChart A e F J u`: {x ∈ J : A has at u(x) a contact with B on side e} has Lebesgue measure zero. *Proof.* `n36_1` with the test T of 2.3 (S4): a chart ψ of an incident half-disk on side e, flat on A, in which the
trace of B on the line is null. T is typical: a prescribed real point is missed by the reference ray (`n4_3`: landing would need a force point weight ≤ −2, here it is Δ/λ − 2 > −2), then Fubini. For non-fresh visits replace A, B by the helpers.
F^{-1}∘ψ is analytic across the line by reflection and injective, so locally bi-Lipschitz: null sets go to null sets. Lindelöf: countably many caps are enough. *Uses* N18.1.
*Difficulty 5, 800 lines.*

**N18.4 Lengths of the walks.** *Statement.* For every typical t, and every mark, both i: `GoodWalks.common`, `ends`, `simple`. *Proof.* t=0: A^i_0 is a whole-plane SLE_k(2−k) from 0, and the cone cut along it is the wedge of
weight 4−k with equal lengths on both banks: 16.1, 16.2; finite prefixes, no atoms, full support, infinite total from the wedge. The colours by N17.2(b). Fixed t: N17.6. a.e. t: Fubini. Marks: a sampled point of density
relative to μ_h is a typical time; for a prescribed z use N17.4: h near z has the same null sets as a sampled one, away from z the field is absolutely continuous. Visits seen
from one side only are repeated or on the wall of a pinch, null by 16.2. *Uses* 16.1, 16.2, N17.4, N17.6. *Difficulty 4, 700 lines.*

**N18.5 Contacts have no length.** *Statement.* `GoodWalks.other`, `same`, `simple` for all pairs of typical times or marks. *Proof.* Fix the pair. The mean of the boundary length of the slit field is singular to Lebesgue measure in the side chart, so a Lebesgue null contact set does not settle
it. Instead, Fubini against the mean length itself: given the field on the slit side and the tested line, the second line misses each fixed point of the chart almost surely, so the expected length of its contacts is 0 (`LineLengthNull` in `S18_N5R.lean`; from there
to pairs of walks by the rule of the length on the edges, 18.N18.4). As ν is common to both banks, contacts on side e are tested from side e. Root at the starting point of the slit: covered by exhausting J away from it. Pairs of times: s=0 and t=T(z) for sampled z is a statement for H and marks; then N17.7. *Uses* N18.4,
expected length (the reading of Sections 3 to 6, 3.1). *Difficulty 4, 600 lines.*

**N18.6 Mergers and order.** *Statement.* For typical s<t: `GoodWalks.single`, `frontier`, `merge`, `between`, `low`, `lowMerge`, `tails`. If s<u<t are typical, A^i_u passes through m_i(s,t). *Proof.* Marks: `n28_4`, `n32_1`, `n32_2`; the leaves below a
merger are consecutive in the order. Typical times are visits of sampled marks; fixed times by N17.7. `tails`: one directed tail, one open slit side off the
null set of N18.5, and uniqueness `isShoreLength_unique`. *Difficulty 3, 400 lines.*

**N18.7 Lemma 18.1** = `lemma18_1`. *Statement.* As there. *Proof.* Collect N18.4 to N18.6; countable intersection, Fubini for the tuple. `weyl`: the length rule for h+f in all charts at once (the reading of Sections 3 to 6, node A2/A4), so f may be arbitrary.
Measurability: ν is the limit of approximations in Riemann charts which are measurable in the walk; uniqueness `wallLen_eq`. *Uses* also 3.1. *Difficulty 3, 500 lines.*

**N18.X (optional, only for 23.5, 23.6).** Closed test sets at contacts with chart-free nullity (for the Minkowski content): `n27_4` gates with a typical family. *900 lines.* the reading of Section 23 advises to leave 23.5 and 23.6 out.

### C. Section 19

w = 2 − k/2.

**N19.1 Two walls, two wedges.** *Statement.* At time 0, cut the cone along A^L_0 and A^R_0. The components of int F_0 and those of int P_0, each family with its fields in charts and its order from 0 to ∞,
are two independent chains of beads, each of law `wedge γ (2-k/2)`; the wall lengths ν^i_0 are the bank lengths on both sides. *Proof.* 16.2 with weight 4−k for A^L_0. Given A^L_0, the
conditional law of A^R_0 in the slit chart is SLE_k(−k/2; −k/2) (`n29_8`), in each bead independently if k > 8/3. Then 15.4 with 2−k/2 + 2−k/2. Which side is
the future: `n32_3`. *Uses* 15.4, 16.2, N17.2. *Difficulty 4, 900 lines.* For k = 2 the halves are critical, thick, first-hit form: 15.4 must include the weight k/2.

**N19.2 Fillings.** *Statement.* Given both walls, the contour in the components of int F_0 and int P_0, outward and in charts of the components, are independent, each of law `chordFill γ`, and independent of h.
*Proof.* `n32_3` (`wallSplit`): given the walls, independent zero-boundary fields with prescribed heights; +λ' on the negative, −λ' on the positive axis. k ≤ 2: one block on each side, `n34_3`, `n36_2` (`wideBlocks`); the past there has the word `.adjacent d d` in
the forward direction, its reversal is the plain chord. 2 < k < 4: `n34_4` (`cellLaw`), past by `Contour.outward`; `n36_2`: `plainFill` depends on the field in the chart only. *Difficulty 4, 900 lines.*

**N19.3 Prop. 19.1** = `prop19_1`. *Statement.* As there. In addition: t ↦ η(t) on [0,∞) is read from the chain by a landing map: the outward curve visits the blocks in order of their labels, stays in the closed block during its
time interval, and the times outside all open block intervals are null. *Proof.* `IsHalf` from N19.1 and N19.2; h and the fillings are independent given the walls, so the chain has the law `rawDecorated`. The clock is the area in the block, summed. General t: N17.6 (a half goes to a half).
The conformal charts are chosen measurably (the reading of Sections 3 to 6, normalized Riemann maps). *Uses* N19.1, N19.2, N17.3. *Difficulty 3, 800 lines.*

**N19.4 Arms read from the block.** *Setting.* A half, future side at time 0 (past: reversed). E a block, F its chart (ℍ;0,∞), b its filling as curve in the closed half-plane, u a time in which b is in E, t the global time. Let K_u = b(up to u),
x_i(u) the end point of the filled initial segment of the axis of colour i (left: negative axis; the largest r such that all points of the axis up to distance r lie in K_u; for 2 < k < 4 this is not `sSup` of |x| over K_u ∩ axis, since the curve can fill a boundary point before the bubble below it), and α_i(u) the boundary arc of K_u from b(u) to x_i(u). *Statement.* Almost surely for a.e. t in each block: the walk A^i_t, from
its start up to m_i(0,t), is F∘α_i(u); the merger is the visit of A^i_0 given by the prime end x_i(u); and x_i(u) is neither 0 nor ∞. *Proof.* t is a sampled mark, z = η(t). By N17.1 the boundary of the future of t in E is F of the two
boundary arcs. The walk of colour i from z stays in F_0 (it does not cross the wall, N18.1) and in the closed block (the block is left only through its closing point, which is not reached before the merger).
`n36_2` (`intrinsicPlain`, `continuedOrder`) identifies in the chart the ray of the plain field with label i from F^{-1}(z), continued by reflection at the axis of colour i, with α_i(u) followed by the axis; its last arrival at the axis is x_i(u); by
`n28_4` the images are permanently merged from there and not before. The set of t for which z lies on the corner's boundary arcs is null, since a prescribed corner is not hit (`n4_3`). *Uses* N18.1, N19.2, N19.3, `n34_4`, `n36_2`, `n28_4`. *Difficulty 5, 1200 lines.*

**N19.5 Increment from one block; Lemma 19.2.** *Statement.* (a) (**GapB of the reading of Sections 27 and 28**) There is a Borel g : `DBead γ 1` × ℝ × ℝ → ℝ×ℝ such that a.s. for every block E of the half and a.e. pair t,t' of times in E, with local times u,u': D_i(t,t') = g_i(E,u') − g_i(E,u).
Here g_i(E,u) = length(α_i(u)) − bank length of [0,x_i(u)]. (b) D_i(0,t) = g_i(E,u) − (sum of the bank lengths i of the blocks before E). (c) `lemma19_2`. (d) The same for the halves at every rational time q, all at once.
*Proof.* (b) is N19.4 with the definition of `increment`, and the null sets of N18.5. (a) is the difference: the sum cancels; D is additive (N18.6). Measurability by two copies: take two samples, conditionally independent given E and u; both give the value of the same formula in the same chart up to a dilation, as length is covariant (3.1);
so g_i(E,u) is measurable for the completed σ-algebra of (E,u), and has a Borel version. All blocks at once: enumerate them by rational local times. (c) from (b) for a.e. t, then the scaling of N17.7 for every t. (d) N17.6. *Difficulty 4, 500 lines.*

**N19.6 Gaussian law and continuous version.** *Statement.* Let D(s,t) ∈ ℝ², s,t real, be additive a.s. for each triple, stationary, with independent increments, D(0,c²t) ~ cD(0,t), and measurable in (sample, t). Then D(0,·) has a continuous version, and it is a centred Gaussian process
with covariance |t|Σ on each side, increments independent. *Proof.* 1.4 above (characteristic function, Fatou); Kolmogorov with fourth moments. Libraries: Mathlib `isGaussian_iff_gaussian_charFunDual`, `charFun_gaussianReal`; `GaussianLQG.exists_continuous_modification_Icc`. Pure probability,
**can begin at once**. *Difficulty 2, 500 lines.*

**N19.7 Theorem 19.3** = `thm19_3`. *Proof.* Independence: a finite list of increments right of a cut is a function of the right half, left of it of the left half (N19.5 c, additivity); `prop19_1`. Stationary: N17.6. Scaling: h+b. Then N19.6. Equal variances: N17.2(b) gives
D(0,t) ~ exchanged D(0,−t), and by N17.6 D(0,−t) ~ −D(0,t). Nondegenerate: suppose v·D(0,t) = 0 a.s. for all t. Shift h by a smooth bump f in 𝔻∖{0} (absolutely continuous; the pin on the circle is not moved; the clock changes by a bi-Lipschitz map, so
the statement for a.e. t survives). By Weyl ∫(e^{γf/2} − 1)dω = 0, ω = Σ v_i(new premerger length − old premerger length). Take a typical t with 1/4<|η(t)|<1/2 and i with v_i ≠ 0. The new arc has positive length near η(t), off the other
three arcs up to a null set (N18.5). A rational bump there gives a contradiction. The path from each half: rational times, then continuity. *Uses* N18.7, N19.3, N19.5, N19.6. *Difficulty 3, 450 lines.*

### D. Section 20

**N20.1 Containment (IG only).** *Statement.* Almost surely for all marks with visits s<t, both i: the walk arcs from ξ(s) and from ξ(t) to m_i(s,t) are contained in ξ([s,t]). *Proof.* 2.6 (S6). Density: the visits a of A^i_s before the merger with A^i_s(a) in A^L_t ∪ A^R_t contain no interval, as there is no common piece
(N18.1) and the closed contact set is totally disconnected (N18.3, or `n31_5`). *Difficulty 2, 350 lines.* This is node P2 of the reading of Section 23: **write it once**, the reading of Section 23's proof is the same.

**N20.2 Landing time.** *Statement.* For marks with visits s<t and colour i there is a time τ, a Borel function of (H, marks), in area time of ξ, such that: ξ(τ) = ξ-image of the merger m = m_i(s,t); there are intervals I_n = [s_n,t_n] of mark visits, nested, shrinking to τ, with m on the joining path of s_n and t_n.
*Proof.* The union of the joining paths of neighbours in a finite list s = u_0<…<u_r = t is connected and contains the joining path of s,t (N18.6). Choose the first neighbour pair whose path contains the visit m; refine with mesh → 0. ξ(τ) = image of m by N20.1 and continuity. *Difficulty 3, 400 lines.*

**N20.3 No jump at the merger.** *Statement.* In N20.2, in quantum time, and with Z the continuous version: Z^i_τ = Z^i_s − ν^i_s[0,m]. *Proof.* Put A = Z^i_τ − Z^i_s + ν^i_s[0,m]. For typical u_n ∈ I_n: A = lim ν^i_{u_n}(arc from u_n to its merger with the path below m) ≥ 0, since the
length below m is common. The arcs lie in η(I_n), so they shrink to the point y = η(τ) ≠ 0. For a smooth f with compact support in ℂ∖0 the Weyl rule and continuity give A(h+f) = e^{γf(y)/2}A(h). Given H, take f_n(y) = 1, supported away from 0, energy O(1/n), with circle averages about 0 removed (y is fixed given H). The law of (h+f_n,H) tends to
that of (h,H) in total variation; so A and e^{γ/2}A have the same law, and A<∞ gives A=0. *Remark:* the correct shift after removing the averages has f_n(y) → 1, which is enough. *Uses* N18.7, N19.7, N20.2, Cameron–Martin for the lateral part. *Difficulty 4, 600 lines.*

**N20.4 Minimum formula.** *Statement.* Almost surely for all pairs s<t of marks, both i: min_{[s,t]} Z^i = Z^i_s − ν^i_s[0,m_i(s,t)] = Z^i_t − ν^i_t[0,m_i(s,t)]. *Proof.* ≤ by N20.3. ≥: for a mark u in (s,t) the walk of u passes through m (N18.6), so Z^i_u − Z^i_s ≥ −ν^i_s[0,m]; marks are dense, Z is continuous. *Difficulty 2, 300 lines.*

**N20.5 Tree and map.** *Statement.* `TreeOf.cont`, `low`, `dist`, `net`, `glue`, `contMap`, `ray`. *Proof.* `low`: Brownian motion with σ>0. `dist`, `net`: N20.4. `contMap`, first for marks: given ε, take a finite list of marks in [a,b] such that each η([u_j,u_{j+1}]) has diameter < ε. A mark s in [u_j,u_{j+1}] has its path to the finite tree in this image (N20.1).
The finite tree is compact, its map to ℂ is continuous, so points at tree distance < δ on it are at distance < ε in ℂ. Two marks with treeDist < δ: their projections to the finite tree are at distance < δ. So |η(s) − η(t)| < 3ε. By density and continuity for all s,t. `glue` is the limit δ → 0 with `treeRel_iff_dist`. `ray`: points on A^i_t at length u from a mark t are, by
N20.4 and N20.2, visited at the last time before t at which Z^i ≤ Z^i_t − u; for mergers directly, else by density and continuity from `contMap`. *Difficulty 4, 600 lines.*

**N20.6 All times** = the rest of `thm20_1`. *Statement.* `inner`, `walks`, and Γ_t = union of the two `lengthWalk`s, for all t. *Proof.* `inner`: let v be the last time before t with Z^i ≤ Z^i_t − u. For a mark s close enough to t, min over [s,t] of Z^i is > Z^i_t − u, so the two paths agree from there. `walks`: continuity from
`contMap`; properness: from `inner` the tail is that of a mark, `ends`. Γ_t: for a point y ≠ η(t) and a mark s near t, η([s,t]) misses a neighbourhood of y, and Γ_s = Γ_t there (N17.1 c). The parts of the walks before the common vertex are short, so they miss a neighbourhood of y too (`contMap`). At y = η(t) both sides contain y.
*Difficulty 3, 500 lines.*

**N20.7 (optional).** The quotient as a real tree with its metric: 300 lines. Nothing needs it.

### Table and order

| Node | Lines | Needs | Diff. | | Node | Lines | Needs | Diff. |
|---|---:|---|---:|---|---|---:|---|---:|
| N17.1 | 500 | IG | 2 | | N19.1 | 900 | 15.4 16.2 17.2 | 4 |
| N17.2 | 400 | IG | 3 | | N19.2 | 900 | IG | 4 |
| N17.3 | 500 | 17.1 17.2, 3.1 | 2 | | N19.3 | 800 | 19.1 19.2 17.6 | 3 |
| N17.4 | 600 | 3.1 | 4 | | N19.4 | 1200 | 18.1 19.2 19.3 | 5 |
| N17.5 | 500 | 4.1 | 3 | | N19.5 | 500 | 19.4 18.7 17.7 | 4 |
| N17.6 | 500 | 17.2–17.5 | 3 | | N19.6 | 500 | none | 2 |
| N17.7 | 250 | 17.6 | 2 | | N19.7 | 450 | 18.7 19.3 19.5 19.6 | 3 |
| N18.1 | 500 | 18.2, IG | 3 | | N20.1 | 350 | 17.1 18.1 | 2 |
| N18.2 | 150 | none | 1 | | N20.2 | 400 | 20.1 18.6 | 3 |
| N18.3 | 800 | 18.1, IG | 5 | | N20.3 | 600 | 18.7 19.7 20.2 | 4 |
| N18.4 | 700 | 16.1 16.2 17.4 17.6 | 4 | | N20.4 | 300 | 20.3 18.6 | 2 |
| N18.5 | 600 | 18.3 18.4 17.7 | 4 | | N20.5 | 600 | 20.1 20.4 | 4 |
| N18.6 | 400 | 17.7 18.5, IG | 3 | | N20.6 | 500 | 20.5 17.1 | 3 |
| N18.7 | 500 | 18.4–18.6, 3.1 | 3 | | | | | |

Sum: 27 nodes, 14,900 lines. Section 17: 3,250. Section 18: 3,650. Section 19: 5,250. Section 20: 2,750. The lines are my estimate, not measured.
**Can begin at once, with the IG library alone:** N17.1, N17.2, N18.1, N18.2, N18.3, N19.2, N20.1; with no library: N19.6; without IG: N17.4, N17.5.
**Longest chain:** 17.4 → 17.6 → 18.4 → 18.5 → 18.6 → 18.7 → 19.5 → 19.7 → 20.3 → 20.4 → 20.5 → 20.6.

### Which nodes give which statement

17.1: N17.1–N17.6. 18.1: N17.7, N18.1–N18.7. 18.2: N18.1, N18.2. 19.1: N19.1–N19.3. 19.2: N19.4, N19.5. 19.3: N19.6, N19.7. 20.1: N20.1–N20.6.

### What later sections take from here

| Used by | What | Node |
|---|---|---|
| 21.1, 24.8 | rule at contacts, transverse test at a given pair | N18.1, N18.3 |
| 21.2 | same class ⇒ same point; heights; joining arc in the interval image | N20.1, N20.4, N20.5 |
| 22, 25 | future half with its curve at a fixed time; record of Z^i = bank length swallowed | N19.3, N19.5 b |
| 23.1 | containment | N20.1 |
| 23.3 | independence of the halves, D from a half, frontiers off the interval image | N19.3, N19.5, N17.1 c |
| 24.10, 25 | area clock, multiple points null | N17.3 |
| 27.6 (GapB) | increment inside one block, at all rational cuts | N19.5 a, d |
| 27.3 | landing map, block intervals | N19.3 |

### What is needed from Imaginary Geometry, exactly

H: whole-plane field modulo P = 2πχ, λ = π/√k, χ = 2/√k − √k/2, 0<k<4. Curves: rays of angles ±π/2 from marks (left, right walk), contour `planeContour k H`.

| Fact, for countable families of marks at once, almost surely | Range | Library | Node |
|---|---|---|---|
| order of the marks, interval images, area time, properness, onto, uniqueness | all | `n32_1`, `n32_2` | N17.1 |
| frontier of past and future = two walks and ∞; curve, walks, field determine each other | all | `n32_3` | N17.1, N19.1 |
| H+πχ gives the reversed contour with exchanged walks | all | `Lib/N48_1FinTurn`: `turn_ae` | N17.2 |
| every fresh contact obeys the rule | all | `n27_5` | N18.1 |
| visits which are not fresh have fresh helpers; two visits of one ray | k > 8/3 | `n28_2` | N18.1 |
| permanent merger, no crossing | all; first contact for k ≤ 8/3 | `n28_3`, `n28_4` | N18.1, N18.6 |
| incident half-disk with typical trace at a fresh contact with Δ>0 | all | `n36_1` | N18.3 |
| a prescribed boundary point is not hit | all | `n4_3` | N18.3, N19.4 |
| law of the second wall given the first | all | `n29_8` | N19.1 |
| given the walls: independent fields on both sides, prescribed heights | all | `n32_3` (`wallSplit`) | N19.2 |
| filling of the cells | k ≤ 2 / 2<k<4 | `n34_3`, `n36_2` / `n34_4`, `n36_2` | N19.2, N19.4 |

Not used: 69.2 to 69.4, 70.1, 76.2 to 76.5, and also not 76.6.

---

## 4. Words

The words of the draft of the space-filling curve and the draft of the surfaces are enough. I propose no new Lean definition except the three marked **new**.

| Word of the text | Meaning, fixed | Lean |
|---|---|---|
| curve, contour | ξ in Euclidean area time, η in quantum area time | `curveLaw`, `quantumCurve` |
| past, future, cut | P_t, F_t closed images; Γ_t their intersection | `past`, `future`, `cut` |
| (directed) ray, frontier walk at t | the walk of colour i, read from the curve; for typical t only | `walk` |
| ray at an arbitrary t | the walk of the tree in length parametrization | `lengthWalk` |
| colour i | the label of the ray (angle +π/2: left). For the outward future it is the bank left/right, for the outward past the banks are exchanged | `Side` |
| visit, passage | a time of a walk, not a point | element of `Icc 0 1` for `Curve.run` |
| merger m_i(s,t) | first pair of times from which the walks agree for ever | `Curve.merger`, `tailPairs` |
| length of a walk | measure on the times of the walk, equal from both open sides | `IsCommonLength`, `wallLen` |
| D_i(s,t) | new length to the merger minus old length to the merger | `increment` |
| Z = (L,R) | the continuous version | `lengthPair` |
| intrinsic half | ordered chain of beads with field and outward filling | `IsHalf`, `beads` |
| half in the plane | the closed set | `halfImage` |
| s ∼_i t, d_i | relation and distance of the contour Z^i | `treeRel`, `treeDist` |
| **new:** contact on side e | pair of visits (a,b) at one point, not matched, B locally on side e of A | def in N18.1 from `Passage.onSide` |
| **new:** arm α_i(u), end x_i(u) | see N19.4 | def there |
| **new:** landing time of a merger | τ of N20.2 | def there |
| typical time, successful time | 0, a prescribed time, a.e. time, visit of a mark | write out in each statement, no definition |

**Silent changes of meaning in the text**
1. *Ray at t*: the ray of the field from a prescribed point (18), the walk recovered from the curve (17, 19), the walk of the tree (20). Equal at typical times only.
2. *Length*: a measure on the open sides of a slit (18), a distance in the tree (20). Equal by N20.4, N20.5.
3. *Left, right*: bank of the outward future (17), colour of the ray (18), axis of the half-plane chart (19). They differ by an exchange on the past.
4. *Half*: the closed plane set (17), and the chain of beads, which does not know how it lies in the plane (19). "The half determines" always means the chain.
5. *Past, order*: in 19 reversed (outward), elsewhere in the direction of the curve.
6. *Clock*: Γ_t, P_t do not depend on it, but "fixed time" means quantum time from 17.1 on, Euclidean time in the facts on the contour before.
7. *Up to scale*: the same surface in a first-hit chart (cone), modulo z ↦ az (surface), or with a capacity normalization (23).
8. *Mark*: a prescribed point, a point sampled by area, or a time. For lengths the change needs N17.4 (G2).
9. *Merger*: "matching merger" (19) is the merger in the plane together with its visit on the wall; a contact in the block chart before it is not a merger when k > 8/3.

