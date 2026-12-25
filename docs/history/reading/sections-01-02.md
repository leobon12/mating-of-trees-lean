# Sections 1 and 2 and the classical inputs

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

## Verdict
1. **All nine statements (1.1 to 1.3, 2.1 to 2.6) are true as written**, in all ranges: -1 < ρ < 1, all angles 0 < θ < π, the limit cases θ = π/2 (k = 2) and θ → π (k → 4).
2. **No error found, so none without repair.** I re-derived every step and every constant (list in 1.3).
3. Seven small gaps, all repaired below (1.2). The only one which touches a hypothesis: 2.1 needs null sets in the filtration, and right continuity or the left inverse T_{v-}.
4. Three big inputs are cited, not proved: Moore's theorem (1.1), Lévy-Khintchine with Lévy-Itô (2.4, 2.6), the sector heat kernel (here the text does contain a proof, and it is right).
5. **Lévy-Khintchine and Lévy-Itô can be avoided completely**: new short proof of 2.4 by centred Poisson sums (node C9).
6. **The conformal four-dimensional construction in 2.6 (its longest part) can be dropped**: scaling gives the kernel at every end point at once (C10). Later sections use only the finite-dimensional formula (C8).
7. **1.3 needs only the first half of 1.2** and a three-line argument for connected complements (A2), no finite trees and no disk neighbourhoods.
8. 2.5 is used only by 25.3, which nothing uses; neither is one of the 19 items. Last in order, or left out.
9. **These sections need nothing from Imaginary Geometry** (no field, no curve). From our libraries: planar Brownian motion, its exit laws and polarity, the strong Markov property, Lusin's theorem on analytic sets.
10. **Size: 28 nodes, about 17,100 lines, without the hard direction of Moore's theorem** (26 nodes, 16,300 lines without the optional A5, C12); that direction separately (separate task), my guess 4,000 to 8,000 lines. No Poisson process, subordinator or Lévy process exists in the allowed libraries.

---

## 1. Line-by-line check

### 1.1 What I checked and found right
**Classical inputs (01b).** Girsanov bounds: M² = E(2D)·exp(∫D²), so E M² ≤ e^A and the L¹ cost is ≤ (e^A-1)^{1/2}. Koebe: a₂ of the renormalized map gives |(1-|z|²)f''/f' - 2z̄| ≤ 4, radial integration gives the two stated bounds. Jordan: "each point of the circle borders both components" is right (V would be open and closed in S² minus the shortened arc). Crosscuts, Schoenflies by radial extension, Baire: right.

**1.1.** Necessity: closed classes, saturated separation, quotient topology; S² minus a point is connected. Sufficiency = Bonk-Meyer Theorem 13.8, Definition 13.7 (closed, connected classes, connected complements, at least two classes): the hypotheses agree exactly.

**1.2.** Bessel-3 kernel, bridge density and telescoping right. All four choices of ends are covered. Opposite ends: right after restriction to an inner interval. Second half: the difference of two interval minima is an independent Gaussian increment plus a rest, so it has no atom.

**1.3.** Boundary = one class since 0 < X_t < C - Y_t < C inside. Each other class = one vertical, or one maximal horizontal with its incident verticals. The third relational power plus the square of the boundary is the relation. Right.

**2.1.** The next-point function of the mesh satisfies D(t) ≤ D_ε(t) ≤ D(t+ε). The sum gives 1 - f(sε)/f((s+λ)ε); the limit lies strictly in (0,1); g multiplicative and monotone, β > 0; concavity gives g(u) ≥ u, so β ≤ 1. Comparison process: E e^{-sD*(ξ)} = 1 - (s/(s+λ))^β. One-time laws and restart give all joint laws. Clock, support, shift rule, Lévy property, left limits of X∘T (T is strictly increasing): right.

**2.2.** Counts finite by uniform continuity on [0,T_v]. Labels distinct (no isolated points of F). Finite mean because the count through label 1 is Poisson and finite. Right.

**Sector estimates.** cos θ = -ρ from A^T A = Σ^{-1}; both columns have equal length, so the start A(u,u) is on the bisector (this is used in §22). Kernel, test functions, bounds for I_ν and for the sums, limit at the vertex, survival estimate: right.

**2.3.** Nesting, openings are ancestors, detection at deterministic q, restart: right. Second moment: exponent p' < 2 on the narrower sector; closed to open by 2εw; compact nested time sets: right.

**2.4.** Detection grid counts each gap once; D = a(q)+u is a stopping time since D ≥ q+u/2. Tail bound, n_u(h) constant, p = 2β, exclusion for p ≥ 2: right. At θ = π/2 this gives F = [0,∞), as K = 8 requires.

**2.5.** Right, simultaneously for all s in F and t > s.

**2.6.** Entrance law, exit density, density of the exit measure, tilt formula: right. The clock density |f'|² has a third singular point, w = -d, which the text does not name; no gap, since the limit path stays in compact subsets of ℍ on bounded times off zero.

### 1.2 Gaps and repairs (none serious)
| No. | Place | What is missing | Repair |
|---|---|---|---|
| G1 | 2.1, hypothesis | T_v = inf{ℓ > v} is a stopping time only for a right-continuous filtration; ℓ is adapted only if null sets are in the filtration. The text says "usual augmentation" in the prose before, not in the statement | Assume the null sets. Restart at T_{v-} = inf{ℓ ≥ v}, a stopping time without right continuity; T_{v-} = T_v almost surely for each fixed v. `MoT.Lev.IsRegen` is already in this form |
| G2 | 2.1, "law of F" | No σ-algebra on closed sets is named | Law of F = law of the next-point function (D(q)) for rational q ≥ 0. Same as the usual one. `MoT.Lev.next` does this |
| G3 | 1.2, "a reversed motion is absolutely continuous relative to forward Brownian motion" | Needs the bridge formula | Shorter: on an inner interval each piece has a density relative to Brownian motion started from Lebesgue measure, which is invariant under time reversal (node A4) |
| G4 | 2.3, last lines | The last return v₀ to the base must be > 0 (case t = 2) | v₀ = 0 would make 0 an ancestor, excluded by the oscillation at zero, stated earlier in the proof |
| G5 | 2.4, compensation | Used silently: E_x B_τ = x at the exit | True since p > 1. For the starts that matter it follows from n(sup abs(e) > r) = C r^{-p} (C9) |
| G6 | 2.6, last paragraph | "Sampled processes and jump measures generate the same information" rests on Lévy-Itô | Direct proof in C9(c) |
| G7 | §25.2 uses "distinct local minimum values" for Z^i, and "goes lower immediately after b'", without a reference | The first is proved only for excursions (1.2), the second only for stopping times (2.3) | Both stated for Brownian motion as nodes A5 and C5(e) |

### 1.3 Constants (re-derived; two consistency tests)
- b_p = 2/(θ 2^p Γ(p+1)); ∫ f_t(y) h(y) dy = 1 with f_t(y) = b_p t^{-p-1} h(y) e^{-|y|²/2t}. ∫₀^∞ f_t dt = (2/π) h/|y|^{2p}, as §24 says.
- j(r) = (p/π) r^{-p-1}. Test: minus the time derivative of ∫ f_t dy equals 2 ∫ j(r) (πb_p/2) t^{-p-1} r^{2p} e^{-r²/2t} dr. Both are b_p 2^{p/2} Γ(p/2+1) t^{-p/2-1}.
- All four identities also checked numerically for k = 2.3, 3, 3.7.
- H = n_1(h) = p / (b_p 2^{p/2+1} Γ(p/2+1) Γ(1-p/2)), from n(ζ>1) = 1/Γ(1-p/2). The text does not give H; C9 needs only 0 < H < ∞.
- Lifetime given the exit at r: density (πb_p/2) r^{2p} t^{-p-1} e^{-r²/2t}, total mass 1 (the formula in §§24, 26).

### 1.4 After my own reading: `whole-check.md`
Its entries on these parts agree with the above. It cites Timorin, *Moore's theorem*, as a second source for 1.1. It does not mention G1, G2 or G5.

---

## 2. The shortest valid way

**What later sections really use**
| Statement | Used where | Form that is enough |
|---|---|---|
| 1.1 to 1.3 | nowhere | only the items 1.6, 1.7, 1.8 |
| 2.1 | §4 (Bessel zeros), §14, §24 (simultaneous records), §32 (reflected stable process), §34 | general càdlàg X with values in ℝ^d. Needed in full |
| gap clock | §§4, 14, 15, 24, 27, 29 | the count formula, locally uniform |
| 2.2 | §§4, 24, 29; §32 repeats it with càdlàg paths, extra marks and the terminal jump | **State it once in the general form of B7**, then §32 repeats nothing |
| sector estimates | §22 (survival from (u,u), end in a box), §24 (limit at the vertex, L¹ bounds, derivative at a side) | C2, C3 |
| 2.3 | 2.4; §22 (existence of records); §25 and §26 (opening and closing known at rational times) | C4 to C6 |
| 2.4 | §§22, 24, 25, 27, 29 | in full; also the method (grid detection) in §32 |
| 2.5 | 25.3 only | optional; only its germ argument C7(c) |
| 2.6 | 24.2, 26.1, 26.2; §27 (jumps determine the process) | C8, C10 and C9(c); not the conformal construction |

**Savings**
1. *Lévy theory.* Sato 8.1 and 19.2 are used only for: (i) counts are Poisson (elementary, B2), (ii) the split of the exponent in 2.4 (replaced by C9), (iii) jumps determine the process (C9(c)). About 2,000 to 3,000 lines saved.
2. *2.6.* Under n, by scaling, the normalized shape e/|J| is independent of the size |J|. This is the kernel, defined at every size. About 1,200 lines saved, and Ang-Gwynne's convention is not needed.
3. *Exit law on the rays.* Not by a time change of Brownian motion: the integral of J_r against a test function is bounded and harmonic; stop it (C8a). Conformal invariance of Brownian motion is then not needed in Section 2.
4. *1.3.* Each class meets each vertical line in an interval, so every point off the class reaches the boundary by a vertical segment.
5. *Measurability of coverage.* `QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet` is exactly Kechris 21.10. Nothing to prove.
6. *Not to be used:* the IG library has nothing for these sections. `InteractingSLE/Stochastic/LocalTime` treats one-dimensional diffusions and does not replace 2.1.

**Alternative for 2.1** if the comparison process is unwelcome: the gaps longer than δ, in their order, have i.i.d. lengths; scaling gives the ratio (δ'/δ)^β; δ^β·count is an L²-bounded martingale along δ ↓ 0. It saves the construction of T* and its strong Markov property, but the Laplace transform and the null measure of F need their own proofs. About the same size. I keep the way of the text, since the wedges need Poisson processes anyway.

---

## 3. Nodes

Difficulty: 1 easy, 2 normal, 3 hard. Words `Lev.*` are those of `MoT/LevBasic.lean` and `LevRegen.lean`, which I read against the text: they agree.

### Topology (items 1.6, 1.7, 1.8)

**A1. The rectangle relation is closed** (diff. 2, 500 lines).
*Statement (deterministic).* Let T > 0, let X, Y : [0,T] → ℝ be continuous, zero at 0 and T, positive in between, and C > max(X+Y). R = [0,T]×[0,C]; ~ is generated by the joins (vertical in V_t = {t}×[X_t, C-Y_t]; horizontal segments in {y ≤ X} or in {y ≥ C-Y}). Suppose (H): for no t in (0,T) are there a nondegenerate interval I ∋ t with X ≥ X_t on I and a nondegenerate interval I' ∋ t with Y ≥ Y_t on I'. Then: (a) ∂R is a class; (b) every other class is some V_t, or S ∪ ⋃{V_t : t in I, V_t meets S}, where S = I×{y} is a maximal lower (or upper) horizontal, 0 < y < C; (c) every class is closed, connected and meets some V_t; (d) ~ is closed in R×R; (e) t ↦ [V_t] is continuous and onto.
*Proof.* E₁ (same vertical), E₂ (same lower horizontal: min of X over [s,t] is ≥ y), E₃ (same upper one) are closed. Let E = E₁∪E₂∪E₃∪diagonal. Points of the open rectangle are joined to no boundary point, as 0 < X_t < C-Y_t < C. By (H) each V_t meets at most one nondegenerate horizontal, so chains from a vertical have the form V-S-V; two maximal horizontals on the same side and height which meet are equal. Hence ~ = E∘E∘E ∪ (∂R)². This is closed by compactness. A maximal lower horizontal at height y > 0 has X = y at its ends, so it meets a vertical; a point with y < X_t lies on one.
*Uses:* Mathlib.

**A2. Complements are connected; R/∂R is a sphere** (diff. 2, 450 lines).
*Statement.* In the situation of A1, R' = R/∂R is homeomorphic to S², the image of ~ on R' is a closed equivalence relation with connected classes, there are at least two classes, and every class has connected complement in R'. R'/~ and R/~ are homeomorphic.
*Proof.* R' is the one-point compactification of an open rectangle, hence S². Let K be a class ≠ ∂R. By A1(b), K meets each vertical line in an interval (empty, a point, or V_t with its end at height y). So from any point off K one goes straight up or straight down to ∂R without meeting K. The complement of K in R' is a union of connected sets through the point ∂R. The complement of the class ∂R is the open rectangle.
*Uses:* A1; Mathlib `OnePoint`, stereographic projection.

**A3. Item 1.8, the necessity** (diff. 1, 150 lines).
*Statement.* ~ a closed equivalence relation on S², all classes connected, S²/~ homeomorphic to S². Then every class has connected complement.
*Proof.* As in the text. Uses that S² minus a point is connected.

**A-Moore. Item 1.8, the sufficiency** (diff. 3; separate task).
*Statement.* ~ a closed equivalence relation on S², every class connected, not all of S², with connected complement. Then S²/~ is homeomorphic to S².
Present: `InteractingSLE.Foundations.Jordan.jordan_curve_components`, `...Jordan.arc_not_separates`, `...Schoenflies.schoenflies_closedDisc`, `QuantumZipper.CA.Topo.janiszewski`, `InteractingSLE.PrimeEnd.exists_homeomorph_frontier_of_isJordanCurve`, and Riemann maps. With these: each class has arbitrarily small closed Jordan disk neighbourhoods. Missing: the step from there to a homeomorphism (Timorin's grid argument, or Bing's shrinking criterion). A cover by finitely many such disks alone does not suffice, since uncountably many classes can be large, as the verticals here. I do not cut this further, to avoid a second plan beside the separate task's.

**A4. No double contact** (diff. 2, 800 lines; two workers possible at the marked cut).
*Statement.* X, Y independent Brownian excursions of duration T. Almost surely (H) of A1 holds.
*Proof.* Law of an excursion: norm of the three-dimensional bridge.
(i) For [a,b] in (0,T) the law of X on [a,b] is absolutely continuous relative to W = ∫dx (Brownian motion from x) on C[a,b], a σ-finite measure invariant under time reversal. (Bridge density to time b; Bessel-3 = Brownian motion killed at 0 with factor y/x.)
(ii) [cut for two workers] If (H) fails at t, choose a one-sided interval for X and one for Y, and rational a < t < b inside: X is at its running minimum from a or from b at t, and so is Y: four cases.
(iii) Under W, x(t) minus its running minimum from the left end has the law of |β|, β a Brownian motion from 0 (kernel p_s(y-x)+p_s(y+x)). So a common contact is a common zero of β₁ and β₂, each perhaps run backwards.
(iv) On an inner interval both are absolutely continuous relative to W, so the pair is absolutely continuous relative to planar Brownian motion started from Lebesgue measure. That misses 0 from every start ≠ 0.
*Uses:* `InteractingSLE.IsPlanarBrownian.ae_ne_of_ne`. The identity in (iii) was not found in the libraries (about 300 of the lines).

**A5. Distinct local minima** (diff. 2, 300 lines). For the second half of 1.2; used in §25.2 and C12.
*Statement.* B a real Brownian motion. Almost surely, for all rational p₁ < q₁ < p₂ < q₂, the minima of B over [p₁,q₁] and [p₂,q₂] differ; hence two different local minima have different values. Same for a Brownian excursion on (0,T), so a nondegenerate maximal horizontal at an interior height meets at most three verticals.
*Proof.* The difference is B_{p₂}-B_{q₁} plus a variable independent of it. For the excursion: A4(i).

**A6. Items 1.6 and 1.7** (diff. 1, 200 lines).
*Statement.* X, Y as in A4. Almost surely, for every C > max(X+Y): ~ is closed, R/~ is homeomorphic to S², and t ↦ [V_t] is a continuous surjection [0,T] → R/~.
*Uses:* A1, A2, A4, A-Moore.

### Poisson processes and regeneration (2.1, 2.2)

**B1a. Poisson processes: construction and Laplace formula** (diff. 2, 700 lines; shared with the draft of the surfaces).
*Statement.* For σ-finite M on a standard Borel space there is a point process N with `Lev.IsPoisson N M`; its law is unique; E e^{-N(f)} = exp(-M(1-e^{-f})) for measurable f ≥ 0; restrictions to disjoint sets are independent; images under measurable maps are Poisson when the image measure is σ-finite.
*Proof.* Finite M: a Poisson number of i.i.d. points. σ-finite: countable sums. Step functions, then monotone limits.

**B1b. Mecke formula, tilting, conditional marks** (diff. 2, 700 lines).
*Statement.* (a) E ∫ H(x, N-δ_x) N(dx) = ∫ E H(x,N) M(dx) for measurable H ≥ 0. (b) If E e^{-N(f)} > 0, then under the law with density e^{-N(f)}/E e^{-N(f)} the process is Poisson with intensity e^{-f}M. (c) If M(ds,de) = m(ds)K(s,de) with K a Markov kernel and π is the projection to s, then given π(N) the marks are independent with laws K(s,·), in the sense of `Lev.CondIndepMarks`.
*Proof.* On finite pieces from the i.i.d. description, then exhaust.
*Uses:* B1a.

**B2. Counts with independent increments** (diff. 2, 500 lines).
*Statement.* Let S = ⋃S_j be standard Borel and N a random point measure on (0,∞)×S such that for each finite family of disjoint sets A_i in some S_j the count vector (N((0,v]×A_i))_i is finite, has stationary independent increments, and almost surely no two points have the same label. Then N is Poisson with intensity dv⊗n, n(A) = E N((0,1]×A), finite on each S_j.
*Proof (no Lévy theory).* Divide (0,1] into m cells. P(a cell is empty)^m = P(N((0,1]×⋃A_i) = 0) > 0, for otherwise every cell of every division would be hit. So m·P(cell not empty) converges. Labels are distinct and finitely many, so P(some cell has ≥ 2 points) → 0 and m·P(cell has ≥ 2) → 0. Therefore E ∏ s_i^{N_i} = lim (1 - Σ p_{m,i}(1-s_i) + o(1/m))^m = ∏ exp(-λ_i(1-s_i)). Finite counts have finite mean, so n is finite on S_j. Independent increments give rectangles; a π-system argument gives the rest.
*Uses:* B1a.

**B3. The stable subordinator and its range** (diff. 2, 900 lines).
*Statement.* 0 < β < 1, N Poisson of intensity dv ⊗ β/Γ(1-β) x^{-1-β}dx, T*_v = the sum of x over points with label ≤ v. Almost surely T* is finite, càdlàg, strictly increasing, unbounded. E e^{-qT*_v} = e^{-vq^β}. The closed range F* is Lebesgue null and its gaps are exactly the intervals (T*_{v-},T*_v) at the jumps. P(t ∈ F*) = 0 for t > 0. With L_t = inf{v : T*_v > t}, the process after L_t is a copy independent of the past. For ξ exponential of rate λ, independent, and D* the next-point function: E e^{-sD*(ξ)} = 1-(s/(s+λ))^β.
*Proof.* As in the text; strong Markov by dyadic labels from above.
*Uses:* B1a, B1b.

**B4. The index** (diff. 2, 600 lines).
*Statement.* `Lev.IsRegen` gives a unique β in (0,1] with E e^{-sD(ξ)} = 1-(s/(s+λ))^β for all s, λ > 0, ξ exponential of rate λ and independent. Hence E e^{-sD(t)} is determined by β for every t > 0.
*Proof.* As in the text (renewal mesh, D ≤ D_ε ≤ D(·+ε), ratio limit, multiplicative function, concavity). Every t by scaling and continuity.
*Uses:* uniqueness of Laplace transforms, `ReflectedGMS.ae_eq_of_integral_exp_neg_mul_eq` (or a copy; that library is not on the list of our rules).

**B5. The law of F** (diff. 2, 500 lines).
*Statement.* Under `IsRegen` with index β < 1, (D(q)) for rational q ≥ 0 has the law of (D*(q)). For β = 1, F = [0,∞) almost surely.
*Proof.* Both are Markov in q with the same kernel: from x to x if x ≥ u, otherwise to x plus an independent copy of D(u-x). F is the closure of {D(q)}.
*Uses:* B3, B4.

**B6. Local time (Lemma 2.1)** (diff. 3, 900 lines).
*Statement.* `MoT.Lev.lemma_2_1`, and in addition: (a) for each v, T_{v-} is a stopping time, T_{v-} = T_v almost surely, ℓ(T_v) = v; (b) almost surely for all s in F the clock of (F-s)∩[0,∞) given by the count formula is ℓ_{s+·}-ℓ_s; (c) (F,ℓ) has the law of (F*,L); (d) F has no isolated point if β < 1.
*Proof.* β = 1: ℓ_t = t. β < 1: for T*, δ^β·#{jumps > δ with label ≤ v} → v/Γ(1-β) (strong law for the unit-rate Poisson process x ↦ x^{-β}/Γ(1-β)), uniformly by monotonicity; label count and count of completed gaps differ by at most one. This is a measurable functional of (D(q)), so it passes to F by B5. (b) by subtracting counts. Restart at T_{v-} gives the Lévy pair.
*Uses:* B3, B5; Mathlib strong law.

**B7. Marks (Lemma 2.2, general form)** (diff. 2, 700 lines).
*Statement.* `IsRegen` with β < 1, X càdlàg in ℝ^d. The mark of the gap (a,b) is the path X_{(a+u)∧b} - X_a, u ≥ 0 (so the value at b is included), with ζ = b-a. The points (ℓ_b, e, ζ) are Poisson with intensity dv⊗n; n(ζ>t) = t^{-β}/Γ(1-β); if X is continuous, n(sup|e| > r) < ∞ for r > 0. Further version: X may carry a marked point process of its jumps, if the restart holds for the pair (this is what §32 uses).
*Proof.* Counts with ζ > ε (or sup|e| > ε) up to label v are known at T_v and finite; labels distinct by B6(d); restart at T_v; then B2.
*Uses:* B2, B6. The Lean `lemma_2_2` is the continuous case; I recommend this wider form.

### The sector and the ancestor-free set (2.3 to 2.6)

Standing: Z = (L,R) is `Lev.IsPlanarBM σ ρ`, B = AZ, G = {0 < φ < θ}, cos θ = -ρ, p = π/θ, h = r^p sin pφ, τ = exit time from G, P_t = killed semigroup.

**C0. Planar Brownian tools** (diff. 2, 700 lines).
*Statement.* (a) B is a standard planar Brownian motion; A maps the open quadrant onto G, and |Ae₁| = |Ae₂|. (b) Strong Markov at finite stopping times of a filtration with independent increments and null sets: the path after S is independent of 𝓕_S and has the law of B. (c) Scaling; reversal u ↦ Z_q - Z_{q-u} on [0,q]; sign change; exchange of L and R. (d) Almost surely each coordinate takes both signs in every (0,ε), and is unbounded below. (e) Germ law: ⋂_n σ(B_u : u ≤ 1/n) is trivial.
*Uses:* `QuantumZipper.StrongMarkov.map_restrict_smPath_eq` (real; to be repeated for pairs), `InteractingSLE.Sec2.Restart.isFilteredBrownianReal_restart_cond`, `QuantumZipper.Thm14FromThm13.isBrownianReal_revBM`.

**C1. Exit from the sector, and h** (diff. 2, 500 lines).
*Statement.* From x in G: τ < ∞ almost surely; B_τ is on ∂G and not 0; E_x[h(B_t); t < τ] = h(x) for all t; sup_{s≤t}|B_s| has all moments.
*Proof.* G lies in a half-plane. Polarity of 0. Stop h in truncated sectors away from the vertex, then exhaust.
*Uses:* C0, `InteractingSLE.IsPlanarBrownian.ae_exitTime_H_lt_top`, `.integral_exitPoint_eq`, `.integral_dynkin_stopped`, `.ae_ne_of_ne`.

**C2. The killed kernel** (diff. 3, 1200 lines; cut: (i) with (ii), then (iii)).
*Statement.* For x = re^{iφ} in G, t > 0, the law of B_t on {t < τ} has the density P_t(x,y) = (2/(θt)) e^{-(r²+s²)/2t} Σ_{j≥1} I_{jp}(rs/t) sin(jpφ) sin(jpψ), y = se^{iψ}; the series converges absolutely and locally uniformly, together with its ψ-derivative up to the sides.
*Proof.* (i) Bounds: I_ν(z) ≤ (z/2)^ν e^z/Γ(1+ν); Σ_j a^{jp}/Γ(1+jp) ≤ C a e^a for a ≥ 1 and ≤ C a^p for a ≤ 1; the same with an extra factor j or j², other constants. (ii) For g = s^ν sin(νψ) e^{-ds²/2}, ν = jp, d > 0, the function u(t,x) = (1+dt)^{-1-ν} r^ν sin(νφ) e^{-dr²/(2(1+dt))} solves ∂_t u = ½Δu and vanishes on ∂G, so E_x[g(B_t); t < τ] = u(t,x). (iii) The series integrates g to the same value (sine orthogonality; ∫ s^{ν+1} e^{-αs²/2} I_ν(βs) ds = β^ν α^{-ν-1} e^{β²/2α}). Laplace uniqueness in s² and density of sine polynomials identify the measures.
*Note.* (ii) needs Dynkin's formula with time dependence; the library has it for functions of space only (`InteractingSLE.IsPlanarBrownian.martingale_dynkin`). About 250 extra lines. Bessel I is not in Mathlib; define it by its series.
*Uses:* C1.

**C3. Consequences** (diff. 2, 900 lines).
*Statement.* (a) P_t(x,y)/h(x) → f_t(y) = b_p t^{-p-1} h(y) e^{-|y|²/2t} as x → 0 in G, locally uniformly in (t,y) in (0,∞)×G. (b) For t in a compact subset of (0,∞) and 0 < |x| ≤ 1: P_t(x,y) ≤ C|x|^p g(|y|), g with Gaussian decay; so (a) holds in L¹(dy) along the bisector. (c) c(1∧(ε/√t)^p) ≤ P_{εw}(τ > t) ≤ C(1∧(ε/√t)^p) for all ε, t > 0, w the unit bisector vector. (d) f_s P_t = f_{s+t}; ∫f_t h = 1; ∫₀^∞ f_t dt = (2/π)h/|y|^{2p}. (e) P_t(y,z)/dist(z,∂G) converges as z → ξ, ξ an inner point of a side, with bound C_y t^{-2}e^{-c_y/t} (used in §24.2).
*Proof.* |sin jpφ| ≤ j sin pφ and C2(i). (c): integrate (a) for t = 1; monotone along the bisector since G+w ⊂ G; scaling. (e): reflected kernel of the half-plane on that side.
*Uses:* C2.

**C4. The set F, pathwise and in time** (diff. 2, 800 lines).
*Statement.* F = {t ≥ 0 : no s in (0,t) is an ancestor of t}, s an ancestor of t iff B_u-B_s ∈ G for all u in (s,t]. For every continuous path: F is closed, 0 ∈ F; intervals (s, b(s)), b(s) = first exit, are nested or disjoint; if a component (a,b) of the complement has a > 0, then a is an ancestor and b = b(a). Almost surely: no component has a = 0 or b = ∞. For fixed q > 0 the event q ∉ F and a(q) = inf{ancestors of q} are measurable for the completed 𝓕_q; b(q) = the first exit of B-B_{a(q)} after q is a stopping time; {F∩[s,t] ≠ ∅} is in the completed 𝓕_t.
*Proof.* As in the text. The relation is Borel in (path, s); its projection is analytic.
*Uses:* C0, `QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet`.

**C5. F is regenerative (2.3, first part)** (diff. 2, 600 lines).
*Statement.* For every ρ in (-1,1), (F,B) and (F,Z) satisfy `Lev.IsRegen` for the completed filtration of Z (and for any larger one with independent increments). (e) Almost surely for every gap (a,b): exactly one coordinate of Z_b-Z_a is zero, the other is positive; and in every (b,b+ε) each coordinate goes strictly below its value at b.
*Proof.* Unbounded: running minima of L are in F. At S in F: earlier ancestors cannot reach beyond S, S itself is none by oscillation, so F-S = F(B_{S+·}-B_S). (e): strong Markov at q and at b(q), q rational; exit off the vertex (C1).
*Uses:* C0, C1, C4.

**C6. Gaps and simultaneous records exist (2.3, second part)** (diff. 2, 700 lines).
*Statement.* θ > π/2. Then P(F ≠ [0,∞)) > 0, and with positive probability there is t in [1,2] with Z^i_t = min_{[0,t]}Z^i < -1 for i = L, R.
*Proof.* Narrower closed sector G', same bisector, aperture θ' in (π/2,θ), p' < 2; J a closed disk in its interior on which both coordinates of A^{-1}x exceed 1. Good times t in [1,2]: B_t-B_s+εw ∈ G' for s ≤ t, and B_t ∈ J. By reversal and C3 for θ': probability ≥ cε^{p'}; for u < t jointly ≤ Cε^{2p'}(t-u)^{-p'/2}. Second moment inequality; compact nested sets as ε ↓ 0. Then -Z has the record. The path W_v = B_2-B_{2-v} has an ancestor: the last return v₀ to W_{2-t} in [2-t,2], with v₀ > 0 by oscillation.
*Uses:* C0, C3 (applied to θ').

**C7. Simultaneous records** (diff. 2, 400 lines; used in §24 and C12).
*Statement.* θ > π/2, F_* = {t : Z^i_t = min_{[0,t]}Z^i, i = L,R}. (a) F_* is closed and (F_*,Z) satisfies `IsRegen`. (b) F_* has almost surely no isolated point. (c) Almost surely 0 is a limit of points of F_*∩(0,∞); the same after every finite stopping time for the increments from it.
*Proof.* (c): C6, scaling, germ law. Unbounded by scaling and (c). (b): the first record after a rational time is a stopping time.
*Uses:* C0, C6. (Index 1-p/2: §22.)

**C8a. Exit law on the rays** (diff. 2, 400 lines).
*Statement.* From y in G, B_τ has on each of the two rays the density J_r(y) = (p r^{p-1}/π) h(y)/|y^p-d|², r > 0, d = r^p on the ray φ = 0 and d = -r^p on φ = θ.
*Proof.* For φ₀ continuous with compact support in (0,∞) on one ray, ∫J_r(y)φ₀(r)dr is the Poisson integral in ℍ composed with y ↦ y^p: bounded, harmonic, with boundary values φ₀ on this ray and 0 on the other, also at the vertex. Stop in truncated sectors.
*Uses:* C1, `InteractingSLE.poissonKernelH`.

**C8b. The gap measure: Markov property, index, entrance law** (diff. 3, 1000 lines; cut after (c)).
*Statement.* Suppose β < 1 and let n be the measure of B7 for X = B. (a) For u > 0, on ζ > u, given the path to u, the rest is Brownian motion from e(u) run to its exit from G; n_{u+t} = n_uP_t, where n_u(f) = n(f(e(u)); ζ > u). (b) With S_c(e)(t) = c·e(t/c²): the image of n under S_c is c^{2β}n; n(sup|e| > r) = Cr^{-2β}, C < ∞. (c) 0 < n_1(h) =: H < ∞, and β = p/2. (d) n_t(dy) = H f_t(y)dy. (e) For 0 < t₁ < ... < t_m and on either ray, n(e(t_i) ∈ dy_i, t_m < ζ, exit ∈ dr) = H f_{t₁}(y₁) ∏ P_{t_i-t_{i-1}}(y_{i-1},y_i) J_r(y_m) dy dr; the exit measure is H(p/π)r^{-p-1}dr on each ray.
*Proof.* (a) Grid q = ju/2; q ∉ F with q-u/2 ≤ a(q) < q; D = a(q)+u is a stopping time; test D < b(q), ℓ_D ≤ 1; sum the strong Markov identities. (b) Count formula and scaling. (c) Gaussian tail of n_1 through the hit of radius r/2; P_th = h; n_u(h) constant; scaling. (d) n_εP_{t-ε} = n_t, split at |x| = δ, C3(a). (e) from (a), (d), C8a; the exit measure by t ↓ 0.
*Uses:* B6, B7, C1, C3, C4, C5, C8a.

**C9. The sampled path is a pair of independent stable processes** (diff. 3, 800 lines). *Replaces Lévy-Khintchine and Lévy-Itô.*
*Statement.* θ > π/2 (so β = p/2 in (1/2,1), 1 < p < 2), J = e(ζ) in Z-coordinates. (a) n(M²∧M) < ∞ for M = sup|e|, and n(J-e(δ); ζ > δ) = 0 for δ > 0. (b) E e^{iλ·Z(T_v)} = exp(v∫(e^{iλ·J}-1-iλ·J)dn) = exp(v(Ψ(λ₁)+Ψ(λ₂))), Ψ(u) = c∫₀^∞(e^{iux}-1-iux)x^{-1-p}dx, c > 0; so the coordinates of Z(T_v) are independent spectrally positive strictly p-stable processes with the same law (`Lev.IsPosStablePair`). (c) For each v and i, Z^i(T_v) is the limit in probability as ε ↓ 0 of Σ{J^i : label ≤ v, J^i > ε} - v n(J^i; J^i > ε); so σ(Z(T_v) : v ≥ 0) and the σ-algebra of the point process of (label, J) agree up to null sets.
*Proof.* (a) C8b(b) with 1 < p < 2. n(M; ζ > δ) < ∞, so for n_δ-almost every x the motion from x stopped at its exit is dominated by an integrable variable, and E_xB_τ = x. (b) Let σ_j, τ_j be the successive times "age δ reached" and "gap closed" for gaps longer than δ, and Y_t = Z_t - Σ_j(Z_{t∧τ_j}-Z_{t∧σ_j}). For a stopping time S ≤ m, E|Y_S|² ≤ C·E Leb{t ≤ m : age at t is ≤ δ} → 0 as δ ↓ 0, since F is null. With S = T_v∧m: Z(T_v) = lim in probability of Σ(J-e(δ)) over gaps with label ≤ v and ζ > δ. Its characteristic function is exp(v n(φ(λ·(J-e(δ))); ζ > δ)), φ(x) = e^{ix}-1-ix, by (a). |φ(x)| ≤ min(x²,2|x|) and |J-e(δ)| ≤ 2M: dominated convergence. J lies on one axis (C5(e)); scaling gives the density, exchange of L and R equal constants. Processes: independent increments (B6). (c) The same estimate for g = 1{ζ>δ}(J-e(δ)) - 1{|J|>ε}J, |g| ≤ 3M, g → 0.
*Uses:* B1, B6, B7, C0, C5, C6, C8b.

**C10. Marks given the sampled path (2.6)** (diff. 2, 500 lines).
*Statement.* θ > π/2, 𝒮 = σ(Z(T_v) : v ≥ 0). For i = L,R let μ_i be the law under n( · | J on axis i, |J| > 1) of S_{1/|J|}(e). Given 𝒮 the gap paths with their lifetimes are independent, the one at the jump l on axis i having the law (S_l)_*μ_i (`Lev.CondIndepMarks`). For every l > 0 this law has the finite-dimensional densities of C8b(e) divided by H(p/π)r^{-p-1}, r = |A(l e_i)|.
*Proof.* The image of n under S_c is c^p n, so the shape is independent of the size, and n = Σ_i ∫c l^{-1-p}dl (S_l)_*μ_i. Then B1b(c) and C9(c). Densities: almost every l from C8b(e), every l by scaling.
*Uses:* B1b, C8b, C9.
*Consequence:* "normalized Brownian excursion from the vertex to a boundary point" is defined as (S_l)_*μ_i. If the agreement with Ang-Gwynne (4.3) is wanted as a remark, add the conformal construction (1,200 lines, not needed).

**C11. Theorem 2.4 and item 1.13 given the covariance** (diff. 1, 200 lines).
*Statement.* θ ≤ π/2: F = [0,∞) almost surely. θ > π/2: β = p/2 and Z(T_v) is as in C9(b). For ρ = -cos(πk/4), 2 < k < 4: θ = πk/4, p = 4/k = K/4. For a clock cℓ, c > 0, the speed changes and nothing else.
*Proof.* If β < 1, then β = p/2 < 1, so θ > π/2. If θ > π/2, then C6 excludes β = 1.
*Uses:* B5, C6, C8b(c), C9.

**C12. Lemma 2.5** (diff. 2, 500 lines; optional, last).
*Statement.* Almost surely for all s in F, t > s: t ∈ F iff t has no ancestor in (s,t).
*Proof.* As in the text, for θ > π/2 (otherwise nothing to prove). Reverse from a rational q > t; C7(b) gives uncountably many records in every open interval that meets the record set. Nonstrict records are countable (a tie is the first return to the minimum after a rational time, and the path goes lower at once). The last strict record q-s is therefore approached from the left by strict ones.
*Uses:* C0, C4, C7.

### Sum
| Group | Nodes | Lines |
|---|---:|---:|
| A1 to A6 without Moore | 6 | 2,400 |
| B1a to B7 | 8 | 5,500 |
| C0 to C12 (C8 in two) | 14 | 9,200 |
| together (28; without the optional A5, C12: 26) | 28 | 17,100 |
| Moore, hard direction | separate task | 4,000 to 8,000 |

**Order.** At once and independently: A1, A3, A4, A5, B1a, C0. Then A2; B1b, B2, B3, B4; C1, C4. Then B5, B6, B7; C2, C3, C5, C6. Then C7, C8a, C8b, C9, C10, C11. The long chain is C1 - C2 - C3 - C8b - C9 - C10; C2 is the bottleneck and should start first.

**Imaginary Geometry:** no node uses it.

---

## 4. Words

**Fixed by this reading**
| Word | Meaning | Lean |
|---|---|---|
| correlated planar Brownian motion | centred Gaussian, continuous, covariance σ²(s∧t), correlation ρ | `Lev.IsPlanarBM σ ρ` |
| ancestor | s < t, both coordinates on (s,t] strictly above their values at s | a relation on paths ℝ≥0 → ℝ×ℝ, strict on both coordinates |
| ancestor-free set F | t ≥ 0 without ancestor in the **open** interval (0,t); so 0 ∈ F, and 0 is never counted as an ancestor | set of ℝ≥0 |
| gap (a,b) | bounded component of the complement; a, b ∈ F | `Lev.IsGap` |
| law of a random closed set | law of its next-point function | `Lev.next` |
| regenerative with observed X | hypotheses of 2.1 with null sets in the filtration | `Lev.IsRegen` |
| local time ℓ | **normalized**: Γ(1-β) lim δ^β #gaps; for β = 1, ℓ_t = t | `Lev.IsLocalTime`, `Lev.GapClock` |
| T_v, T_{v-} | right and left inverse of ℓ | `Lev.invR`, `Lev.invL` |
| label of a gap | ℓ_a = ℓ_b, not a time | `Lev.gapLabels` |
| mark | path from the opening, stopped at the closing (end value included), with ζ | `Lev.gapMark` |
| simultaneous record set F_* | both coordinates at their **weak** running minimum | new word, used in §§22, 24, 25 |
| excursion of duration T (§1) | norm of the 3-dimensional Brownian bridge | separate task |
| cone excursion to the point l on axis i | (S_l)_*μ_i of C10 | in place of "normalized Brownian excursion" |
| rectangle relation | generated equivalence on the subtype [0,T]×[0,C]; quotient topology | tested, see below |

**Where the text changes a word silently**
- *X*: excursion in §1, observed process in §2.1. *T*: duration in §1, inverse local time in §2. *D*: next point (2.1), stopping time a(q)+u (2.4), added drift (classical inputs); in §24, D^i are heights above the minimum.
- *Excursion*: in §1 a positive path with zero ends; in 2.6 a path in the quadrant from the corner to a side.
- *Marks in B-coordinates or in Z-coordinates*: 2.4 and most of 2.6 work in G; the results are stated in the quadrant. J_r is a density in the distance r = |A(l e_i)|, not in the jump size l. A factor |Ae_i| enters when one passes.
- *Record*: weak in 2.3 and F_*, strict in half of 2.5.
- *F "ancestor-free"* in §2 and *F_** in §24 are different sets of indices p/2 and 1-p/2, both called by "the local time of 2.1".
- *b*: right end of a gap here, γ/2 in §24. *β*: index here, w/γ in §4. *h*: harmonic function here, field elsewhere (§24 says so). *A*: whitening here, area elsewhere.
- *Observed by time t*: means up to null sets.
- *Interior height* in 1.2: 0 < y < C.

**Two definitions of a Poisson process are being written**: `Lev.IsPoisson` (LevBasic) and `IsPoissonPP` (planned in the draft of the surfaces). One should go, before B1a starts.

**Test.** a test file compiles: the rectangle relation as a setoid on the subtype, the ancestor relation, the ancestor-free set and a proof that it is closed for a continuous path; also the presence of the two main library theorems (Lusin, polarity).
