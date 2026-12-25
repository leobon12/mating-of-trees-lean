# Section 24

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

**Verdict.**
1. 24.1 to 24.6 and their running text are true as written. Every step was re-derived, every constant recomputed (some also numerically, a test file). The section is only for 2 < k < 4 (4 < K < 8); k → 2 and k → 4 are not used by anybody.
2. No false statement and no gap without repair. Nine gaps, G1 to G9, all repaired below.
3. **24.7 to 24.10 (589 lines of proof, all of the Imaginary Geometry of this section, the "hardest place" of our own notes on the library) can be deleted.** They serve only one purpose: tightness of the curves β_n in 26.1. A deterministic lemma (L1 to L3 below) gives more, uniform convergence, from facts which 26.1 has anyway. My proof is complete on paper; **nobody else has checked it yet, and it should be checked before 24.7 to 24.10 are given up.**
4. I read 24.7 to 24.10 and found no error, but did *not* compare every step with the edition. They are not certified by me.
5. With the replacement §24 uses no Imaginary Geometry directly, only 19.1, 21.2 and the bank rule of §22. It no longer needs 23.1 or 18.2.
6. The price: the estimate `eq:terminal` of §26 is needed (the reading of Sections 25 and 26 wants to drop it). It has a proof of about 250 lines (N17).
7. The conformal centre of the area (35, l. 173–199) can be replaced by two medians.
8. Size (estimates): N1 to N17 in 20 pieces, about 10,200 lines; L1 to L3, about 1,500 lines. **Together 23 nodes, about 11,700 lines.** Keeping 24.7 to 24.10 instead of L1 to L3 would cost, by a rough guess, 4,000 to 6,000 lines, with bridges into the inside of IG proofs.
9. Can begin without waiting for any other section: L1, L2, L3, N4, N7, N10.
10. Bottlenecks: N5a (24.2) and N14 to N16 (24.6). They need the reading of Sections 1 and 2 C2, C3 and the reading of Sections 3 to 6 A4, A9, A12.

Method: all lines re-derived before `paper/whole-check.md` was opened; it accepts §24 and has nothing beyond this list. No Lean was run for this report. Library names were found in the sources or in `the library map`, `the library map`; they were not elaborated by me. Labels A*, B*, C* are nodes of `the reading of Sections 1 and 2.md`, except where "the reading of Sections 3 to 6" stands before them; Tr*, Fl* are nodes of `the reading of Sections 25 and 26.md`.

---
## 0. The replacement for 24.7 to 24.10

**Why it is possible.** By `MAP.md` and a search in `paper/parts`: 24.7 is used by 24.8, 24.8 by 24.9, 24.9 by 24.10, and 24.10 only by 26.1 (39, l. 365 and 411). There it gives "β_n lies in a compact set of curves". But in 26.1 the curves β_n have, on [u_n, ζ−u_n], the *same* Brownian path and the *same* interval records as the limit curve α, and their occupation measures converge. That already forces convergence.

**Setting (deterministic).** 𝔻̄ closed disk, ρ ∈ ∂𝔻, ζ, l > 0, M ∈ ℕ.
- *Limit path.* e = (e^i, e^j) ∈ C([0,ζ],ℝ²), e(0) = 0, e^i(ζ) = 0, e^j(ζ) = l, both coordinates > 0 on (0,ζ). **(E)** If 0 < s < ζ and e^j(s) = min_{[s,ζ]} e^j, then e^j(s) < l.
- *Limit curve.* α ∈ C([0,ζ],𝔻̄) onto, α(0) = α(ζ) = ρ, μ_α := α_*Leb, μ_α(∂𝔻) = 0.
- *Approximations.* 0 ≤ σ_n < τ_n ≤ ζ, σ_n → 0, τ_n → ζ. β_n ∈ C([0,ζ],𝔻̄), β_n([σ_n,τ_n]) = 𝔻̄, constant on [0,σ_n] and on [τ_n,ζ], β_n(σ_n), β_n(τ_n) ∈ ∂𝔻. Paths e_n ∈ C([0,ζ],ℝ²), u_n → 0, e_n = e on [u_n,ζ−u_n], sup_{[ζ−u_n,ζ]} |e_n−e(ζ)| → 0.
- *Link in e_n:* s ~ t iff for a coordinate c: e_n^c(s) = e_n^c(t) = min over the interval between s and t of e_n^c.
- **(F)** If s,t ∈ [σ_n,τ_n] and β_n(s) = β_n(t) ∈ 𝔻 (the open disk), then s and t are joined by at most 6M links of e_n with all times in [σ_n,τ_n].
- **(B)** If s ∈ [σ_n,τ_n] and e_n^j(s) = min_{[s,τ_n]} e_n^j, then β_n(s) ∈ ∂𝔻.
- **(R)** Put K_u := α([0,u]∪[ζ−u,ζ]), K_{n,u} := β_n([0,u]∪[ζ−u,ζ]). For every u in a set of numbers with infimum 0 there is n(u) so that for n ≥ n(u): to every component C of 𝔻∖K_u belongs a component C' of 𝔻∖K_{n,u} and a conformal bijection φ: C → C' with α^{-1}(C) = β_n^{-1}(C') and φ(α(t)) = β_n(t) for t in this set.
- **(M)** μ_n := (β_n)_*(Leb|[σ_n,τ_n]) → μ weakly on 𝔻̄, and μ has no atom. **(M')** β_n^{-1}(𝔻) ∩ [σ_n,τ_n] is dense in [σ_n,τ_n].

**Conclusion.** Along a subsequence there is a Möbius automorphism φ of 𝔻̄ with β_n → φ∘α uniformly on [0,ζ]. In particular μ = φ_*μ_α, and β_n(σ_n), β_n(τ_n) → φ(ρ).

**Proof.**

*Step 1 (node L1).* **Claim.** For compact T ⊂ (0,ζ) there is u₀, and for each u ≤ u₀ from the set in (R) an n₀(u), so that for n ≥ n₀(u), t ∈ T: β_n(t) ∈ ∂𝔻 or β_n(t) ∉ K_{n,u}.
Otherwise there are u → 0 and n → ∞ (chosen so late that u_n < u, σ_n < u, τ_n > ζ−u) and t_n ∈ T with β_n(t_n) ∈ 𝔻 ∩ K_{n,u}. So β_n(t_n) = β_n(t') with t' ∈ [0,u]∪[ζ−u,ζ]; as the value is not on ∂𝔻, it is no end point of β_n and t' ∈ [σ_n,τ_n]. By (F) take a chain t_n = s_0 ~ … ~ s_m = t', m ≤ 6M. All s_q have the same image under β_n. Let s_{q+1} be the first member outside (u,ζ−u); write s = s_q, s' = s_{q+1}, c the coordinate of the link.
 - s' ≤ u: 0 < e^c(s) ≤ e^c(u) → 0.
 - s' ≥ ζ−u, c = i: 0 < e^i(s) ≤ e^i(ζ−u) → 0.
 - s' ≥ ζ−u, c = j: e^j(s) = min_{[s,s']} e_n^j ≤ e^j(ζ−u) → l. If e^j(s) = min_{[s,τ_n]} e_n^j, then β_n(t_n) = β_n(s) ∈ ∂𝔻 by (B), excluded. So some r ∈ [s',τ_n] has e_n^j(r) < e^j(s); hence e^j(s) ≥ inf_{[ζ−u,ζ]} e_n^j → l. Thus e^j(s) → l, and e^j(s) = min_{[s,ζ−u]} e^j.
 
 Let s* be a limit point of s. In the first two cases e^c(s*) = 0, so s* ∈ {0,ζ}. In the third, e^j(s*) = l = min_{[s*,ζ]} e^j, so s* = ζ by (E) (s* = 0 is impossible, e^j(0) = 0 < l). So s_0 has its limit points in T and s_q in {0,ζ}. Pass to a subsequence with m and the colours constant and s_0,…,s_q convergent. Before the exit all links are links of e in (u,ζ−u), and links of the fixed path e are closed under limits. Some limit link joins x ∈ (0,ζ) to 0 or to ζ. To 0: e^c(x) = e^c(0) = 0. To ζ, c = i: e^i(x) = 0. To ζ, c = j: e^j(x) = l is a suffix minimum, against (E). All impossible. ∎

*Step 2 (node L2).* For ε > 0 small and u small, K_u ⊂ B(ρ,ε), so one component C_u of 𝔻∖K_u contains 𝔻∖B̄(ρ,ε), a connected set. Let φ_{n,u} be its isomorphism in (R). For smaller u the isomorphisms extend each other, being determined by the times (α(α^{-1}(C)) = C). So φ_n is defined on 𝔻∖B̄(ρ,ε) for n ≥ n(ε), with values in 𝔻. By Montel and a diagonal choice φ_n → φ locally uniformly on 𝔻. φ is not constant: let K ⊂ 𝔻 be compact with μ_α(K) ≥ ζ/2, K ⊂ C_u. Since β_n^{-1}(φ_n(K)) ⊇ α^{-1}(K), μ_n(φ_n(K)) ≥ ζ/2 − (σ_n+ζ−τ_n). If φ_n → w₀ uniformly on K, then μ({w₀}) ≥ ζ/2, against (M). By Hurwitz φ is injective, with values in 𝔻.

*Step 3 (L2).* **Boundary.** Let ε > 0, T := α^{-1}(𝔻̄∖B(ρ,ε)), compact in (0,ζ); u ≤ u₀(T), K_u ⊂ B(ρ,ε/2), n ≥ n₀(u). If z_k ∈ C_u, z_k → x ∈ ∂𝔻, |x−ρ| ≥ ε, then |φ_n(z_k)| → 1: take z_k = α(t_k), t_k → t along a subsequence, α(t) = x, t ∈ T. φ_n(z_k) = β_n(t_k) → β_n(t). As φ_n: C_u → C' is a homeomorphism and z_k leaves every compact of C_u, β_n(t) ∈ ∂C' ⊂ ∂𝔻 ∪ K_{n,u}. By step 1, β_n(t) ∈ ∂𝔻.
 So φ_n reflects across ∂𝔻∖B̄(ρ,ε). (Only |φ_n| → 1 is known, not yet continuity. So reflect the harmonic function log|φ_n| oddly near x, take a harmonic conjugate in the ball, and get the holomorphic extension of log φ_n. The library lemma `QuantumZipper.CA.exists_reflection_extension` asks for a continuous g and is not enough alone.) Take ℍ for the disk with ρ = ∞ in the source. In B(x,r), x real, r fixed, the reflected map Φ_n is injective and holomorphic into the sphere; since φ_n(z₀) → φ(z₀) ∈ 𝔻 for a fixed z₀ and φ_n is injective, Φ_n omits a fixed neighbourhood of φ(z₀) and of its reflection when r is small against dist(x,z₀): for w near φ(z₀), φ_n^{-1}(w) lies near z₀ by Hurwitz. A Möbius map which sends φ(z₀) to ∞ therefore makes the family Φ_n bounded on B(x,r). By Montel Φ_n → Φ uniformly near x, Φ extending φ; it is injective by Hurwitz, as it is not constant. Hence φ_n → φ uniformly on 𝔻∖B(ρ,ε) for each ε, φ is continuous and injective on 𝔻̄∖{ρ}, and |φ| = 1 on ∂𝔻∖{ρ}.

*Step 4 (L2).* **φ is an automorphism.** After a Möbius map in the target φ(z₀) = 0. Take the source ℍ, z₀ = i, ρ = ∞, m(z) = (z−i)/(z+i). g := φ/m is holomorphic without zeros on ℍ. |g| is bounded, and 1/g also, because φ is injective and so stays away from 0 outside a neighbourhood of i. |g| = 1 on ℝ, continuously. By Phragmén–Lindelöf in the half-plane for bounded functions |g| ≤ 1 and |1/g| ≤ 1. So g is a constant of modulus one.

*Step 5 (node L3).* **Uniform convergence.** For t with |α(t)−ρ| ≥ ε, β_n(t) = φ_n(α(t)) if α(t) ∈ 𝔻, and by density and continuity the same with the extension of φ_n if α(t) ∈ ∂𝔻 (such t are limits of times with α in 𝔻∖B(ρ,ε/2), since μ_α(∂𝔻) = 0). So β_n → φ∘α uniformly on {|α−ρ| ≥ ε}. It remains: if α(t_n) → ρ, then β_n(t_n) → φ(ρ). Suppose β_n(t_n) → w ≠ φ(ρ) on a subsequence. If t_n is in an omitted end, replace it by σ_n or τ_n; still α(t_n) → ρ. By (M') choose t'_n, |t'_n−t_n| < 1/n, β_n(t'_n) ∈ 𝔻, |β_n(t'_n)−β_n(t_n)| < 1/n. By step 3 φ_n converges uniformly near x := φ^{-1}(w) ∈ 𝔻̄∖{ρ}, together with its reflection if x ∈ ∂𝔻. By Hurwitz there are z_n ∈ 𝔻, z_n → x, φ_n(z_n) = β_n(t'_n). So β_n(t'_n) ∈ C', hence α(t'_n) ∈ C_u and φ_n(α(t'_n)) = β_n(t'_n) = φ_n(z_n), α(t'_n) = z_n → x ≠ ρ. But α(t'_n) → ρ. Contradiction. ∎

**Where the hypotheses come from in 26.1** (pathwise, on the coupled sample, along a subsequence):

| Hypothesis | Source |
|---|---|
| path e, positivity | gap of F (the reading of Sections 1 and 2 C5(e)); coordinates in outward order |
| (E) | "suffix minimum < l", 39, l. 235–250; the reading of Sections 25 and 26 Tr |
| α onto, end points, μ_α(∂𝔻) = 0 | 25.1; the reading of Sections 25 and 26 Fl2 |
| e_n = e on [u_n,ζ−u_n] | 24.2 with coupling (the reading of Sections 25 and 26 Tr8) |
| sup over [ζ−u_n,ζ] | `eq:terminal`, node N17 |
| β_n constant outside, σ_n → 0, τ_n → ζ | other beads have total duration o(1): 24.3 |
| (F) | 21.2 in the half. All members of the chain have the same image; it lies in the open bead, which only this bead visits, so the chain stays in [σ_n,τ_n] |
| (B) | bank rule of §22 (running minimum of the right coordinate = visit of the right bank) |
| (R) | equality of records on grid intervals [u,ζ−u] (the reading of Sections 25 and 26 Tr1, the reading of Section 23 T8), and: images of adjacent intervals are closures of their interiors, with disjoint interiors (§18, §19). Then 𝔻∖K_u = 𝔻 ∩ int α([u,ζ−u]), likewise for β_n. "Interior" is that of the closed disk; in the bead chart use the components inside 𝔻 |
| (M), (M') | 24.6 (limit area has no atom, no mass on ∂𝔻); area of a bead has full support and no mass on ∂𝔻 |

**A warning on (R).** The two intervals [0,u] and [ζ−u,ζ] have different grid labels; use any dense set of pairs (u,u') instead of (u,u). Nothing in the proof changes.

**What changes in §26** (for the reading of Sections 25 and 26).
 - The first bound under "Identifying all possible limits" (β_n in a compact set) is dropped. Tr10 keeps only its convergent part: area, length, ends, y/R_n, ζ. The mixed tight/convergent argument disappears.
 - After a subsequence with convergent data: L3 gives β_n → φ∘α. The limit area is φ_*μ_α, the root φ(ρ). The rest of the proof stands as it is, also "Identifying the bank".
 - With v = 1 (part 2) no auxiliary randomness is needed for the chart of the tagged bead.
 - 26.2 is then needed only for the constant sequence ("Measurability from the gap"). L3 contains this case too: take for β_n one fixed second curve with the same records; (F), (B), `eq:terminal` hold for e_n = e. So 26.2 could be replaced by L3.
 - `eq:terminal` must stay, against the reading of Sections 25 and 26's proposal. the reading of Sections 25 and 26's argument for leaving it out uses uniform convergence of β_n, which now comes from L3.
**For the reading of Section 23:** §24 uses neither 23.1 nor P3, P4.

---
## 1. Check, line by line

### Gaps and repairs (line numbers of the part files)

| | Place | Gap | Repair |
|---|---|---|---|
| **G1** | 34, l. 38–51 | That F_* satisfies all hypotheses of 2.1, has the index 1−p/2, and that its labels are the bead labels, is asserted in the running text and cited to §22. | Own node N1. C7 gives regeneration; the index has the short proof given there. |
| G2 | 34, l. 73–86 | 24.1 is an equality of two *infinite* measures. | Say it on {T ∈ J}, J ⊂ (0,∞) compact, for the path on finitely many times and for the path stopped at T. Both sides are then finite. |
| G3 | 34, l. 204–208 | "A finite family of windows, observing each only when the terminal time exceeds its right endpoint" can be read in two ways. | For 0 < u < v: the law of (X, l, T', 1{T'>v}, 1{T'>v}·E'\|[u,v]) converges in total variation. X must be in it, §26 uses its tightness. The family follows (N5b). |
| G4 | 34, l. 295–330 | P° stands on (ω,T), the Poisson formula on the label s; "through T = the beads with label < s" and finiteness of n_w(ye^{−x}) are used silently. | For ds⊗P-almost every (s,ω), s is no jump label, and the prefix consists of the beads of label < s. Finiteness from the total mass of 24.1, or directly from N8: n_w(ye^{−x}) = C·E x₀^{−λ_*} (N12). |
| G5 | 35, l. 39–95 | The proof of `eq:stationlift` through first hits, a time grid and localization is a sketch; the passage v → 0 as well. | Not needed. The right side of `eq:stationlift` is translation invariant by one line of densities (N7), and the bead law is its decomposition at the maximum. For v = 0: the Palm measure is translation invariant, so the formula at almost every v gives it at 0. |
| G6 | 35, l. 160–166 | "Interchanging the two ends" exchanges the banks as well, since z ↦ −1/z does. All triple measures are infinite. | Third point on the full boundary; restrict to total length in a compact interval of (0,∞). There the measures are finite, the scalar c of g satisfies c³ = 1, so c = 1. |
| G7 | 36, l. 118–150 | "Conditional on M = b^{−1}log R + m" is used for every m; a regular conditional law is fixed only for almost every M. | Use the explicit kernel: given M, two independent R^{2,d} paths. Convergence then holds for each fixed m. |
| G8 | 36, l. 60–80, 150–200 | The bias x₀^{−λ_*} is carried through limits in law and "small in probability"; the lateral bounds have the point v on an edge. | The bias has all moments, so it is in L², and smallness in probability passes to the biased law. For the lateral kernel use its explicit form log\|1−e^{−\|ω\|}…\|: bounded for \|Re ω − v\| ≥ 1/2, or ω near the upper side. |
| **G9** | 35, l. 204–227 | The recovery of the field in all disk charts is running text without number, but 24.5, 26.1 and 40 use it. | Node N11, from the reading of Sections 3 to 6 A10, A11. |

Small remark: in 24.6 the chart is centred at the point e^v with v random on [1,2]. So the chart is not a function of the marked bead alone; v is auxiliary, independent of the filling. §26 says this correctly (39, l. 358–365). With v = 1 (part 2) this complication disappears.

### What was verified

**24.1.** With inverse label T_v, E e^{−T_{v−}} = e^{−v}. C^δ through label v has the law of δ^{2−p}C^1(vδ^{−2β}), and 2−p−2β = 0. Survival: E dC^δ_t/dt = δ^{−p}P_{δA(1,1)}(τ > t) ≤ C t^{−p/2}, p/2 < 1, integrable at 0. Second moment ≤ C∬ s^{−p/2}(t−s)^{−p/2}. A deterministic label is almost surely no jump, so inverse times of a grid squeeze C^δ. Reversed increments stay above −δ exactly when the whitened reversed path from δA(1,1) stays in G. δ^{−p}P_u(δA(1,1),·) → h(A(1,1)) f_u in L¹. ∫₀^∞ f_t dt = (2/π)h|y|^{−2p}, numerically too.

**24.2.** e^{−x}·y·U(A(x,y)) at y = Rl, divided by R^{−p}: tends to C x e^{−x} l^{−p}, dominated by C x e^{−x} l^{−p} since U(A(x,y)) ≤ C x y^{−p−1}. The lifetime density given the endpoint z is (πb_p/2) t^{−p−1}|z|^{2p}e^{−|z|²/2t} for *every* z, not only in the limit: the factor h(z) cancels. So the L¹ statement at l. 229 is a mere continuity in |z|. The Green function π^{−1}log|(y^p − conj z^p)/(y^p−z^p)| for ½Δ gives ∫∂_in P_s(y,ξ)ds = 2J_r(y); U/dist → 2j(r), j(r) = (p/π)r^{−p−1}. G is convex (θ < π), so the reflected half-plane kernel dominates.

**24.3.** Mecke with ds dv on {0 < v < s} gives independent Exp(Φ) label durations v and s−v. E°[Y'] = 2n_w(ye^{−x})/Φ. P°(Y' > εR) ≤ C/(εR) = o(R^{1−p}) because p < 2. This is the place where k > 2 is used.

**24.4.** −γ log-singularities, e^{(b−a₀)u}, and, for v > 0, w₀(v) = C e^{b(b−a₀)v}, because the edge Robin function is 2v + const. So w₀ is explicit and positive.

**24.5.** K₀(gz,gw) = K₀(z,w)+f(z)+f(w) and m∘g + Q log|g'| − s f = m, with Q+s = 3γ/2: checked by hand and numerically at k = 0.7, 2.3, 3.6 (error 10^{−15}). Hyperbolic functional: correct (coefficients of e^t, 1, e^{−t} are |1−w|²/4, (1−|w|²)/2, |1+w|²/4).

**24.6.** e^{du−x}du = b^{−1}W^{λ_*−1}e^{−W}x₀^{−λ_*}dW. The mean in the chart z: the coefficient of log|z+e^v| is −(Q+c−γ) = −b, because Q+c = 3γ/2. ε_v averages to zero on semicircles |z| = r ≤ 1, so B_τ−dτ is exactly the radial part. Interpolation exponents: λ_* < q < q' < 1 exist as λ_* < 1; 2q₀b < c makes the exponent (2q₀b)²−2q₀bc negative. The limit measure in the height: ∫F(D+u+m)de^{−dm}dm = E e^{d(D+u)}·∫F(m')de^{−dm'}dm'. x/R → 0, so the disk perimeter is the limit of y/R.

**24.7 to 24.10.** Read. 24.7 is a planar statement and looks right. 24.8 depends on the passages 2411–2600, 17633–17684, 18018–18124, 24765–24906, 25106–25229 of the edition, which I compared in part only. The combination in 24.10 (disk of radius D^{5/4}/C, area charged, contradiction to small duration) is consistent.

---
## 2. The shortest valid way

**What is really used** (read in the text of the user):

| Statement | Used by | Form needed |
|---|---|---|
| F_*, 𝔘, X, Y | 24.1–24.3, 26.1 | absolute continuity of P° with respect to the sample |
| 24.1 | 24.2, `eq:terminal` | full, with time reversal |
| 24.2 | 26.1; the formula for the area at given perimeter (the reading of Sections 25 and 26 Tr16) | one window, T', l, X |
| 24.3 | 24.6, 26.1 | full |
| 24.4 | 24.5, 24.6 | a₀ = d with the point at 0; a₀ = c with the point at v = 1. The rest can be left out |
| 24.5 | 24.6, 26.1, 33.2 / 40 (l. 333), 35.2 / 47 (l. 228), 49 (l. 344) | resampling identity N9b; no "unmarked disk" is needed |
| 24.6 | 26.1 | in law, along R → ∞; chart may be random |
| recovery in disk charts | 24.5, 26.1, 40 | N11 |
| 24.7–24.10 | 26.1 only, tightness | L3 replaces them |

- **Delete 24.7 to 24.10** (part 0). For the 19 items nothing else of them is used.
- **24.4:** drop the first-hit calculation (G5). About 60 lines of the text become 15.
- **24.6 with v = 1 instead of a random v ∈ [1,2].** The marked bead law is translation invariant (N7, N8), so for each fixed v the marked surface has the law of (h_v; v). Nothing in 24.6 uses that v is random; one needs only e^v−1 > 1. The representative of the marked bead with its point at 1 is unique, so the chart e^Hz becomes a *function* of the marked bead. The auxiliary variables in 39, l. 358–365 disappear.
- **24.5, area centre:** in ℍ with the *root* at ∞ the remaining maps are z ↦ az+t. Normalize by: median of Re z under the area = 0, median of Im z = 1. Unique by full support, equivariant, Borel, and continuous under weak convergence to a measure with full support and no mass on the edge or at ∞. All users have a root: 26.1 (centred coordinates), 49:344 (an automorphism which keeps root and area is the identity). This replaces l. 173–199 and the uniform coercivity argument in 39, l. 295–305. the reading of Sections 25 and 26's Tr4 can use it.
- **24.5, statement:** say it on doubly marked disks. ∫F(D;p,q)n(dD) = ∫n(dD)∬ℓ(da)ℓ(db)ℓ(∂)^{−2}F(D;a,b). "Given the unmarked disk" is this identity for F which forgets.
- **Moments:** a = 2d/γ = λ_* < 1 for the disk, so only the first moment of the length is needed (the reading of Sections 3 to 6, 2.1).
- **24.2 with an exact kernel:** since the lifetime density depends only on |z|, the path given (T',z) is a bridge of the killed motion. One needs only (i) U(z)^{−1}P_s(y,z) → limit, dominated, (ii) Scheffé.
- **24.6** cannot be shortened much. The library has the zoom at a typical point only for α = γ and for the area, in law (`theorem1_6`); the statement here includes totals and both ends.

**What the libraries replace** (names as found, not elaborated by me):

| Need | Library |
|---|---|
| Palm formula, length | `QuantumZipper.PalmNorm.palm_formula_norm`; for general functionals the reading of Sections 3 to 6 A12 |
| Gaussian shift | `QuantumZipper.CameronMartin.integral_mul_tiltDensity`, `.abs_measureReal_shift_sub_le` |
| decomposition at last passage, Williams | `QuantumZipper.Williams.map_glued_eq_map_postLast`, `.williamsDriftDecomposition_holds` |
| Scheffé | `IGBlueprint.N81_3Fin.scheffe` (limit density 1) |
| half-plane exit law | `InteractingSLE.IsPlanarBrownian.map_re_exitPoint_H`, `InteractingSLE.poissonKernelH` |
| inverse moments, fractional moments | `LQGMetric.lintegral_qAreaMeasureOn_ball_rpow_lt_top_of_neg` (area); `QuantumZipper.FracMom.lintegral_qBoundaryMeasure_rpow_le`; inverse moments of the *length*: the reading of Sections 3 to 6 A9 |
| Montel, Hurwitz | `QuantumZipper.CA.montel`, `.hurwitz_injOn`, `.hurwitz_eventually_exists_eq` |
| Phragmén–Lindelöf | Mathlib `PhragmenLindelof` |
| total variation | `QuantumZipper.TV.tvDist`, `TV.tvDist_map_le`, `TV.tvDist_bind_le` |

Not found by my searches in the allowed libraries: lateral Ornstein–Uhlenbeck modes, Mecke formula for Poisson chains (the reading of Sections 1 and 2 B1), three-dimensional Bessel tail with drift (the reading of Sections 3 to 6 L5).

**Imaginary Geometry needed by §24.** With part 0: none directly. Through 24.3: independence of the filling and the chain (19.1). Through L3: 21.2 (fibres in the half, points of the open disk only), the bank rule of §22, "interval images are closures of their interiors, with disjoint interiors" (§18, §19).

---
## 3. Node texts

Notation of part 4. Fixed: 2 < k < 4, γ = √k, b = γ/2, Q = 2/γ+b, d = Q−γ, c = (k−2)/γ, p = 4/k ∈ (1,2), λ_* = p−1 = d/b ∈ (0,1), θ = πk/4 = π/p. "diff." = difficulty 1 to 4. Lines are estimates.

### A. Brownian part

**N1. Clock, index, labels** (diff. 2, 500 lines).
*Statement.* (a) (F_*,Z) satisfies `Lev.IsRegen`; its index is β = 1−p/2 ∈ (0,1/2). Let ℓ_* be its local time (the reading of Sections 1 and 2 B6), T_s its inverse. (b) For the half of §22 read outward from the origin, almost surely the area intervals of the beads are the gaps of F_*, and the bead label s of the chain satisfies ℓ_*(A_s) = c₀s for all s, with a constant c₀ > 0. (c) If T ∈ F_*, then −Z^L_T and −Z^R_T are the total lengths of left and right bank of the prefix through T, and both are > 0 for T > 0.
*Proof.* (a) Regeneration: C7. F_* is invariant in law under scaling, so 2.1 gives a stable index β. *Lower bound:* on {max D^i_t < √ε} the probability that F_* meets [t+ε,t+2ε] is ≥ c > 0, by C6 at scale ε for the increments after t: there is a simultaneous record of the new path which goes below −√ε in both coordinates. With C3(c), P(F_* ∩ [1,1+2ε] ≠ ∅) ≥ cε^{p/2}. For a regenerative stable set the left side is ≍ ε^{1−β}. So 1−β ≤ p/2. *Upper bound:* in the formula of N2, E∫e^{−t}dC^δ_t = δ^{2−p−2β}m(∫₀^ζ e^{−δ²u}1{max D_u < 1}du) is bounded in δ ≤ 1, and the m-integral increases as δ ↓ 0 and is positive. So 2−p−2β ≥ 0. (b) Both label processes are inverse local times of the same regenerative set; uniqueness in 2.1, with §22 (gaps = beads) and the area as counted mark. (c) §22; positivity: 0 is no value of the running minimum after time 0.
*Uses:* the reading of Sections 1 and 2 B6, B7, C3(c), C6, C7; §22 (the reading of Sections 21 and 22) for (b), (c).
*Note.* (b), (c) are needed only from N6 on; N2, N3 use (a).

**N2. Occupation measures converge to the clock** (diff. 3, 700 lines).
*Statement.* D^i_t = Z^i_t − min_{[0,t]}Z^i, C^δ(J) = δ^{−p}Leb{t ∈ J : D^L_t < δ, D^R_t < δ}. There is C₀ ∈ (0,∞) such that for each M: sup_{t≤M}|C^δ[0,t] − C₀ℓ_*(t)| → 0 in probability as δ → 0, and sup_{δ≤1}E C^δ[0,M]² < ∞.
*Proof.* Text, l. 100–145: write C^δ as a sum over gaps (F_* is Lebesgue-null); 2.2 gives the intensity m; scaling of m; bounds from C3(c). C^δ through label v has the law of the average (vδ^{−2β})^{−1}·v·(C¹ through vδ^{−2β}); law of large numbers for independent equally distributed label increments with finite mean C₀. Then a finite grid of labels and monotonicity. Second moment: for s < t the event at t implies the event for the path after s; independence; ∬_{s<t<M} s^{−p/2}(t−s)^{−p/2} < ∞.
*Uses:* N1(a), the reading of Sections 1 and 2 B7, C3(c).

**N3. Lemma 24.1** (diff. 3, 600 lines).
*Statement.* E(u) = A(Z_{T−u}−Z_T). There is C₁ ∈ (0,∞): for all 0 < u₁ < … < u_m < a ≤ b' < ∞ and measurable g ≥ 0,
 E∫_{[a,b']} g(T,E(u₁),…,E(u_m),E(T)) dℓ_*(T) = C₁∫_a^{b'}dt∫_{G^{m+1}} g(t,y₁,…,y_m,y) f_{u₁}(y₁)∏P_{u_i−u_{i−1}}(y_{i−1},y_i) P_{t−u_m}(y_m,y) dy₁…dy_m dy.
 In particular ∫g(E(T))d𝔘 = C₁∫g U.
*Proof.* For bounded continuous g with compact support in the times and in G^{m+1}: by N2 (uniform integrability from L²) the left side is C₀^{−1}lim E∫g dC^δ. For fixed t, reversal of Z on [0,t] gives E[…] = δ^{−p}E_{δA(1,1)}[g(t,B_{u₁}−o_δ,…); τ > t], o_δ = δA(1,1). Apply C3(a),(b) at u₁ (convergence in L¹) and dominated convergence; the continuous shift by o_δ → 0. Monotone class. The last formula: C3(d).
*Uses:* N2, the reading of Sections 1 and 2 C2, C3.

**N4. Bounds for U and the law P°** (diff. 1, 300 lines).
*Statement.* (a) c(x∧y)(x+y)^{−p−1} ≤ U(A(x,y)) ≤ C(x∧y)(x+y)^{−p−1}; y^{p+1}U(A(x,y))/x → κ₀ ∈ (0,∞) as y → ∞, locally uniformly in x. (b) 0 < ∫e^{−X}Y d𝔘 < ∞. Let P° be the normalized measure e^{−X}Y𝔘. (c) R^{p−1}P°(Y > R) → C ∈ (0,∞). (d) P°(X ∈ ·, Y/R ∈ · | Y > R) → xe^{−x}dx ⊗ (p−1)l^{−p}1{l>1}dl in total variation.
*Proof.* U(re^{iφ}) = (2/π)r^{−p}sin pφ and sin pφ ≍ φ∧(θ−φ); A is linear, φ and θ−φ are comparable to y/(x+y), x/(x+y). (b) ∬e^{−x}y(x∧y)(x+y)^{−p−1} < ∞: near 0 the integrand is ≤ (x+y)^{1−p}, at infinity xe^{−x}y^{−p}. (c), (d) dominated convergence, C x e^{−x}l^{−p}.
*Uses:* N3 (last formula) for the meaning of (b)–(d) only; the calculus needs nothing.

**N5a. Lemma 24.2, one window** (diff. 3, 900 lines; cut: (i)–(iii), then the rest).
*Statement.* Under P°(·|Y > R): l = Y/R, T' = T/R², E'(u) = E(R²u)/R. For 0 < u < v the law of (X, l, T', 1{T'>v}, 1{T'>v}E'|[u,v]) converges in total variation as R → ∞ to the law of (X, l, ζ, 1{ζ>v}, 1{ζ>v}ε|[u,v]), where X is independent of the rest, with density xe^{−x}; l has density (p−1)l^{−p} on (1,∞); given l, (ε,ζ) is the gap path conditioned to exit at A(0,l) (`coneExc`, C10). The lifetime ζ given l has density (πb_p/2)t^{−p−1}r^{2p}e^{−r²/2t}, r = |A(0,l)|.
*Proof.* Given (x,l) let z = A(x/R,l), ξ = A(0,l). By N3 and scaling (P_{R²t}(Ry,Ry') = R^{−2}P_t(y,y'), and the same for f, U) the lifetime has density f_t(z)/U(z) = (πb_p/2)t^{−p−1}|z|^{2p}e^{−|z|²/2t}. The window has, relative to f_u and the killed motion on [u,v], the density P_{t−v}(y_v,z)/U(z) at lifetime t > v. (i) As z → ξ: P_s(y,z)/dist(z,∂G) → ∂_in P_s(y,ξ) for each s > 0, y ∈ G: C3(e). (ii) U(z)/dist(z,∂G) → 2j(r). (iii) ∫₀^∞∂_in P_s(y,ξ)ds = 2J_r(y): dominated by C_y s^{−2}e^{−c_y/s} and, for large s, by the total Green function near ξ. (iv) The limit density has total mass ∫_v^∞(limit lifetime density)dt, since ∫f_v(y)∂_in P_{t−v}(y,ξ)dy/(2j(r)) equals the limit of f_t(z)/U(z). (v) Scheffé in (y_u-path, t), for fixed (x,l). (vi) Integrate over (x,l) with N4(d). The limit is `coneExc` by C8b(e), C10: after integration over t > v the density at y_v is J_r(y_v)/j(r).
*Caution for (iv):* the exchange of limit and y-integral needs P_s(y,z) ≤ C_s dist(z,∂G) uniformly in y (reflected kernel of the half-plane; G is convex as θ < π).
*Uses:* N3, N4, the reading of Sections 1 and 2 C3(e), C8a, C8b(e), C10.

**N5b. Finite families of windows** (diff. 1, 200 lines).
*Statement.* 0 < u < v₁ < … < v_q. Let w(T') be the largest v_i < T' (none: ∗). The law of (X,l,T',E'|[u,w(T')]) converges in total variation to the corresponding law of (X,l,ζ,ε).
*Proof.* On {v_i < T' ≤ v_{i+1}} it is a function of the variables of N5a with v = v_i. The sum of q+1 total variation errors.
*Uses:* N5a.

**N17. Terminal control, `eq:terminal`** (diff. 2, 250 lines; belongs to §26, printed here because L1 needs it).
*Statement.* For η > 0: lim_{ε↓0}limsup_{R→∞}P°(sup_{(T'−ε)^+≤u≤T'}|E'(u)−A(0,l)| > η | Y > R) = 0.
*Proof (shorter than the text).* By N4(d) let (x,l) be in a compact set, l ≥ 1. By N3 the path read backwards from z = A(x/R,l) has on {backward lifetime > s} the density U(B_s)/U(z) with respect to Brownian motion killed on leaving G. Let B_ϱ = B(ξ,ϱ), ϱ < η small, away from 0 and from the other side; there c₁D ≤ U ≤ c₂D, D = distance to the side of ξ. The backward path ends at 0 ∉ B_ϱ, so it leaves B_ϱ before its end. With σ the exit time of B_ϱ,
 P(σ < ε) = E_z[U(B_σ);σ < ε∧τ]/U(z) ≤ (c₂ϱ/(c₁D(z)))·P_z(σ < ε∧τ_H), τ_H the exit of the half-plane H.
 *Claim:* P_z(σ < ε∧τ_H) ≤ 2(D(z)/√ε)·Ce^{−cϱ²/ε}. Before σ the path must leave the box z₀+[−√ε,√ε]×[0,√ε] (z₀ = foot of z) other than through the side. With coordinates (x,y) in the box, r = √ε, the harmonic function 2y/r + (x²−y²)/r² is ≥ 0 on the bottom and ≥ 1 on the three other sides, so this has probability ≤ 2D(z)/√ε. After that a distance ≥ ϱ/4 must be covered in time ε: Gaussian tail, strong Markov. The product tends to 0 as ε → 0, uniformly in z.
*Uses:* N3, N4. No Bessel process.

### B. The tagged bead

**N6a. Prefix of a chain with exponential tilt** (diff. 2, 350 lines; pure Poisson).
*Statement.* Let Π be a Poisson process on (0,∞)×𝔅 with intensity ds⊗n, x, y: 𝔅 → (0,∞) measurable, Φ := n(1−e^{−x}) ∈ (0,∞). For measurable F ≥ 0 of (prefix before, bead, prefix after),
 ∫₀^∞ds E[e^{−Σ_{label<s}x}Σ_{(v,B)∈Π,v<s}F(Π|_{(0,v)},B,Π|_{(v,s)}−v)] = ∫n(dB)e^{−x(B)}∫₀^∞∫₀^∞da da' e^{−Φ(a+a')}E^x[F(Π^x|_{(0,a)},B,Π'^x|_{(0,a')})],
 Π^x, Π'^x independent Poisson with intensity ds⊗e^{−x}n.
*Proof.* Mecke, exponential change of intensity, s = v+a'.
*Uses:* the reading of Sections 1 and 2 B1 (Mecke, tilt).

**N6b. Lemma 24.3** (diff. 2, 300 lines).
*Statement.* Let (ω,T) have law P° and z be a point from qLen on the right bank of the prefix, normalized. Let B be the bead with z, x, y its bank lengths. (a) The law of (B,z) is Φ₁^{−1}e^{−x}n_w(dB)qLen_{B,right}(dz), Φ₁ = n_w(ye^{−x}) ∈ (0,∞). (b) (B,z) is independent of the two chains before and after B; these are independent Poisson prefixes of intensity e^{−x}n_w with Exp(Φ) label length. (c) Y' = Y−y has finite mean; the other beads have total area < ∞. (d) ‖P°(·|y > R) − P°(·|Y > R)‖ → 0. (e) R^{−2}(area of the other beads) → 0 and R^{−1}(both lengths of the other beads) → 0 in probability, under P°(·|y > R) and under P°(·|Y > R). (f) Given B as a surface with z, the filling of B before its area clock has its law from 19.1.
*Proof.* (a), (b): N1(b), (c) and N6a with weights e^{−X}Y = Σ over beads of ye^{−X}. Φ₁ < ∞ by N4(b). (c) E Y' = 2Φ₁/Φ. The tilted chains have intensity ≤ n_w, areas of a prefix of finite label length are summable. (d) {y > R} ⊂ {Y > R}, and P°(y > R) ≥ P°(Y > (1+ε)R)−P°(Y' > εR), P°(Y' > εR) ≤ C/(εR) = o(R^{1−p}). (e) Under P°(·|y > R) by independence, then (d). (f) 19.1: chain and fillings independent; the weights use only the chain.
*Uses:* N1, N4, N6a, 19.1.

### C. Beads with a boundary point

**N7. The lifted bead measure** (diff. 2, 450 lines; gaussian paths only).
*Statement.* a > 0. On C(ℝ,ℝ) let Λ_a be the image of a^{−1}e^{−au}du ⊗ law(B two-sided, variance 2) under (u,B) ↦ u+B_t−a|t|. (a) On [−T,T], Λ_a has, with respect to (Lebesgue for X_0)⊗(two-sided Brownian motion of variance 2), the density a^{−1}exp(−(a/2)(X_{−T}+X_T)−a²T/2). (b) Λ_a is invariant under all shifts of ℝ. (c) Let n_a be the bead measure in the maximum chart (the reading of Sections 3 to 6 B2: maximum m with ae^{−am}dm, two independent R^{2,a} downwards). Then Λ_a = ∫n_a(dX)∫_ℝdt δ_{X(·+t)}.
*Proof.* (a) Cameron–Martin on both sides: exp(−(a/2)(X_{±T}−X_0)−a²T/4) each. (b) The reference measure is shift invariant, and the density for the window [−T+s,T+s] agrees after marginalization: for the window [t₁,t₂] ∋ 0 the density is a^{−1}exp(−(a/2)(X_{t₁}+X_{t₂})−a²(t₂−t₁)/4), depending only on the window. (c) Λ_a on {argmax ∈ [0,1)}: by (b) and the reading of Sections 3 to 6 L3 or Williams (`QuantumZipper.Williams.williamsDriftDecomposition_holds`): under Λ_a given the maximum, the two sides from the argmax are R^{2,a}, independent. The constant: Λ_a(argmax ∈ [0,1), max ∈ dm) = ae^{−am}dm, checked by the occupation density at one level (at level u: 2∫_u^∞ae^{−am}a^{−1}(1−e^{−a(m−u)})dm = a^{−1}e^{−au}).
*Uses:* the reading of Sections 3 to 6 L1–L3, B2.

**N8. Lemma 24.4** (diff. 3, 700 lines).
*Statement.* 𝔰𝔱 = ℝ×(0,π); n_{(a)} := `beadMeasure γ a`, radial part n_a of N7(c), lateral part independent; a ∈ {c,d}; μ-lower = qLen on ℝ×{0}. (a) For measurable F ≥ 0 on fields modulo horizontal translation with a marked lower point:
 ∫n_{(a)}(dh)∫qLen_low(h,dx)F(h(·+x)) = C∫_ℝe^{(b−a)u}du E F(G−a|Re·|+bK(·,0)+u).
 (b) For v > 0 put h_v := G−a|Re·|+bK(·,v)+u. There is C' independent of v with: left side of (a) = C'e^{b(b−a)v}∫_ℝe^{(b−a)u}du E F(h_v(·+v)). So for *each fixed* v the marked surface has, up to a constant, the law of (h_v; v).
 (c) In (a) and (b) lengths and areas of h are finite on bounded sets, both bank lengths and the total area are finite, without atoms, of full support.
*Needed cases:* (a) for a = d; (b) for a = c, v = 1.
*Proof.* By N7(c), ∫n(dh)∫qLen(dx)F(h(·+x)) = ∫(Λ_a⊗lateral)(dh)∫_{[v,v+1)}qLen(h,dx)F(h(·+x)) for every v, by Tonelli and stationarity of the lateral field. the reading of Sections 3 to 6 A12 with pin on Re = 0: insertion bK(·,x), factor e^{bu}e^{−ba|x|}e^{b²R(x)/2}, R(x) = 2|x|+const. So the left side is ∫_v^{v+1}H(x)w(x)dx with H(x) = E∫e^{(b−a)u}F(h_x seen from x)du. It is the same for every v, hence H(x)w(x) is constant for almost every x; continuity in x for F bounded, continuous in finitely many tests and with compact support in u gives every x, also x = 0. Monotone class. (c) From the bead law, and the reading of Sections 3 to 6 L6 at the insertion γ < Q.
*Uses:* N7, the reading of Sections 3 to 6 A5, A12, L6.

**N9a. Cyclic symmetry of three points** (diff. 3, 700 lines).
*Statement.* M₃ := ∫n_{(d)}(dh)∫qLen(∂,dx)δ_{(h; 0,∞,x)} on the full boundary, on triples of a surface with three boundary points. M₃ is invariant under all permutations of the three points.
*Proof.* Lower bank: N8(a) in ℍ is the field G₀+m+u, e^{su}du, at (0,∞,1), m = −γlog|z|−γlog|z−1|+2sL, s = b−d. For g(z) = 1/(1−z): G₀∘g = Ĝ+V, V its unit-semicircle average, Ĝ of the law of G₀, Cov(V,Ĝ(z)) = f(z)−(average of f), f = −log|g'|+2L∘g−2L. Gaussian shift: E∫e^{su}F(Ĝ+V+m∘g+Q log|g'|+u)du = E∫e^{su}e^{−sV}F(Ĝ+…+u)du = C∫e^{su}E F(Ĝ−sf+m∘g+Q log|g'|+u)du, and m∘g+Q log|g'|−sf = m+const. So g_*M = CM on triples of this orientation. On {total length ∈ [1,2]} the measure is finite and the length is invariant: C³ = 1. Upper bank: reflection z ↦ −z̄. Exchange of the first two points: z ↦ −1/z reverses the strip and exchanges the banks; n_{(d)} and the full boundary measure are invariant. The two generate S₃.
*Uses:* N8, the reading of Sections 3 to 6 A4, A12; `CameronMartin.integral_mul_tiltDensity`.
*Note.* n_{(d)}{length ∈ [1,2]} < ∞ from the reading of Sections 3 to 6 (disk by length) since λ_* < 1.

**N9b. Proposition 24.5, resampling** (diff. 2, 300 lines).
*Statement.* For measurable F ≥ 0 on surfaces with two ordered boundary points: ∫F(D;p,q)n_{(d)}(dD) = ∫n_{(d)}(dD)∬qLen(da)qLen(db)|∂D|^{−2}F(D;a,b). The same for `diskAt γ 2 l`, every l > 0.
*Proof.* Apply N9a to F(D;p,q)/|∂D| for the exchange (q ↔ x), then (p ↔ x). For l: disintegrate, almost every l; both sides are compatible with the scaling that defines `diskAt`, so every l.
*Uses:* N9a, the reading of Sections 3 to 6 (disks by length).

**N10. Median chart of a rooted disk** (diff. 1, 300 lines).
*Statement.* 𝔐 = finite nonzero measures m on ℍ̄∪{∞} with full support, m(ℝ∪{∞}) = 0 and m(lines Re = c) = m(lines Im = c) = 0. There is exactly one map g_m(z) = az+t, a > 0, t ∈ ℝ, such that (g_m)_*m gives half its mass to {Re < 0} and half to {Im < 1}. g_{(g)_*m} = g_m∘g^{−1} for g in the group. If m_n → m weakly on the compact half-plane, m ∈ 𝔐 and m_n finite measures in 𝔐, then g_{m_n} → g_m.
*Proof.* Distribution functions of Re and Im are continuous and strictly increasing. Weak convergence gives convergence of medians, ∞ and ℝ being null for m.
*Uses:* nothing. For quantum areas: the reading of Sections 3 to 6 A5, A8.
*Remark.* If no-mass-on-lines is not wanted, use the smallest median; uniqueness holds by full support.

**N11. The field from the area, in all charts** (diff. 2, 250 lines).
*Statement.* For the field classes 𝓕 = {G+continuous on an open V ⊂ ℍ, also after a conformal map independent of G}: there is a Borel map Rec with, almost surely for *all* automorphisms g of ℍ (or 𝔻): Rec((g^{−1})_*qArea h) = h∘g+Q log|g'|. Consequence: if h₁, h₂ are two such samples and almost surely there is an automorphism g (possibly random) with qArea h₂ = (g^{−1})_*qArea h₁, then h₂ = h₁∘g+Q log|g'| almost surely.
*Proof.* the reading of Sections 3 to 6 A10 (one chart), A4 (area rule for all maps), A11 with Γ = Aut(ℍ), a second countable locally compact group.
*Uses:* the reading of Sections 3 to 6 A4, A10, A11.

### D. The disk limit

**N12. Sampling form of the tagged law** (diff. 2, 600 lines; cut: formula, inverse moments).
*Statement.* v := 1 (fixed, see part 2). G free on the strip pinned at Re = 0, h₀ = G−c|Re·|+bK(·,v), x₀ = qLen of the upper edge, y₀ of the lower edge. (a) E x₀^{−q} < ∞ for all q > 0; x₀, y₀ < ∞ almost surely. (b) Let P' be the law of G biased by x₀^{−λ_*}, W independent with density w^{λ_*−1}e^{−w}/Γ(λ_*), u := b^{−1}log(W/x₀). Then h₀+u with the marked point v on the lower edge, as a surface, has the law of N6b(a). In particular (x,y) = (W,Wy₀/x₀).
*Proof.* (b) N8(b) with a = c: density e^{(b−c)u}e^{−e^{bu}x₀}du, b−c = d; substitute W = e^{bu}x₀. (a) x₀ ≥ e^{inf over the unit interval of radial and smooth terms}·(lateral length of one unit interval); Gaussian infimum has exponential moments, the reading of Sections 3 to 6 A9(b) for the lateral length. Finiteness: drift −c < 0 at the ends, the reading of Sections 3 to 6 L6 at v.
*Uses:* N6b, N8, the reading of Sections 3 to 6 A9, L6.

**N13. Length far from the tag** (diff. 3, 500 lines).
*Statement.* y_out := length of the lower edge outside the image of {|z| < 1}, z = e^ω−e^v, for the field h₀+u of N12. There is q ∈ (λ_*,1) with E y_out^q < ∞.
*Proof.* Text, l. 62–100. In the unit band j, on the part away from v, bK(·,v) is bounded uniformly in j (radial covariance; lateral kernel log-explicit, away from its singularity). (i) For q' < 1: lower contribution/W ≤ (lower length/upper length of the same band) ≤ C·(ratio of lateral lengths)·exp(2b·osc of the radial motion): moments of order q' uniformly bounded, by Hölder and the reading of Sections 3 to 6 A6, A9. (ii) For small q₀, 2q₀ < 1, 2q₀b < c: E(contribution)^{q₀} ≤ Ce^{−c'|j|} by Cauchy–Schwarz against (W/x₀)^{2q₀}. (iii) Interpolate q₀ < q < q', sum with (Σa_j)^q ≤ Σa_j^q. Everything under the bias x₀^{−λ_*}, by one more Hölder.
*Uses:* N12, the reading of Sections 3 to 6 A6, A9.

**N14. The field near the tag** (diff. 4, 1,000 lines; cut: (a), then (b)).
*Statement.* In the coordinate z, |z| < 1, z = e^{−τ+iϑ}, the field h₀+u with coordinate correction is D+u+B_τ−dτ+𝒴(τ,ϑ)+ε_v(z). (a) B is a Brownian motion of variance 2 from 0, independent of (D,x₀,y_out,𝒴,W), also under the bias; D has all exponential moments; 𝒴 is the lateral field of ℍ in |z| < 1; ε_v(z) = −b log|1+e^{−v}z|. (b) Let M, H be maximum and argmax of B_τ−dτ. M has density de^{−dM}, and given M = m' the paths (M−(B−d·)_{H+τ})_{τ≥0} and (M−(B−d·)_{H−τ})_{0≤τ≤H} are independent, the first R^{2,d}, the second R^{2,d} stopped at its last visit to m'. (c) For M = b^{−1}log R+m, m fixed, in the coordinate z' = e^Hz, field minus b^{−1}log R: as R → ∞, for each r₀ > 1 the law of (field tested on {1/r₀ < |z'| < r₀}, area and length there, D+u) converges to that of (disk field of drift d in the maximum chart with maximum D+u+m, its measures, D+u), where in the limit (D+u) is independent of the radial shape and of the lateral field.
*Proof.* (a) Pin the free field on |z| = 1 first; the original pin |z+e^v| = 1 lies in |z| ≥ e^v−1 > 1, so the exterior is independent of B. Mean: Neumann kernel of ℍ. (b) the reading of Sections 3 to 6 L2, L3 (Williams). (c) Lateral modes: each is an Ornstein–Uhlenbeck process with rate n; replace the initial values at τ = 0 by an independent stationary list with the same innovations; the difference is ≤ Σe^{−nτ}(|a_n|+|a'_n|) → 0 uniformly on τ ≥ H−log r₀, as H → ∞. The bias depends on the exterior only and is in L². Given (B, exterior) the replaced field, shifted to H, is stationary. ε_v → 0 there. Weyl rule for the measures.
*Uses:* N12, the reading of Sections 3 to 6 A2, A12 (kernel), L1–L3; lateral modes from the reading of Sections 3 to 6 (section 6).

**N15. No mass is lost** (diff. 3, 800 lines).
*Statement.* Setting of N14(c). As finite measures on the compact half-plane ℍ̄∪{∞}, with totals, R^{−2}area and R^{−1}length converge in law, jointly with D+u, to those of the disk of drift d with maximum D+u+m; the two old ends, −e^{v+H} and ∞, both tend to ∞. Moreover for each q ∈ (λ_*,1): sup_{M}E[(length in |z| < 1 / e^{bM})^q] < ∞ under the biased law, for the kernel given M.
*Proof.* Outside |z| < 1 the area and length are fixed finite variables, divided by R², R. In bands at distance j from H on either side: field ≤ M−(R^{2,d} at j)+lateral+const, so E(band length/e^{bM})^{q₁} ≤ Ce^{−cj} with q₁ < 1 for the small-order sum and for the order q by the reading of Sections 3 to 6 L5 and A6; the area the same with order q₁/2 and factor 2. Drop the stopping of the backward path for an upper bound. The unbiased law suffices for "small in probability"; for the q-moment use Hölder with the exponential moments of D, moments of W and inverse moments of x₀. Weak convergence on every band and tight remainders give the claim.
*Uses:* N14, the reading of Sections 3 to 6 A6, L5.

**N16. Proposition 24.6** (diff. 3, 500 lines).
*Statement.* Let (B,z) have the law of N6b(a) conditioned on y > R, and v = 1, G, u as in N12. In the coordinate z' (tag at 0) the law of (R^{−2}qArea, R^{−1}qLen, y/R, old ends) on (finite measures on ℍ̄∪{∞})²×(0,∞)×(ℍ̄∪{∞})² converges weakly to the law of (qArea h, qLen h, qLen h(ℝ), ∞, ∞), where h has the law n_{(d)}(·| perimeter > 1) in the maximum chart. In the limit the perimeter has density (p−1)l^{−p} on (1,∞), and given the perimeter l the field is `diskAt γ 2 l` with two marks independent from normalized length (N9b).
*Proof.* M has density de^{−dM} independent of the rest: R^{λ_*}P(…; y > R) = ∫_{−b^{−1}log R}^∞de^{−dm}P(…; y > R | M = b^{−1}log R+m)dm. For m → −∞: {y > R} ⊂ {y_out > R/2}∪{inner length > R/2}; the first has probability O(R^{−q}) = o(R^{−λ_*}) by N13; the second given m is ≤ Ce^{bqm}, bq > d, by N15. For m → ∞ e^{−dm} dominates. For fixed m: N15, and P(limit perimeter = 1) = 0 for almost every m. The limit ∫de^{−dm}E[g(disk of maximum D+u+m)1{per > 1}]dm = E[e^{d(D+u)}]∫de^{−dm'}g(…)1{per > 1}dm'; the constant is finite, by the moments in N12, N14. Divide by the case g = 1. Perimeter law: n_{(d)}(per > l) = Cl^{−λ_*}.
*Uses:* N9b, N12, N13, N15.

### E. In place of 24.7 to 24.10

**L1. An interior point is not visited near the ends** (diff. 2, 350 lines). *Statement:* the claim in step 1 of part 0, under the hypotheses on e, e_n, (E), (F), (B). *Uses:* nothing (link relation of `SfcTree.lean`; closed under limits: `isClosed_treeRel`).

**L2. The conformal part** (diff. 3, 800 lines; cut: limit and injectivity; boundary; automorphism). *Statement:* let ρ ∈ ∂𝔻, U_n ⊂ 𝔻 domains containing 𝔻∖B̄(ρ,ε_n), ε_n → 0, φ_n: U_n → 𝔻 injective and holomorphic. Suppose (i) no locally uniform limit of a subsequence is constant; (ii) for every ε there is n(ε) so that for n ≥ n(ε): z_k ∈ U_n, z_k → x ∈ ∂𝔻, |x−ρ| ≥ ε implies |φ_n(z_k)| → 1. Then along a subsequence φ_n → φ uniformly on 𝔻∖B(ρ,ε) for each ε, φ a Möbius automorphism of 𝔻; the reflected maps converge near each x ∈ ∂𝔻∖{ρ}. *Proof:* steps 2 to 4. *Uses:* Montel, Hurwitz (names in part 2), Mathlib `PhragmenLindelof`, `InteractingSLE.exists_eqOn_mul_diskMobius_of_isConformalBijection`.

**L3. Uniform convergence of the curves** (diff. 3, 350 lines). *Statement:* the theorem of part 0. *Proof:* (i) of L2 by (M), (ii) by L1; then step 5. *Uses:* L1, L2.

**Fallback.** If L1 to L3 should fail: 24.7 (planar caps, 900 lines), 24.8 (two rays of two disk fields which agree in a cap agree until they leave it; from IG for ordinary disk fields with force points at −1, 1, simultaneously for a countable dense set of starting points; 2,500 lines and the bridges named in our own notes on the library), 24.9 (interval images inside a cap are functions of the field there; 800), 24.10 (tightness; 900, with 23.1 and 24.6). I give no node texts for them.

### Sum and order

| Group | Nodes | Lines |
|---|---|---:|
| A | N1, N2, N3, N4, N5a, N5b, N17 | 3,450 |
| B | N6a, N6b | 650 |
| C | N7, N8, N9a, N9b, N10, N11 | 2,700 |
| D | N12 to N16 | 3,400 |
| E | L1, L2, L3 | 1,500 |
| **Sum** | **23** | **11,700** |

Order: N4 (calculus), N6a, N7, N10, L1, L2, L3 at once. Then N1–N3, N8. Then N5a, N17, N9a, N12. Then N5b, N6b, N9b, N13, N14. Last N15, N16. Long chain: the reading of Sections 1 and 2 C2 – C3 – N2 – N3 – N5a; and the reading of Sections 3 to 6 A12 – N8 – N12 – N14 – N15 – N16.

What each node needs from Imaginary Geometry: N1(b),(c) and N6b(f) only through §§19, 22; all others nothing.

---
## 4. Words

**Proposed definitions** (existing words of `lean/MoT` first).

1. `Lev.simMin` = F_*: {t ≥ 0 : Z^i_t = min_{[0,t]}Z^i for i = L,R}. ℓ_*: the local time of the reading of Sections 1 and 2 B6 for it, normalized there; no other normalization is used.
2. `recordPot` = 𝔘: the measure P(dω)dℓ_*(ω,dT) on Ω×(0,∞); σ-finite. X := −Z^L_T, Y := −Z^R_T, E(u) := `whiten`(Z_{T−u}−Z_T), 0 ≤ u ≤ T.
3. `tagLaw` = P°: normalized e^{−X}Y𝔘. Always "under P° given Y > R" and "under P° given y > R" as conditional measures (`ProbabilityTheory.cond`).
4. Scaled variables with R in the name: l_R, T'_R, E'_R.
5. **Tagged bead**: a bead with one point on its *right* bank = lower edge of the strip = positive ray. The filling is not part of the word.
6. Bead measures: n_w = `beadMeasure γ c` (a bead of the thin wedge w = 2−k/2), n_{k−2} = `diskField γ 2` (drift d; `diskField γ W` with W = 2). The text's index k−2 is the thin weight of the chain, W = 2 the weight of the disk. Use only the drift or `diskField` in Lean.
7. **Maximum chart**: argmax of the radial part at Re = 0 (`hat`); in ℍ on |z| = 1. "Chart fixed by the radial maximum" in 24.6 means this one.
8. **Rooted disk**: field on ℍ modulo z ↦ az+t, root ∞. **Doubly marked disk**: modulo z ↦ az, marks 0, ∞. "Intrinsic unmarked disk" is not needed.
9. **Convergence of surfaces** in 24.6 and 26.1: weak convergence of the laws of (area, length) on finite measures on the compact space ℍ̄∪{∞} (`OnePoint` of the closed half-plane, or 𝔻̄ by a fixed Möbius map), *in a specified chart*. No topology on surfaces.
10. `medianChart` (N10).
11. **Link** and **chain of links on [σ,τ]**: `treeRel` restricted to the interval; the number of links is part of the statement.

**Words the text changes silently.**

| Word | Meanings |
|---|---|
| h | harmonic function r^p sin pφ in 24.1, 24.2; a field everywhere else |
| G | the sector (24.1, 24.2); a Gaussian field (24.4 on) |
| b | γ/2 here; end of a gap in §§2, 25; b' in §26 |
| Y | length of a bank (24.1–24.3); lateral field elsewhere (𝒴 in 24.6) |
| R | the scale of conditioning; R^{2,d} the Bessel-type motion; R(v) the Robin function; colour "right" |
| W | gamma variable in 24.6; weight elsewhere |
| D | D^i height over the minimum; D the constant in 24.6; distance to a side in `eq:terminal`; a disk |
| H | argmax in 24.6; imaginary field elsewhere |
| A | whitening map; quantum area; a cumulative area A_s |
| d | drift Q−γ; dimension elsewhere |
| p | 4/k; exponent in other sections; p_t a kernel |
| s | b−d in 24.5; a label in 24.3; a time |
| u | time in 24.1–24.2; additive constant in 24.4–24.6 |
| T' | scaled time of the record; elsewhere a second time |
| E | the reversed path; expectation is 𝔼 |
| prefix order | 24.3 reads the prefix from the origin, 26.1 from the record; colours are exchanged by 𝔰(x,y) = (y,x). So the *right* bank with length Y becomes the *left* jump |
| "independent of the remaining chains" | of the two chains as surfaces with their label lengths, not of their times in Z |
| "in the tagged bead has its usual law" | before the area clock is put on the filling |
