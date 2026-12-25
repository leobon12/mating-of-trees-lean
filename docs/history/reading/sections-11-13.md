# Sections 11 to 13

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

**Verdict**
1. **True?** Yes. All 14 numbered statements (11.1 to 13.4) are true as written, for all k = γ² in (0,4) and all weights in their ranges. I re-derived each one.
2. **Errors:** none. Nothing here lacks a repair.
3. **Gaps:** 14 small ones (point 1). Each is a sentence which is too short or a hypothesis not named; each has a repair below.
4. **New, 11.5 and 11.6:** the limit needs no convergence of domains, no weak limits and no common subsequence. The stopped slit is an initial piece of the *same* full curve, and the two charts differ by a univalent map on a disk whose radius tends to infinity.
5. **New, Section 13:** can be done in one half-plane wedge with the chordal fan. No cone, no whole-plane ray, no reversal, no 9.1. The only input from imaginary geometry for the laws is `n5_3`.
6. **New, critical weight:** 11.7 and 11.8 can be left out. The case w = k/2 follows after 13.3 by letting sectors decrease. One line of 11.7 (size of the forward hull) is used in Section 15 and stays as a small node.
7. **Libraries:** 11.1 for the half-plane is close to `D3Plus.d3PlusIN2RichStmt_holds`; 11.2 rests on `theorem1_3_proved`. The case w = 2 of 11.6 is `theorem1_8_proved`. The rest is not there.
8. **Must be proved by us:** local removability (12.1). The zipper library has it only for homeomorphisms of the whole plane and compact sets.
9. **Size (short way):** 30 nodes, about 15,500 lines. Four of them (about 1,800 lines) are only for later sections. The text's way is about 3,000 lines longer and depends on Sections 8 and 9.
10. **Hardest nodes:** 11-S, 11-M, 12-R3, 13-F, 13-A. These lines are guesses from the length of the proofs; nothing was compiled.

*How this was read:* own reading first, then the lines of `paper/whole-check.md` on these sections. That file finds no error either. It does not contain the three shortcuts.
*Status:* the shortcuts are checked by me on paper only. The library names were looked up and their statements read in part; whether each fits word for word was not tested in Lean. A second reader should check 11-J, 13-U and 13-K before the text's way is dropped.

Letters: k = γ², Q = 2/γ+γ/2, χ = 2/γ−γ/2, λ = π/γ, W_w = wedge of weight w, SLE_k(l;r) = chord from 0 to ∞ with weights l (left), r (right) = `adjLaw k l r`. ν = length. "Unit left chart" = the chart (ℍ;0,∞) with ν([−1,0]) = 1; "unit right chart" with ν([0,1]) = 1. The insertion θ gives weight k+2−γθ.

---

## 1. Line by line: what holds, gaps and repairs

### 11.1 (`l:zoom`): true
* **G1. Triviality of the germ is too short.** "Hence a germ event is invariant under these shifts" needs an order of limits and versions. *Repair:* let H_r be the closed span, in the Gaussian Hilbert space, of the pairings read in the half-disk of radius r. Then ∩H_r = {0}, because a smooth function can be made zero near the point at arbitrarily small energy. For ξ in the space, E[e^{iξ} | σ(H_r)] = exp(i P_rξ − ½‖ξ−P_rξ‖²) → e^{−½‖ξ‖²}, a constant. These ξ span a dense set, so the germ is trivial. This also does finite products.
* **G2. Order of limits.** First b → ∞ with the observing radius r fixed, then r → 0. The text says this in the last lines only. It must be in the statement of the node (for all R, δ there is r, then b₀).
* **G3. Random b.** 11.4 uses b_N uniform on [N,2N]. A limit in total variation for deterministic b gives it by averaging. One line; it is not in the text.
* **G4. Used later in a stronger form.** 23-clock uses it for a whole-plane point (variance rate 1, drift Q−γ), 45-stationary also for area as the gauge. The statement speaks only of the half-plane and of length. *Repair:* node 11-Zb.

### Text after 11.1 (germ of the forced chord): true
* It is used in later sections, not in 11.4 (there the curve is independent of the field and the law of the scaled curve is exact). Uniqueness of the driver law is `n2_1`.

### 11.2 (`l:matchfinite`): true
* The passage through rational t < T is right: Z_t lies left of the launch, so the extra log is smooth on a neighbourhood of the slit.
* **G5.** "Bounded-drift Girsanov, union in n" needs: for every fixed rational t, on {T > t} the gap has a positive minimum on [0,t]. This holds by continuity. State the result for fixed rational t; only countably many events are used.

### 11.3 (`l:pairzoom`): true
* The bump gives a density for the second root *on data outside the bump*. This is the right way to avoid a conditioning on an exact length.
* **G6.** "Including at a field-selected translate by Lemma 3.1" is more than is needed. In the Campbell measure the point u is deterministic after Fubini. Only covariance under each fixed translation is needed, and then absolute continuity. The scaling by the field-dependent ε does need the simultaneous form (all dilations at once).
* **G7.** Weights: insertion α = (k+2−w)/γ at x gives w; insertion γ at y gives 2. Both are below Q: α < Q exactly when w > k/2. Correct.

### 11.4 (`l:zipterminal`): true
* From 9.1 it uses only the elementary bound (eq:uniform): the total variation distance of (Z,U) and (Z,U+C), U uniform on [N,2N] and independent of (Z,C), is at most E min(1,|C|/N). So the dependence on 9.1 in MAP is not real. Node 11-U.

### 11.5 (`l:join`) and 11.6 (`p:peelstrict`): true
* **G8.** In 11.6 the three zooms have two separate limits (pair and terminal). The common subsequence is legitimate: two tight marginals. It needs Polish spaces for fields and Prokhorov's theorem. All this disappears in the short way (point 2).
* **G9.** 11.5 uses "Jordan boundary correspondence" for a finite slit, whose complement is not a Jordan domain. For the left bank it is right (one side of a simple arc). In the short way one applies Carathéodory only to Jordan domains.
* The mirror version (weights 2, w from left to right, force on the right) is used in 13.1. State both.

### 11.7 (`l:criticalcurve`): true
* I checked ξ = k−6−ρ, c_* = 4+ρ−k ≥ 2−k/2 > 0, the tails O(1/R), and the convergence of the triple (F,v,p). It is long (about 1,300 lines) and used only by 11.8. Later: 20-incoming cites only the bound for the forward hull.

### 11.8 (`c:peel`): true
* **G10.** "The continuity after eq:Rdecay" must be stated for the field together with the lengths through the root, as the drift d decreases to 0. Section 6 has it as text, not as a statement. 13-K needs it as well (field in the unit left chart).

### 12, geometry of the chord: true
* Right side has one component if r ≥ k/2−2, else infinitely many, with contacts accumulating at 0 and ∞. The recurrence for k < 4 must be put together from the Jacobi process or from `n6_2` (contacts immediately) with `n3_2` (reversal).
* Not said in the text: the components of one side have a last and a first point on the chord and *two* distinct marks. This is `n4_5` (`Pocket`).

### 12.1 (`l:remove`): true
* **G11. The definition and the statement differ.** "Locally removable" is defined with homeomorphisms; the lemma proves more (continuous on the patch; holomorphic and injective off the trace). 12.2 needs only homeomorphisms; 16.2 needs the stronger form.
* **G12.** "The mean value inequality bounds the squared diameters by areas" is for conformal F and for TF, which is injective off the trace. Say that TF is injective on the *collar*, which lies off the trace.
* The Baire step is right: the bad set is relatively closed in an open set, hence locally compact.

### Text after 12.1: true
* Zero area of the curve and zero length of an independent null set: Fubini, with the curve independent of the field in one deterministic chart. The text's remark on normalizing dilations is needed: draw the curve before normalizing; its law is invariant.

### 12.2 (`l:compare`): true, purely deterministic
* **G13. Hypotheses hidden in the text before it.** For Lean list them (word "Weldable", point 4): (a) both chords have zero area; (b) only the *first* is removable; (c) area recovers the field in every dilation; (d) contacts null for both measures; (e) totals all infinite, or all finite and positive; (f) banks of a component are the restrictions of the arc measures.
* The set of contact coordinates is the same in both configurations because it is the complement of the known open intervals. Correct.

### 13, fan and 13.1 (`p:element`): true
* I checked all weights, also through contacts. Independence of the three pieces: A ⟂ (B,C) and (A,B) ⟂ C give it. Correct.
* 13.1(1) for w = k/2 uses 11.8. So does 13.1(2) when u or 2−u equals k/2.
* **G14. The word "law P_w" changes silently:** a law of *one* marked disk for w ≥ k/2, of an *ordered chain* of marked disks for w < k/2. Repair: every wedge is a chain, thick means one bead (already so in the draft of the surfaces).

### 13.2 (`l:grid`), 13.3 (`t:aux`), 13.4 (`c:inverse`): true
* 13.2: cyclic weights (T−d−2; d−2) and 2π(χ+A) = Tλ are right. The rounding needs 2j+2 ≤ T−2; this follows from d < T−2 and T even.
* 13.3: T > a+b+8 is more than enough.
* 13.4, thin case: the ambient beads are the components of O_L ∪ O_R. Correct, because inside one Jordan disk the two outer arcs meet only at the ends.

### Ranges and limits
| Range | Result |
|---|---|
| k in (0,2), (2,8/3), (8/3,4) | nothing in these sections changes at 2 or 8/3; only k < 4 is used |
| K = 16/k ≥ 8 (k ≤ 2) | no use of K here |
| w > k/2 | 11.1 to 11.6 |
| w = k/2 | text: 11.7, 11.8; short way: 13-K |
| 0 < w < k/2 | 13.1 defines P_w; that P_w is the Poisson chain W_w is **not** proved here, but in Section 21 |
| k → 4 | critical weight 2 and drift 0 at weight 2. k = 4 is excluded and must stay excluded |

---

## 2. The shortest valid way

### (A) 11.5 and 11.6 without convergence of domains
In the zoomed terminal picture put η' = η/ε₀, the *whole* curve. It is independent of the field with the same law as η, for every N. The slit is η'[0,t_N] with t_N = T/ε₀² → ∞. So only this is left: h and η' fixed, and t → ∞.

Let F be the conformal map from ℍ to the left domain of η', and F_t the one from ℍ to ℍ∖η'[0,t] at the left access. Both fix 0, −1, ∞ and map the negative ray onto itself. Put ψ_t = F_t^{-1}∘F and u_t = F^{-1}(η'(t)) > 0.
* F_t^{-1}(η'(t,∞)) is a simple curve in ℍ from a real point a_t > 0 to ∞. The part of ℍ to its left is a Jordan domain E_t, and ψ_t: ℍ → E_t is conformal. By Carathéodory it extends to the closures and maps (−∞,u_t) increasingly onto (−∞,a_t).
* By reflection ψ_t is injective and holomorphic on ℂ∖[u_t,∞), hence on the disk B(0,u_t). It fixes 0 and −1. Since u_t → ∞, ψ_t → id uniformly on compact sets of ℂ, **real points included**.

So the fields F_t^*h = (ψ_t^{-1})^*F^*h converge to F^*h, and boundary points converge as well. Hence:
* the pair (F^*h, G^*h) is the limit in probability of the zooms at the two roots; their laws converge in total variation to W_w ⊗ W_2 (11.3). So the pair has this law;
* for the lengths use: *if X_N → X in probability, and the laws converge in total variation, then g(X_N) → g(X) in probability for every measurable g* (Lusin). Take g = the inverse length functions. This passes "equal lengths on the slit" to the limit.

No Hurwitz, no kernel theorem, no Prokhorov or Skorokhod, no Sobolev topology.

### (B) Section 13 in one half-plane wedge
Given a, b > 0 take T = a+2m with m ≥ ⌈b/2⌉+2, a wedge W_T, and the independent chordal fan with rays at positions x in (0,T).
* *Grid from the right:* rays a, a+2, …, a+2(m−1). Cut off the rightmost width 2 each time with 13.1(1). The remaining weight is always s+2 with s > 0. The last cut is W_{a+2} at position a. So [0,a] has law P_a, the m cells have law P_2, and all are independent.
* *The sector [a,a+b]:* write b = 2j+u, 0 < u ≤ 2. The ray a+b lies in cell j and cuts it with law P_u on the left (13.1(2)). Add the cells j−1, …, 0 on the left by the inverse of 13.1(1). All unions have width at least 2 > k/2, so they are Jordan domains and 12.2 applies. So [a,a+b] has law P_b and is a function of the cells, hence independent of [0,a].
* *The sector [0,a+b]:* the same with the grid 2, 4, … from the left. It has law P_{a+b}.
* *The kernel:* given the ray a+b, the ray a has weights (a−2; b−2) in the components on its left (`n5_3`). This is 13.3.

What falls away: 13.2 for the cone, the conical field, the whole-plane rays, the noncolliding reversal, 9.1, and with them Sections 8 and 9 as input for Section 13.

### (C) The critical weight without 11.7 and 11.8
The overlapping cut of 13.1 works also for w = k/2: it uses 11.6 only for the weights 2+w and 2, both above k/2. So *define* P_{k/2} as the law of the middle piece. Then 13.1 to 13.4 hold for it. Afterwards show P_{k/2} = W_{k/2} once (node 13-K): sectors [y,y+x_n] with x_n ↓ k/2 decrease to [y,y+k/2] for a suitable y, their charts converge, and W_x → W_{k/2} by the continuity of Section 6. About 600 lines instead of about 1,600.
The critical weight cannot be omitted: DMS 1.2 to 1.4 allow it, and DMS 1.9 needs it at K = 8 (2−k/2 = k/2).

### (D) What the libraries replace
| Text | Library |
|---|---|
| 11.1, half-plane, one root, given the rest of the field | `D3Plus.d3PlusIN2RichStmt_holds` (Proofs/Zipper/HeadlineWire2.lean:111), all α < Q, gauge = area one. Passage to unit length and the hypothesis `Setup` are ours |
| 10.1 inside 11.2 | `theorem1_3_proved` |
| distortion in (A) | `IGBlueprint` Lib/Koebe.lean `norm_ratio_sub_one_le`, `norm_ratio_sub_one_le_sq`; also `norm_deriv_le_distortion`, `distortion_le_norm_deriv` (Proofs/Complex/KoebeDistortion.lean) |
| reflection | `IGBlueprint` Lib/N15_4ChartReflection.lean `chart_reflection`; Lib/N27_4_DiskAtlas.lean `exists_schwarz_inj_extension_of_im_zero` |
| decreasing domains in 13-K | `kernelConvergesTo_connectedComponentIn_of_antitone`, `exists_isConformalBijection_of_kernelConvergesTo` (InteractingSLE) |
| 12.1, ordinary chord | `RS.sleOnePointBound`, `Cor15Group.ae_measure_infDist_le_pow`, `RS.revMapHolder`; pattern of proof `JS.acl_horizontal_of_shadow` |
| 12, geometry | `n2_8`, `n4_5`, `n5_1`, `n6_2`, `n3_2`; `N14_2Fin.ae_good` in Lib/N14_2FinTest.lean (simple, half-plane chord, null contacts) |
| fan | `n5_3` |
| 11.6 for w = 2 | `theorem1_8_proved` (field and driver form, not the form of our chains) |

### (E) What later sections use
| Item | Used by | Weakest form that suffices |
|---|---|---|
| 11.1 | 21-thin, 23-clock, 33b, 45 | half-plane: 11-Za. Sections 23 and 45: whole plane, also area gauge: 11-Zb |
| germ of the forced chord | 21-thin, 33b | 11-G |
| 11.6 | 13.1; 33b at w = 2 | as stated |
| hull bound in 11.7 | 20-incoming | 11-H |
| 12.1 | Sections 13, 15: chords, homeomorphisms. 16, 17, 23, 33b: whole-plane rays, continuous maps | 12-R3, 12-R4 |
| 12.2 | 13, 15, 16 | as stated, with finite totals |
| 13.3, 13.4 | Section 15 | as stated |
| eq:fan | 15, 42-general | 13-F |
| 11.2 to 11.5, 11.8, 13.1, 13.2 | nobody outside Sections 11 to 13 | |

Needs from other sections after (A) to (C): 3.1 to 3.3, 4.1 and the text of 4, the text of 5 (charts, last lines), continuity in the drift (6), 7.1 chordal, 10.1. **Not** 6.1 to 6.3, 7.2, 8, 9.

---

## 3. Node texts for Lean

Columns "Lines" are guesses. D = difficulty (1 easy, 5 hard). Words as in `docs/the draft of the surfaces: `Fld`, `Curve`, `adjLaw`, `chg`, `qLen`, `qArea`, `wedge`, `Chain`, `Bead`.

| Node | Content | Uses | D | Lines |
|---|---|---|---|---|
| 11-U | uniform height | – | 1 | 100 |
| 11-Za | zoom at a boundary root | D3Plus, 3.1, 4.1 | 3 | 500 |
| 11-Zb | germ; whole-plane root; area gauge (later sections) | 3.1, 4.1 | 3 | 700 |
| 11-G | germ of the forced chord (later sections) | `n2_1`, 11-Zb | 2 | 350 |
| 11-S | the forced slit | 7.1, 4.1, IG I 1.3 | 4 | 800 |
| 11-M | equal lengths on the slit (11.2) | 11-S, `theorem1_3_proved` | 4 | 700 |
| 11-Y | law of (outside field, y) | 11-S, 11-M, 3.1 | 3 | 450 |
| 11-P | zoom at the two roots (11.3) | 11-Y, 11-Za, Campbell (3) | 3 | 500 |
| 11-T | terminal zoom (11.4) | 11-S, 11-Za, 11-U | 2 | 350 |
| 11-J | change of chart when the slit grows | Koebe, reflection, Carathéodory | 3 | 400 |
| 11-L | Lusin transfer | – | 2 | 150 |
| 11-C | first cut (11.6) | 11-M, P, T, J, L | 3 | 700 |
| 11-H | size of a forward hull (Section 15) | Loewner ODE | 2 | 250 |
| 12-G | geometry of the chord | `n2_8`, `n4_5`, `n5_1`, `n6_2`, `n3_2` | 3 | 500 |
| 12-R1 | removability from box sums, local | pattern of `JS.*` | 4 | 700 |
| 12-R2 | the ordinary chord satisfies 12-R1 | `sleOnePointBound`, `revMapHolder` | 3 | 500 |
| 12-R3 | forced chords (12.1) | 12-R1, R2, `girsanov_removeAll_pathwise` | 4 | 600 |
| 12-R4 | whole-plane rays (later sections) | 12-R3, radial facts | 3 | 500 |
| 12-N | null sets | 3.1, 12-G, 12-R3 | 2 | 300 |
| 12-E1 | homeomorphism of three arcs | – | 3 | 500 |
| 12-E2 | gluing and rigidity (12.2) | 12-E1, 12-R3 | 4 | 700 |
| 12-E3 | measurable inverse | 12-E2 | 2 | 300 |
| 13-F | the fan | `n5_3` | 4 | 900 |
| 13-A | 13.1(1) and P_w | 11-C, 12-G, 12-N, 13-F | 4 | 900 |
| 13-B | 13.1(2) | 13-A | 3 | 600 |
| 13-I | inverses of 13.1 | 12-E3, 3.3 | 1 | 150 |
| 13-U | sectors of the fan | 13-A, B, I, F | 3 | 800 |
| 13-T | 13.3 | 13-U, 13-F | 3 | 500 |
| 13-V | 13.4 | 13-T, 12-E3 | 3 | 500 |
| 13-K | P_{k/2} = W_{k/2} | 13-T, kernel theorem, 6 | 4 | 600 |

The 30 nodes add up to 11.1 to 11.4, 11.6, 11.8, 12.1, 12.2, 13.1, 13.3, 13.4 and the text used later. Not covered on purpose: 11.5, 11.7, 13.2 (used by nobody else). In 11.8 the seam statement comes from 13-A, the law from 13-K.

### Section 11

**11-U.** *Let (Z,C) be random with C real and U uniform on [N,2N], independent of (Z,C), N > 0. Then tv(law(Z,U), law(Z,U+C)) ≤ E min(1,|C|/N).*
Proof. For fixed c the uniform laws on [N,2N] and [N+c,2N+c] differ by min(1,|c|/N). Integrate over (Z,C).

**11-Za.** *0<γ<2, θ<Q. Let h be a random element of Fld(ℍ), r₀ > 0, such that the law of h on B(0,r₀)∩ℍ is absolutely continuous with respect to that of G − θ log|z|, G free and pinned on the unit half-circle. For b > 0 let ε_b be the number with ν_h([−ε_b,0]) = e^{−γb/2} (value 1 if there is none) and h_b(z) = h(ε_b z)+Q log ε_b+b. Then for each R > 0 the law of h_b on B(0,R)∩ℍ tends in total variation, as b → ∞, to that of W_{k+2−γθ} in the unit left chart. The same with [0,ε_b]. For roots x₁,…,x_n with disjoint half-disks and joint law absolutely continuous with respect to the product: joint convergence to the product. The same for b uniform on [N,2N], independent, N → ∞.*
Proof. (i) Model law: in coordinates t = −log|z| the radial part is √2·B with drift −(Q−θ), plus b. Read from its last visit to 0. By 4.1 the path so read is that of the canonical wedge up to the last visit of its other half to b, which tends to ∞; the lateral part is stationary and independent. So the two samples can be coupled to agree on larger and larger half-disks. Pass to unit length by the dilation read from the field. (`d3PlusIN2RichStmt_holds` is this step in the area gauge.) (ii) General law: density D relative to the model. By triviality of the germ E[D | germ at radius r] → 1 in L¹, so the two laws on the half-disk of radius r differ by o(1) as r → 0. The zoom on B(0,R) reads only that half-disk, with probability → 1 as b → ∞. First b → ∞, then r → 0. (iii) Products: the same with the product of the germs. (iv) Average over b.

**11-Zb.** *(a) For the free half-plane field pinned on the unit half-circle, the whole-plane field pinned on the unit circle, and finite products, ∩_{r>0} σ(field on radius r about the root) is trivial. (b) 11-Za for the whole plane: for θ<Q and law near 0 absolutely continuous with respect to G − θ log|z|, the zoom in the area gauge (area of the unit disk one) tends in total variation on disks to the cone with that insertion. (c) 11-Za with the area of the unit half-disk as gauge.*
Proof. (a) G1. (b), (c) as 11-Za with variance rate 1 in (b), and 4.1 for that rate.

**11-G.** *Let l, r > −2 and c ~ `adjLaw k l r`, with driver W. (a) ∩_{t>0} σ(W and force points on [0,t]) is trivial. (b) The same for the product with an independent field as in 11-Zb(a). (c) For every t > 0: the spherical distance (uniform on compactified time) between c/ε and the curve c/ε stopped at time t/ε² tends to 0 almost surely as ε → 0.*
Proof. (a) Condition on a germ event of positive probability; the Brownian motion stays Brownian, so by uniqueness in law (`n2_1`) the curve has the same law. (b) Conditional expectations of products factor. (c) c after time t has positive distance from 0.

**11-S (the forced slit).** *Let k/2 < w, ρ = w−2, α = (k+2−w)/γ, θ_* = α−2/γ. There is a probability space with: η ~ `adjLaw k ρ 0`; K₀ = G−θ_*log|z| with G free, pinned on the unit half-circle, independent of η; a random time 0 < T < ∞, a function of η; a conformal map f from ℍ onto ℍ∖η[0,T], with f(z)−z bounded at ∞ and f(0) = η(T); a real C. With H = f^*K₀−C, J = K₀−C (f^* = coordinate change):*
*(a) f extends continuously to the closure; f(−1) = 0 = f(y) for one y > 0; f maps [−1,0] and [0,y] monotonically onto η[0,T], (−∞,−1] and [y,∞) increasingly onto the negative and positive ray, analytically inside.*
*(b) H has the law of Ĝ+(2/γ)log|z|−α log|z+1|, Ĝ free, pinned at a smooth probability density supported above height 4.*
*(c) ν_J of f(I) equals ν_H(I) for all intervals I of the two outer rays, and all lengths of bounded intervals are finite.*
*(d) for every rational t > 0, on {T > t}: the reverse flow restricted to [0,t] has gap bounded below by a positive number.*
Proof. Reverse flow with force at −1, stopped at its first collision T, and 7.1 chordal. The gap process reversed from T is the forward one (Bessel dimensions 3−2w/k and 1+2w/k, 4.1). The forward curve is simple and tends to ∞ since ρ > k/2−2.
Imaginary geometry: only existence, simplicity and transience of `adjLaw k ρ 0` for ρ ≥ k/2−2 (IG I Theorem 1.3; `n2_8`).

**11-M (= 11.2).** *In 11-S almost surely: for all x' in [−1,0], y' in [0,y] with f(x') = f(y'): ν_H([x',0]) = ν_H([0,y']).*
Proof. Fix rational t. On {T>t, gap > 1/n on [0,t]} the driver on [0,t] has a law absolutely continuous with respect to √k·B (bounded drift, `isFilteredBrownianReal_girsanov`, InteractingSLE Spec/Sec2/GirsanovDensity.lean). For the ordinary driver, `theorem1_3_proved` gives equality of the lengths for a field with mean (2/γ)log|z|, i.e. equality of the two images of length on the slit. The field H through time t is of this kind plus −α log|z−Z_t|, Z_t = F_{0,t}(−1) < 0, a function continuous near the slit. It multiplies both images by the same function of the landing point. So equality holds for all pairs identified at time t. Every pair with f(x') = f(y') not equal to 0 is identified at some rational t < T. The endpoints follow because lengths have no atoms.

**11-Y.** *Let 0 < u₁ < u₂ with P(y ∈ [u₁,u₂]) > 0, B the closed disk about −1/2 of radius 1/10, O = H restricted to ℍ∖B. On {y ∈ [u₁,u₂]} the law of (O,y) is absolutely continuous with respect to the image under (h,u) ↦ (h off B, u) of P_H(dh) ν_h(du), u ∈ [u₁,u₂].*
Proof. Take e a smooth bump in B, nonnegative and positive on part of the real line, of energy one. H = H'+Ne with N standard normal, independent of H'. Given H', the length L(N) of [−1,0] is C¹ with positive derivative, so it has a density; O and lengths on the positive ray do not depend on N. By 11-M y is the inverse of the length function at L(N). The inverse carries Lebesgue measure to ν.

**11-P (= 11.3).** *The zooms H_{x,b} at −1 (gauge: the outer side [−1−ε,−1]) and H_{y,b} at y (gauge [y,y+ε]) with the same b, b = b_N uniform on [N,2N] and independent of 11-S: for each R their joint law on B(0,R)∩ℍ tends in total variation to W_w (unit left chart) ⊗ W_2 (unit right chart).*
Proof. By 11-Y it is enough to treat P_H(dh)ν_h(du). Campbell's formula: given u the field gets the shift −γ log|z−u| plus a smooth function. On small disjoint half-disks at −1 and u the pair is absolutely continuous with respect to the product of the models with insertions α and γ (Markov property on slightly larger disks; the harmonic parts are smooth up to the real line). Apply 11-Za for each fixed u and integrate. Exhaust (0,∞) by [u₁,u₂]. Weights: k+2−γα = w, k+2−γ² = 2.

**11-T (= 11.4).** *Let ε₀ be defined by ν_J([−ε₀,0]) = e^{−γb_N/2}, J_N the zoom of J, η_N = η/ε₀, t_N = T/ε₀². For each R the law of (J_N on B(0,R)∩ℍ, the whole curve η_N) tends in total variation to W_{w+2} (unit left chart) ⊗ `adjLaw k (w−2) 0`, and t_N → ∞ in probability.*
Proof. Replace J+b_N by K₀+b_N at cost E min(1,|C|/N) (11-U with Z = all data). Then ε₀ is a function of (K₀,b_N), independent of η. Scale invariance: given (K₀,b_N), η_N has the law of η. The field part is 11-Za with θ_*, weight k+2−γθ_* = w+2. ε₀ → 0 and T > 0.

**11-J (new, replaces 11.5).** *Let η be a simple curve in ℍ∪{0} from 0 to ∞, η(0) = 0. D = component of ℍ∖η with the negative ray on its boundary; F: ℍ → D conformal, fixing 0, −1, ∞. For t > 0 let F_t: ℍ → ℍ∖η[0,t] be conformal, mapping the negative ray onto itself, with F_t(0) = 0 from the left side, F_t(−1) = −1, F_t(∞) = ∞. Then ψ_t = F_t^{-1}∘F extends to a continuous injective map of the closure of ℍ near every point of (−∞,u_t), u_t = F^{-1}(η(t)), with F_t∘ψ_t = F there, and for every R: sup over |z| ≤ R in the closure of ℍ of |ψ_t(z)−z| → 0 as t → ∞. The mirror statement for the right side, with any fixed point p > 0 in place of −1.*
Proof. (A) of point 2. In detail: E_t is a Jordan domain in the sphere, so ψ_t extends to the closures; at 0 the extension is 0, because the two preimages of 0 under F_t are separated and values at (0,u) are nonnegative and tend to a preimage of 0 in [0,a_t]. Reflection gives an injective holomorphic map on B(0,u_t). u_t → ∞ since η(t) → ∞. Put g = ψ_t, R' = u_t. By the distortion theorem Re log(g'/g'(0)) is bounded on B(0,R'/2) by a universal constant; the holomorphic function log(g'/g'(0)) vanishes at 0, so it is O(|z|/R') on compact sets (Borel–Carathéodory). Hence g(z)/g'(0) → z, and g(−1) = −1 gives g'(0) → 1.

**11-L.** *Let X_N, X be random elements of ℝ^ℕ on probability spaces Ω_N carrying a copy of X, X_N−X → 0 in probability (each coordinate), and tv(law X_N, law X) → 0. Then for every Borel g: ℝ^ℕ → ℝ, g(X_N)−g(X) → 0 in probability.*
Proof. Lusin: g is uniformly continuous on a compact set K with P(X ∈ K) > 1−δ; then P(X_N ∈ K) > 1−2δ for large N.

**11-C (= 11.6).** *Let k/2 < w and (h,η) ~ W_{w+2} ⊗ `adjLaw k (w−2) 0`. D_L, D_R = left and right component of ℍ∖η, F, G their conformal maps from ℍ fixing 0 and ∞, normalized by unit left length for h_L = F^*h and unit right length for h_R = G^*h. Then (h_L,h_R) ~ W_w ⊗ W_2. Almost surely, for all s ≥ 0: F(q_L(s)) = G(−q_R(s)), where ν_{h_L}([0,q_L(s)]) = s = ν_{h_R}([−q_R(s),0]); for all u ≥ 0: ν_h([F(−u),0]) = ν_{h_L}([−u,0]) and ν_h([0,G(u)]) = ν_{h_R}([0,u]). The mirror statement: `adjLaw k 0 (w−2)` gives W_2 ⊗ W_w.*
Proof. By 11-T realize for each N the zoomed terminal data together with (h,η) so that, with probability → 1, the field agrees on B(0,R) (R → ∞ slowly) and the whole curve is the same. The maps F_N(z) = f(−1+ε_L z)/ε₀, G_N(z) = f(y+ε_R z)/ε₀ are the maps of 11-J at time t_N: all heights are the same b_N, so F_N^*J_N is exactly the zoom at −1, and unit left lengths give F_N(−1) = −1. The right normalization is ν([0,p]) = 1, also read from the field. Test functions with compact support in ℍ are carried by F_N into a fixed compact set of D_L. By 11-J the zooms tend to (F^*h, G^*h) in probability. By 11-P their laws tend to W_w ⊗ W_2 in total variation. So the pair has this law. The quantiles converge by 11-L. By 11-M (equal totals minus equal parts) F_N(q^N_L(s)) = G_N(−q^N_R(s)) for s below the zoomed total, which tends to ∞. Let N → ∞, for rational s, with 11-J at real points; then all s by continuity. Outer lengths: covariance of length under maps analytic across the ray.
*Remark.* The unit left length of h_L is that of h, so F(−1) = −1 exactly.

**11-H.** *Let W be continuous on [0,t], W₀ = 0, |W| ≤ M, K_t the forward chordal hull. Then K_t ⊂ [−M,M]×[0,2√t], and the centered inverse map f of ℍ onto ℍ∖K_t satisfies |f(z)−z| ≤ C(M+√t), C absolute, also at real points by continuity.*
Proof. Imaginary part: d(Im²)/dt ≥ −4. Real part: to the right of M it only increases. For the inverse run the reverse equation: the height grows by at most 2√t; (X−M)² decreases at rate at most 4 while X > M; X cannot leave [−M,M] afterwards.

### Section 12

**12-G.** *0<k<4, l, r > −2, c ~ `adjLaw k l r`. Almost surely: c is simple, from 0 to ∞, in the closed half-plane; c∩ℝ has Lebesgue measure zero and contains no given x ≠ 0; contacts with each ray are visited in the order of their distance from 0. Each component of ℍ∖c is a Jordan domain; its boundary is an arc of c, from its first to its last point (two distinct marks), and a closed real interval, possibly unbounded. If r ≥ k/2−2 there is one component on the right and c misses the positive ray. If r < k/2−2 the components on the right are infinitely many, each bounded and away from 0, their closures leave exactly the contact set uncovered on the ray, and contacts accumulate at 0 and at ∞. For each δ > 0 only finitely many have spherical diameter > δ. The mirror statement on the left.*
Proof. `n2_8`, `n4_5`, `N14_2Fin.ae_good`, `n5_1`; contacts near 0 by `n6_2`, near ∞ by `n3_2` (reversal). Diameters: arcs of a simple curve on disjoint time intervals.

**12-R1.** *Let U ⊂ ℂ be open, I₀ a compact interval, F conformal on a neighbourhood in ℍ of I₀ (boxes I×(0,3|I|] for dyadic I ⊂ I₀), continuous up to I₀, A = F(I₀) ⊂ U, the boxes mapped into U∖A. Put a_I = diameter of F(segment from the centre point of I to that of its parent). Suppose Σ_{|I|=2^{-n}} a_I² ≤ C 2^{−δn} for some δ > 0. Let S: U → ℂ be continuous, bounded, holomorphic and injective on U∖A. Then S is holomorphic on U. If A has empty interior, S is injective on U.*
Proof. As in the text (box sums, almost every line, length of the image of the set is zero, absolute continuity on lines, Weyl/Morera, open mapping). The library's `JS.acl_horizontal_of_shadow` is this proof for homeomorphisms of ℂ; what must be changed is that everything is read inside U.

**12-R2.** *0<k<4, c ordinary chord (`adjLaw k 0 0`). Almost surely c∖{0,∞} is covered by countably many compact arcs A = F(I₀) as in 12-R1, each with a neighbourhood in which c coincides with A off the ends, and area(c) = 0.*
Proof. Area of the h-neighbourhood in a compact set is O(h^ε), ε < 1−k/8 (`RS.sleOnePointBound`, `Cor15Group.ae_measure_infDist_le_pow`). Inverse maps at rational times are Hölder (`RS.revMapHolder`). The segments of level n lie in the h-neighbourhood with h = O(2^{−βn}), and a_I² is at most a constant times the area of the image of the box; boxes overlap boundedly.

**12-R3 (= 12.1 for chords).** *0<k<4, l, r > −2, c ~ `adjLaw k l r`. Almost surely area(c) = 0 and: for every open U ⊂ ℍ and every continuous S: U → ℂ, holomorphic and injective on U∖c, S is holomorphic and injective on U.*
Proof. Each point of c in ℍ is visited while both gaps are positive. For a rational time shortly before, in a window where the gaps are ≥ 1/n, the law of the next piece is absolutely continuous with respect to the ordinary chord (bounded drift; `girsanov_removeAll_pathwise` of InteractingSLE, Spec/ZhanGT4/A1G3RowGirsanov.lean:144, is this for gaps ≥ δ), in the chart of the inverse map, which is conformal there. So c∩ℍ is a countable union of compact arcs as in 12-R1, 12-R2. Let B be the set of points of U without a neighbourhood on which S is holomorphic. It is closed in U and contained in c. If B ≠ ∅, by Baire one arc A contains B∩V ≠ ∅ for an open V. On V the map S is holomorphic off A, injective there (open mapping, density of U∖c), so holomorphic on V by 12-R1. Contradiction. Injectivity by open mapping and density.

**12-R4.** *The same for the trace of whole-plane SLE_k(ρ), ρ > −2, on open sets U ⊂ ℂ∖{0}.*
Proof. As 12-R3 with first visits. Needs from Section 8: at a first visit off the ends the gap is positive. In Lean a union over windows given by a radial-to-chordal comparison (`Lib/RadialChordal*.lean`).

**12-N.** *Let h be the field of a wedge of weight > 0 in a chart (one bead), c an independent curve with law as in 12-G. Almost surely qArea_h(c) = 0; ν_h(c∩ℝ) = 0. The same for any random closed set N independent of h with zero Lebesgue area, or with N∩ℝ Lebesgue null. If the law of c is invariant under dilations, the same holds and the independence is kept after a normalizing dilation read from h.*
Proof. Fubini and E area(dz), E ν(dx) absolutely continuous on compact sets away from 0 for the field before normalization; no atom at 0.

**12-E1.** *Two configurations (Weldable, point 4) with the same data: ordered chains on both sides, i.e. for each side the family of open intervals I_C ⊂ (0,L) with the inner and outer lengths. Then the length-preserving maps of the chord and of the two rays agree on intersections, and give a homeomorphism of the unions of the three arcs, ends included.*
Proof. The contact set of the chord with a ray, in chord length, is the complement of ∪I_C, by (d) and (f). At such an s the coordinate on the ray is Σ over C with sup I_C ≤ s of the outer length of C, because contacts are null on the ray. Both depend only on the data. Compactness gives the homeomorphism.

**12-E2 (= 12.2, deterministic).** *Let (c,μ,h), (c',μ',h') be Weldable, c locally removable in ℍ, with the same ordered chains of marked fields up to coordinate change (hence the same banks and areas). Then there is a unique a > 0 with c' = a c, h' = the field h moved by z ↦ az, and all arc measures and component charts correspond.*
Proof. 12-E1 on the arcs; on each component the conformal map given by equality of the marked fields, whose boundary values agree with 12-E1 because bank lengths are diffuse with full support. Continuity at accumulation points: components are disjoint, their boundary arcs have diameters → 0 in both pictures (uniform continuity), hence so do the components (each is a Jordan domain missing a fixed point of the lower half-plane). The result is a homeomorphism of the closed half-plane, conformal off c; by removability conformal in ℍ; it fixes 0 and ∞, so it is z ↦ az. Areas agree since c and c' have zero area; then the fields agree by recovery.

**12-E3.** *Let (h,c) be a random Weldable configuration, normalized by unit left length (infinite case) or by half the right total on [0,1] (finite case), D its data (the two chains). If c is almost surely locally removable, there is a measurable map R with (h,c) = R(D) almost surely.*
Proof. Take two copies conditionally independent given D. By 12-E2 and the normalization they are equal. So the conditional law is a point mass.

### Section 13

**13-F (the fan).** *0<k<4, T > 0, 0 < x₁ < … < x_n < T. There are a field Φ (zero-boundary field on ℍ plus heights) and curves R_i, functions of Φ, with: (a) R_i ~ `adjLaw k (x_i−2) (T−x_i−2)`; R_i is to the left of R_j for i < j. (b) Given R_j, the curves R_i, i<j, restricted to the components left of R_j and mapped to normalized charts, are a fan of the same kind with T replaced by x_j and the same positions, independent over the components. Given R_i, the curves R_j, j>i, in the right components are a fan with T−x_i and positions x_j−x_i. (c) If X is independent of Φ, the kernels in (b) are the same given X as well, also in charts normalized by a dilation which depends on (X, the curves already revealed).*
Proof. (a), (b) for two rays: `n5_3` with d = (x_j−x_i)λ, i.e. d/lam k − 2 = x_j−x_i−2; words (x_i−2; T−x_i−2), legal since all weights are > −2. For n rays by induction: the conditional fields of the components are independent (`Across` in `ReadsSecond`) and `n5_3` applies in each to the same component field. (c) dilation invariance of `adjLaw`.
From imaginary geometry in exactly this form: `n5_3` with its two clauses, almost surely for all pockets at once.

**13-A (= 13.1(1), all w > 0).** *There are laws P_w, w > 0, on chains of beads with: P_w = W_w for w > k/2; P_w is a law of one bead for w ≥ k/2; for w < k/2 of infinitely many beads, ordered, each with finite positive area and lengths, finite sums over initial pieces, infinite total lengths; P_w is invariant under reflection. If h ~ W_{2+w} and c ~ `adjLaw k 0 (w−2)` independent, then (left chain, right chain) ~ P_2 ⊗ P_w, and the cut matches (point 4). The mirror statement with `adjLaw k (w−2) 0`.*
Proof. w > k/2: 11-C, 12-N. 0 < w ≤ k/2: h ~ W_{4+w}, fan with T = 4+w and rays L, R at 2, 2+w; pieces A, B, C; U = left of R, V = right of L. By 11-C (weights 2+w > k/2 and 2 > k/2) (A,V) ~ W_2⊗W_{w+2} and (U,C) ~ W_{w+2}⊗W_2. By 13-F, B is the right part of the cut of U by `adjLaw k 0 (w−2)` and the left part of the cut of V by `adjLaw k (w−2) 0`, as kernels independent of A and C given U and V. So B with C is a function of V and an independent curve: (B,C) ⟂ A; likewise (A,B) ⟂ C; hence A, B, C independent. Define P_w = law(B). Lengths on the banks of B: local agreement with U and V along open arcs, analytic change of chart; contacts null by 12-N in U and in V. One bead if w = k/2, infinitely many if w < k/2 by 12-G. Reflection: reflect h and the fan.

**13-B (= 13.1(2)).** *For 0<u<2, h ~ W_2 and c ~ `adjLaw k (u−2) (−u)` independent: (left chain, right chain) ~ P_u ⊗ P_{2−u}, and the cut matches.*
Proof. W_{2+u}, rays at u and 2, pieces A, B, C of widths u, 2−u, u. By 13-A (A,V) ~ P_u⊗W_2 and (U,C) ~ W_2⊗P_u; U and V are single Jordan domains because the outer weight at each of the two cuts is 0. The cut of V by R at 2−u has right part C ~ P_u. This holds for every u in (0,2), so replacing u by 2−u and reflecting gives the left part P_u. In U the left part A ~ P_u, the right part B ~ P_{2−u} by the same statement. B is a function of (U and L), so independent of C. In V: B ⟂ C, laws P_{2−u}, P_u. Rename u. Matching on R: B side = U side locally, C side known from (U,C).

**13-I.** *The cuts of 13-A and 13-B are inverted by measurable maps (chain, chain) ↦ (field, curve) in the unit left chart, almost surely for the product laws.*
Proof. The configuration is Weldable: 12-G, 12-N, 12-R3, recovery 3.3. Apply 12-E3.

**13-U (new, replaces 13.2).** *Let a, b > 0, T = a+2m, m ≥ ⌈b/2⌉+2, h ~ W_T, independent fan with rays at a, a+b and the two grids {a+2i}, {2i}. Write [x,y] for the chain of pieces between the rays x < y (0 and T = the real rays). Then [0,a] ~ P_a, [a,a+b] ~ P_b, they are independent, and [0,a+b] ~ P_{a+b}. The lengths on each ray from its two sides agree, with all contacts null.*
Proof. Point 2 (B). First grid: peel cells from the right, m−1 times with remaining weight a+2i > k/2, i ≥ 1, then W_{a+2} at a, each time 13-A mirrored and 13-F. Second: ray a+b in cell j by 13-F has kernel (u−2;−u): 13-B (nothing to do if u = 2). Third: for i = j−1,…,0 the piece [a+2i,a+b] is one Jordan domain (width s+2 ≥ 2 > k/2, both bounding curves disjoint off the ends), cut by the ray a+2i+2 into pieces with laws P_2, P_s, independent. The inverse of 13-A applied to these pieces is a wedge W_{s+2} with an independent chord. The actual configuration in a chart of the Jordan domain is Weldable (field recovered by 3.3 given the geometry; zero area; contacts null), so by 12-E2, with the *inverse sample* in the place of the removable one, they agree. So [a+2i,a+b] ~ P_{s+2} and is a function of the cells i,…,j and the ray in cell j. These are independent of [0,a]. For [0,a+b] use the grid {2i} from the left in the same way.

**13-T (= 13.3).** *For a, b > 0: cut each bead of a chain ~ P_{a+b} by an independent `adjLaw k (a−2) (b−2)` in its normalized chart. The two chains obtained are ~ P_a ⊗ P_b and the cut matches. If a+b < k/2, the lengths of the pieces of the chord in the beads are finite and positive, sums over initial pieces are finite, the total is infinite, and in the common length coordinate the complement of the open intervals of the beads is closed, null and equals the set of pinches.*
Proof. In 13-U the chain [0,a+b] ~ P_{a+b}; given it and the ray a+b, the ray a has the kernel (a−2;b−2) in the components (13-F(b), (c)). Its two sides are [0,a] and [a,a+b]: inside a bead, a component of one side is bounded by an arc of the ray a between consecutive contacts. The order is the order along the ray a. Lengths: 13-U. Each bead has two distinct ends on the ray a, hence positive finite length.

**13-V (= 13.4).** *There is a measurable map sending (left chain, right chain) ~ P_a ⊗ P_b to the chain ~ P_{a+b} with its curves in normalized charts, inverse to the cut of 13-T almost surely. If a+b < k/2 the beads correspond to the components of O_L ∪ O_R ⊂ (0,∞), O_L, O_R the unions of the open length intervals of the beads on the right bank of the left chain and the left bank of the right chain.*
Proof. a+b ≥ k/2: 12-E3. Else: each interval of O_L or O_R lies in one ambient interval; inside an ambient bead a point of the chord is not on both outer arcs, so it lies in O_L ∪ O_R; pinches lie in neither. In each component apply 12-E3 in the finite case; countably many. Components of an open set are measurable functions of it (rational points, compact rational intervals).

**13-K (new, replaces 11.7 and 11.8).** *P_{k/2} = W_{k/2}.*
Proof. Fix T > k/2+3 and h ~ W_T with an independent fan with countably many rays. For rational z in ℍ, x ↦ P(z is left of ray x) is monotone. Choose y in (1,2) such that y+k/2 is a continuity point for all rational z; all but countably many y do. Take x_n ↓ k/2. S_n = [y,y+x_n], S = [y,y+k/2] are Jordan domains; S_n decreases, contains S. Almost surely each rational z not in the closure of S leaves S_n for large n. So the interior of ∩S_n is S. Map the right side of ray y to ℍ with ray y the negative ray. Reflect S_n, S across it: simply connected domains decreasing with kernel the reflected S, seen from the point p where the length from 0 on ray y is 1. The normalized maps from ℂ∖[0,∞), −1 ↦ p, derivative positive, converge locally uniformly (`kernelConvergesTo_connectedComponentIn_of_antitone`). By symmetry they map ℍ to S_n, S with 0, ∞ fixed. So the fields of [y,y+x_n] in the unit left chart converge almost surely to that of [y,y+k/2]. The laws are W_{x_n} (13-T, x_n > k/2) and P_{k/2} (13-T). W_{x_n} → W_{k/2} in the unit left chart by continuity of the wedge as the drift decreases to 0 (Section 6, G10). So the limits agree.
Needs from Section 6, as a statement: *for W ↓ k/2, W_W in the unit left chart converges in law, tested on finitely many test functions, to W_{k/2} (first-hit description) in the unit left chart.*

### What Sections 11 to 13 need from imaginary geometry
| Node | Input | Form |
|---|---|---|
| 11-S | IG I Theorem 1.3, `n2_8` | one chord with weights (w−2;0), w > k/2: exists, simple, → ∞ |
| 11-G | `n2_1` | uniqueness in law of the driver with weights at 0± |
| 12-G | `n2_8`, `n4_5`, `n5_1`, `n6_2`, `n3_2` | one chord, weights l, r > −2, k < 4, almost surely |
| 12-R3 | `girsanov_removeAll_pathwise` (not `n6_1`, which compares only words with equal weights away from the marks) | stopped piece, gaps ≥ 1/n, absolutely continuous with respect to the ordinary chord |
| 13-F | `n5_3` | two rays from 0, field heights constant on each ray, k < 4, conditional field in every pocket, independent over pockets |
| 12-R4 | `n29_5`, `n23_1`, `Lib/RadialChordal*` | for later sections only |
No use of `n74_2`, `n76_6`, `n29_8`, `n29_9`, `n53_*`, `n72_*` in the short way. None of the excluded nodes (69.2 to 69.4, 70.1, 76.2 to 76.5) is used.

---

## 4. Words

Existing choices of the draft of the surfaces (field = `Fld`, curve = `Curve`, every wedge a chain) fit these sections. To be added:

| Word | Proposal | Remark |
|---|---|---|
| unit left / right chart | representative h of a bead of infinite length with `qLen γ h (Icc (-1) 0) = 1`, resp. `Icc 0 1` | the text says "length normalization", "length chart", "canonical chart" for this; do not mix with last-zero, first-hit and area-one charts |
| length zoom | `zoomL γ b h`, `zoomR γ b h : Fld` (default h if there is no ε) | total and measurable; the default case has probability → 0 |
| convergence on windows | `tvDist (law of h_b on ball 0 R ∩ ℍ) (law of h on it) → 0` for all R | fix the factor (QZ `TV.tvDist` = sup over sets) |
| cut of a bead by a chord | `cutL`, `cutR : HField × Curve → Chain (Bead γ)` | components with their two marks in the order along the curve; junk if the curve is bad |
| cut of a chain | independent chords, one per bead: `cutChain` | the kernel is a countable product, not one curve |
| matching cut | a structure: (1) `Weldable` in every bead; (2) sums of lengths over initial pieces finite; (3) total infinite for chains of infinite length | the text's "matches" contains area and field restriction too |
| Weldable | structure on (h, c, μ), μ a measure on the chord: c simple from 0 to ∞ with components as in 12-G; μ and ν on both rays diffuse, full support, finite on initial pieces; totals all ∞ or all finite positive; contacts null for μ and ν; `qArea h c = 0`; bank lengths of each component equal μ and ν restricted; area recovers the field in every dilation | removability is **not** in it; only the first chord needs it |
| locally removable | `LocRem (Ω : Opens ℂ) (c : Set ℂ)`: for all open U ⊆ Ω and S continuous on U, holomorphic and injective on U∖c: S holomorphic and injective on U | the strong form of 12.1; the text's definition has "homeomorphism" |
| fan | structure: field Φ, curves R_x for x in a finite or countable set of positions, 13-F | position x = width to the left; angle (1−x)λ/χ; positions grow to the *right* here, in the text's circle to the *left* |
| sector [x,y] | chain of the components between two rays | the text's "sector" is once a set in the plane, once a chain |
| P_w | `auxLaw γ w : Measure (Chain (Bead γ))` | keep apart from `wedge γ w` until 13-K (w = k/2) and Section 21 (w < k/2) |

Where the text changes a word silently:
1. "Wedge", "surface", "P_w": one disk or a chain (G14).
2. "Record": sometimes the class modulo charts, sometimes the field in a normalized chart. All independence statements are about the *class*.
3. "Ordinary length": the length read in a flat chart of the actual component. It is used on a curve, where it means the length of the bank seen from one side. Two sides, two measures; their equality is a statement each time.
4. "Sector" (see the table).
5. "Locally removable" (G11).
6. "Contact" in 12: chord with a ray; in 13: also ray with ray.
7. "Zoom" at y in 11.3 uses the right side as gauge, at x and 0 the left side.
8. Direction: position x in the chordal fan grows to the right, x on the circle grows to the left. In the short way only the first occurs.

Sigma-algebras: laws on `Fld` with the cylinder sigma-algebra are enough everywhere. A topology is used only in 11-C and 13-K, and only convergence of finitely many (countably many) pairings.
