# Sections 7 to 10

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

**Verdict in ten lines.**
1. **True?** Yes. Lemmas 7.1, 7.2, 8.1, 10.1, Corollary 8.2 and Theorem 9.1 are true as they are used, for all 0<k<4 and all w>0, including w=k/2.
2. **Errors without repair: none.** I found no wrong statement. Two statements are written too loosely to be typed as they stand (7.1: which starts and stops; 7.2: what D_t is).
3. **Gaps:** nine, G1 to G9 below, all repaired here. The largest is the identification of the two marks of a component in the disk (Lemma 8.1), a sketch of about 90 lines in the text; a shorter proof is given (node 8e).
4. **Formulas** (Itô for half-plane and disk, both covariance derivatives) re-derived by hand and tested numerically at 2000 random points, errors below 1e-12.
5. **Section 10 is not needed**: Lemma 10.1 is contained in `QuantumZipper.theorem1_3_proved`. The no-force half of 7.1 is `QuantumZipper.theorem1_2_holds`.
6. **`n76_6`** (reversal of whole-plane SLE, proved without quantum input) makes "inward" and "outward" the same law; Theorem 9.1 then holds for the outward curve at once.
7. **The IG library gives** the geometry of one ray: repeats, last visits, exposed banks (`n29_6`), Jordan disks between two lifts (`n29_5`), and zero area of the trace.
8. **It does not give** any reverse flow with a force point, reversibility of the gap, or the link between components and time gaps. These are the real work.
9. **The colliding (thin) case cannot be dropped**: item 1.5 for all W>0, and the sphere of weight 4-k when k>8/3, need it.
10. **Size: 32 nodes, about 17,500 lines** (7: 5,000; 8: 7,600; 9: 4,520; 10: 400). Hardest: 8e, 8f, 8h, 9b2. Estimates by comparison with similar library files, not by a trial.

Marks used below. **[H]** re-derived by hand; **[N]** also tested numerically (a test file); **[L]** found in a library, statement read; **[S]** searched and not found.
Paths: QZ = `formalizations/quantum_zipper/QuantumZipper`; ISLE = `formalizations/interacting_sle/InteractingSLE`; IG = `IGBlueprint`. That the statements of IG are proved is taken from `docs/nodes.tsv` there. No Lean was run for this report.

Letters: k=γ², Q=2/γ+γ/2, w>0, ρ=w-2, β=w/γ, c=γ/2-β, d=-c=(w-k/2)/γ, α0=Q-w/(2γ), S=ℝ×(0,π).

---
# 1. Check

## Section 7
**Half-plane set-up.** [H] Z=V-U solves dZ=(r-2)dt/Z-γdB, so |Z|/γ is Bessel of dimension 1+2(r-2)/k.
| Case | r | dimension of the reverse gap | dimension of the forward gap | range |
|---|---|---|---|---|
| 1, killed | k+2-w | 3-2w/k | 1+2w/k | w>k/2; reverse dimension <2, also ≤1 and negative; forward >2 |
| 2, recurrent | w+2 | 1+2w/k | 1+2w/k | 0<w<k/2, in (1,2) |

At w=k/2 case 1 has dimension 2 and never dies; the text excludes it, and nobody needs it. The mean at a collision is (2/γ-r/γ)log|z| = -β log|z| in case 2. Correct.
The identity "F_{0,T} is the inverse of the forward map of the reversed driver" is correct pathwise. In case 1 the total time is a last passage; the text rightly claims no Markov property there.

**Lemma 7.1.** [H][N] All drifts, dM=-2Re(1/f)dB and the kernel derivative -4Re(1/f)Re(1/f') are right for every r. Two gaps:
- **G1, conditional form.** The lemma is stated without conditioning, but §8.3, §11.2 and §16 use: *given the driver up to t, the field at t is free plus the current mean*. The text gets it by a restart with residual local time, first recurrent, then killed. This is correct but costly. **Repair:** start the same martingale at time t, with initial σ-algebra F_t and a test φ in the frame of time t. Optional stopping at the terminal time T gives E[exp(iX(φ)) | F_t] = exp(iM_t-C_t/2) on {t≤T}, for all neutral φ. No restart and no Markov property is needed (node 7.2).
- **G2, which starts and stops.** "A finite driver stopping time" hides the two cases. State: (killed) separated start, stop τ ≤ first zero of Z; (recurrent) r∈(2,2+k/2), Z≥0, start at zero or separated, any finite stop. Itô through collisions needs only ∫dt/|Z|<∞, because g(z)-U and g(z)-V keep a positive imaginary part.

**Stationary disk chain.** [H] Generator in z=cos(X/2), density sin^{2w/k}(x/2), symmetry and vanishing flux are right (the exponent w/k-1/2>-1 for all w>0). Endpoints never hit iff w≥k/2. "No isolated collisions" is true but I found no place in 7 to 10 which uses it: leave it out.

**Equation (rdisk).** [H] Right, with r=w+2. **G3.** Three things are said too briefly:
- D_t must be the *marked driver only*. If the physical chart Φ_t were in D_t, Lemma 7.2 would be false. The text says so; the Lean statement must show it.
- The noise in (rdisk) must be shown to be Brownian for (D_t). Proof: X read backwards has the same law by reversibility, and the noise is a function of the path X.
- The phase must be independent of the *whole* gap path, not of X_t alone. Proof: by `PlaneLaw` it holds at time -n for the path on [-n,∞); rotate and let n→∞.

**Lemma 7.2.** [H][N] The four logarithmic drifts, dM=-Im P dB+(1-r/2)dt/γ and the covariance derivative are right. The constant drift is invisible on neutral tests. Limit T→∞: right; note that both terminal boundary logs vanish because g_{t,T}(z)=O(e^{t-T}), and the domination needed is uniform on the support of one fixed test.

## Section 8
**§8.1.** [H] The index argument for "no other bounded component" is right. The same is available from the library: every component of ℍ minus a finite chord is a pocket (`n4_5` and `Pockets.lean`). Orientation right: left bank y=π is the real interval, closing point at -∞, opening point (force) at +∞.

**§8.2.** [H] (s,u)↦max(s,u) is an order isomorphism from contact pairs to repeats; (ends) is right; m(t) is continuous and strictly increasing from -∞ to +∞; H_t^{-1}g_{s,t}H_s(z)=z+m(s)-m(t) with the right sign.
- **G4, the marks.** The proof that the force is the prime end p, and the choice of q, is a sketch by "accesses". **Repair (node 8e):** (a) bank points with wall time ≤ cut go to the circle, later ones into the disk; (b) by Schwarz reflection the chart extends across the banks right of the cut, and across +∞ in the coordinate e^{-z} (injective near an isolated point, so removable); (c) the point obtained is V, because V is the only circle point whose two sides are visited just after b0 and just after v0 (`n29_6`). q is the limit along the wall whose last time is v1; since s1≠u1 there is exactly one such wall.
- **G5, too much is proved.** "No other component is lost at that collision" is not needed: the component is singled out as the one which contains a neighbourhood of V in the disk. The correspondence components ↔ pairs of consecutive contacts ↔ time gaps comes from the lens description.

**§8.3.** The records are increasing and measurable as claimed, given 8e.
- **G7.** Before S_0 the record contains the whole field in chart 0. This is harmless because Ω_0 ⊂ Ω_{S_0} is disjoint from every later component. The text does not say it.
- The use of (future) at deterministic times needs only G1 and G3. The pin is a function of the observed exterior. Right.

**Corollary 8.2.** Right. **G9.** Beffara's theorem is quoted for zero area of the trace. The library has it: `Lib.N28_4Fin.ae_dimH_range` (dimension ≤ 1+q/8 for the whole-plane ray), or directly `Lib.N40_4FinRsd.vol_walls`; and `Lib.N35_4FinCho.ae_volume_chordal` (chord with force points, 0<k<8). The positive separation at first visits, which 12.1 also uses, is `Lib.N29_6Fin.fresh_X`.

## Section 9
[H] All four parts are right, including w=k/2 (then d=0 and D is the last visit of a 3-dimensional Bessel process, still finite).
- (uniform): the difference of two uniform laws on [N,2N] shifted by δ is ≤ min(1,|δ|/N); correct for a random δ which depends on the other data.
- **G6.** Infinite total area in the thick case is argued by a coupling. Shorter: the ambient area is infinite, the trace has area zero, so the one component has infinite area. No coupling needed.
- (oupair) has the right law: D is chosen from the radial part only, and Y is stationary and independent of it.
- Thin case: the finite omitted area is that of a bounded domain, right. The lists above a cutoff are finite below any label and have order type ℕ.
- The last step reads the chain from countably many cutoffs; every bead has positive area. Right.

## Section 10
[H] The reflection argument is right, including R=δ^{2/5} and the exponents: 3-kp/4>5/2 iff p<2/k. The section can be dropped (point 2).

## Corrections to `docs/MAP.md` (**G8**)
- 11.4 and 15.3 need only the display (uniform), not Theorem 9.1.
- 12.1 uses 8.2 only for the reference to Beffara.
- 9.1 is used by 13.2 (one noncolliding weight) and by 16.1, 16.2 (all w). The chordal half of 8.2 is used by 14.1.
- 8.1 is listed as "used by 0", but the text around it is used by 8.2, 12.1, 15.x and 16.1.
- "IG4: IG IV Thm 1.12" for 7.2 is `n20_0`, `n20_1`.

---
# 2. The shortest way
1. **Drop Section 10.** `theorem1_3_proved` gives, for fixed T, almost surely for *all* x₋<0<x₊ glued by the final map, equality of lengths. The pairs (a_t,b_t), t≤T, are such pairs. The field there is taken modulo an arbitrary, even random, constant, which covers "with any pin".
2. **Drop the no-force half of 7.1.** `theorem1_2_holds`, all k>0, deterministic T. The only use outside is in part 44, at deterministic times.
3. **One Gaussian lemma** (7.2) serves chord and disk. Itô's formula with a drift that is only integrable is in the library: `martingale_itoDynkin`, ISLE `Spec/Ito/Dynkin.lean`; the exponential step is `il6_integral_exp_eq` (QZ `Proofs/ItoLite/Exponential.lean`) or `setIntegral_cexp_eq_of_bracket` (ISLE `Spec/Coupling/ExpMartingale.lean`).
4. **Use `n76_6` at the start of Section 9.** `(wpTrace k ρ 0).map invertedReverse = wpTrace k ρ 0`. The text avoids reversal because its proof used DMS; ours does not. So the remark on "order of use" disappears, and 9.1 is a statement about `wpTrace` itself.
5. **Stationary density**: `gapLaw`, `gapDensity` (IG `RadialMarkov.lean`) are exactly sin^{2w/k}(x/2) for μ=0; only reversibility must be added [S].
6. **Repeats = collisions**: `Lib.N28_1Fin.collision_of_repeat`, `Lib.N29_6Fin.repeat_of_collision`, both under `GoodPlane` (`ae_goodPlane`).
7. **Do not try** to get the thin case from the thick one by zooming at a contact. I looked for this: it gives the local picture, not the exact Poisson law. Theorem 6.3 is needed.
8. **Can be left out for the 19 items:** no isolated collisions; no other component lost; case 1 at w=k/2; Beffara; Zhan's reversal.
9. **If the plan of the reading of Sections 11 to 13 holds** (chordal fan, no cone), 9.1 is used only by §16 and item 1.5.

---
# 3. Nodes
Each node: **Statement**, **Proof**, **Uses**, **IG** (what is needed from Imaginary Geometry), size. Difficulty 1 (routine) to 5. "a.s. for all" means one null set for all values of the parameters. Words are explained in point 4. All fields are `Fld U` (decision 1 of the draft of the surfaces); where a theorem of QZ is used, the bridge `Fld` ↔ `FieldSample` of the draft of the surfaces is needed.

## Section 7 (9 nodes, 5,000 lines)

### 7.1 Reverse marked driver (deterministic). Difficulty 2, 400 lines
**Statement.** Let T>0 and U:[0,T]→ℝ continuous. For z∈ℍ and 0≤s≤t≤T let g_{s,t}(z) solve ∂_t g=-2/(g-U_t), g_{s,s}=z, and F_{s,t}(z)=g_{s,t}(z+U_s)-U_t.
(a) g_{s,t} exists on all of ℍ, is conformal onto ℍ minus a compact hull, Im g_{s,t}(z) increases in t, and (Im g_{s,t}(z))² ≤ (Im z)²+4(t-s).
(b) g_{t,u}∘g_{s,t}=g_{s,u} and F_{t,u}∘F_{s,t}=F_{s,u}.
(c) With Û_v=U_{T-v}-U_T, the map F_{0,T} is the inverse of the centered forward map at time T of the driver Û; the same on every [s,t].
(d) Let V:[0,T]→ℝ be continuous, Z=V-U of one weak sign, {Z=0} null, ∫₀ᵀdt/|Z|<∞, V_t=V_0-2∫₀ᵗds/Z_s. Then V̂_v=V_{T-v}-U_T satisfies V̂_v=V̂_0+2∫₀ᵛds/(V̂_s-Û_s).
**Proof.** (a), (b) ODE. (c) solve backwards from T. (d) substitute v=T-t in the integral.
**Uses.** F_{s,t}=`revMap (fun u => U (s+u) - U s) (t-s)`; `IsReverseSol`, `fwdMapInv_eq_revMap_vrev`, `revHull_eq_fwdHull_timeRev` (QZ). **IG.** None.

### 7.2 Abstract Gaussian coupling. Difficulty 2, 250 lines
**Statement.** Let (F_t)_{t≥0} be a filtration, τ an a.s. finite stopping time, N a real vector space. For φ∈N let M_t(φ), C_t(φ) be continuous adapted, M linear and C a nonnegative quadratic form in φ, such that exp(iM_{t∧τ}(φ)-C_{t∧τ}(φ)/2) is a martingale. Let X:N→L⁰ be linear with E[e^{iX(φ)}|F_τ]=exp(iM_τ(φ)-C_τ(φ)/2) for all φ. Then E[e^{iX(φ)}|F_σ]=exp(iM_σ(φ)-C_σ(φ)/2) for every stopping time σ≤τ. So, given F_σ, (X(φ))_φ is Gaussian with mean M_σ and covariance C_σ.
**Proof.** Modulus ≤1 since C≥0; optional stopping and the tower rule. Linearity gives joint characteristic functions.
**Criterion** (second half of the node). It suffices that M(φ) and M(φ)²+C(φ) are local martingales with a localizing sequence on which M is bounded and C is Lipschitz in t; then `setIntegral_cexp_eq_of_bracket` applies and dominated convergence removes the localization.
**Uses.** ISLE `Spec/Coupling/ExpMartingale.lean`. **IG.** None.

### 7.3 Chordal coupling with a force (= Lemma 7.1). Difficulty 4, 800 lines
**Statement.** 0<k<4, r∈ℝ. (U,V) solves dV=-2dt/Z, dU=γdB-r dt/Z, Z=V-U on [0,T], in one of two cases:
*(killed)* Z_0≠0, 1+2(r-2)/k<2, T ≤ first zero of Z, T a finite stopping time of the marked filtration (F_t);
*(recurrent)* 2<r<2+k/2, Z≥0, Z_0≥0, T a finite stopping time.
Let G be a free field on ℍ modulo constants, independent of (U,V). Put m_t(z)=(2/γ)log|z|-(r/γ)log|z-Z_t| and Y=G+m_T. For each deterministic t≥0, on {t≤T}, the conditional law of Y∘F_{t,T}+Q log|F_{t,T}'| modulo constants given F_t is that of G'+m_t, G' free.
Consequence (t=0): Lemma 7.1.
**Proof.** Fix t. For s≥t put f=F_{t,s}(z). Then d log f=-γdB/f+(-(2+k/2)/f²+r/(Zf))ds, d log(f-Z)=2ds/(Zf), d log f'=2ds/f². So M_s(z)=m_s(f)+Q log|f'| satisfies dM_s=-2Re(1/f)dB, and for y≠z the kernel N(y,z)=-log|f(y)-f(z)|-log|f(y)-conj f(z)| satisfies dN=-4Re(1/f(y))Re(1/f(z))ds, hence M(y)M(z)+N(y,z) is a local martingale. The only singular coefficient is 1/Z, which is integrable in time, and |f|, |f-Z| ≥ Im z. Hence M_s(z) is a smooth function of B and of absolutely continuous processes with integrable densities. Integrate against φ⊗φ, φ smooth, compactly supported, of mean 0 (the diagonal is null, the logarithm integrable). Apply 7.2 in the filtration (F_{t+·}).
**Uses.** 7.1, 7.2; `martingale_itoDynkin` and `Spec/Ito/ExhaustMart.lean` (forward version of the same computation, good pattern); Bessel facts of §4. For no force: `theorem1_2_holds`. **IG.** None.

### 7.4 Case 1: the reversed driver is forward SLE. Difficulty 3, 600 lines
**Statement.** w>k/2, r=k+2-w, side ε=±1, start U_0=0, V_0=εz₀, z₀>0, T=first zero of Z. Then T<∞ a.s. and (Û_v,V̂_v)_{0≤v≤T} (7.1) has the law of the driving pair (W,O) of chordal SLE_k(w-2) from 0 with force point 0^ε, stopped at the last time L with |O_L-W_L|=z₀. Consequently the hull of F_{0,T} is the trace up to L of that SLE; it is a simple arc which meets ℝ only at its start.
**Proof.** |Z|/γ is a killed Bessel process of dimension 3-2w/k; read backwards it is the Bessel process of dimension 1+2w/k from 0 up to its last visit to z₀/γ (§4). By 7.1(d) V̂=2∫dv/Ẑ and Û=V̂-Ẑ are the same functionals of Ẑ as O, W of the forward gap.
**Uses.** 7.1; §4 (killed ↔ last passage; related: `williamsDriftDecomposition_holds`, drift >0). **IG.** Chordal law `chordal k (.one s 0 (w-2))`: a.s. `Simple`, and `realTrace={0}` when w-2≥k/2-2 (`n23_1`, third part).

### 7.5 Case 2: one block of the recurrent driver. Difficulty 3, 600 lines
**Statement.** 0<w<k/2, r=w+2, U_0=V_0=0, Z≥0. Let ℓ be the local time of {Z=0} (normalization of §2) and T=inf{t:ℓ_t≥u}, u>0 deterministic. Then T<∞, Z_T=0, T=inf{t:ℓ_t>u} a.s., and (Û,V̂)_{[0,T]} has the law of the driving pair of SLE_k(0;w-2) from (0,0⁺) stopped at the inverse local time u of its own gap.
**Proof.** Both gaps are γ times Bessel processes of dimension 1+2w/k. The Poisson process of excursions on labels [0,u] is invariant under label reversal combined with reversal of each excursion (§4). A Poisson process has no atom at the fixed label u. Then as in 7.4.
**Uses.** 7.1; §2 (local time), §4 (block reversal). **IG.** Identification of the forward pair with `chordal k (.one .right 0 (w-2))`.

### 7.6 The stationary gap. Difficulty 3, 500 lines
**Statement.** Let a∼`wpLaw k (w-2) 0`, X=a.X. (a) (X_{-t})_t has the law of (X_t)_t. (b) For each t the phase `a.phase ρ t` is uniform and independent of the whole path X. (c) If w≥k/2 then a.s. X_t∈(0,2π) for all t. If w<k/2 then a.s. {t:X_t∈{0,2π}} is closed, null and unbounded in both directions. (d) a.s. ∫_I|cot(X_t/2)|dt<∞ for every bounded I.
**Proof.** (a) For a polynomial p of degree ≤n and z=cos(X/2), the generator (k/8)((1-z²)p''-(1+2w/k)zp') maps polynomials of degree ≤n to themselves; by Itô E[p(z_t)|X_0]=(e^{tA}p)(z_0). A is symmetric for (1-z²)^{w/k-1/2}dz, the image of `gapLaw`. So pairs are exchangeable; polynomials are dense; the Markov property gives all finite-dimensional laws. (b) `PlaneLaw` at time -n: phase and X_{-n} independent, noise afterwards independent of both; phase(t)=phase(-n)·exp(i·functional of X on [-n,t]); let n→∞. (c) unbounded: after each integer X returns to π (`LevelBounds`), from π it hits an endpoint before time 1 with probability ≥p>0; Borel–Cantelli forward, (a) for the past.
**Uses.** `gapLaw`, `gapDensity`, `integral_gap_generator` (`Lib/N20_0Generator.lean`), `n20_0`, `ae_interior`. Reversibility: [S] not in the library. **IG.** `n20_0` for q=k, ρ=w-2, μ=0; no field.

### 7.7 The reversed marked driver (eq. rdisk). Difficulty 3, 500 lines
**Statement.** For t∈ℝ let v=-t, 𝔲_t=arg of the driving point and 𝔵_t∈[0,2π] the gap from driving to force point in the chart Φ_t (point 4), continuous lifts, 𝔳=𝔲+𝔵. D_t=completed σ-algebra of (e^{i𝔲_s},𝔵_s)_{s≤t}. For each t₀ there is a Brownian motion B for (D_{t₀+s})_{s≥0} with
𝔵_t=𝔵_{t₀}-γB+(w/2)∫cot(𝔵/2), 𝔳_t=𝔳_{t₀}-∫cot(𝔵/2), 𝔲=𝔳-𝔵.
Hence dU/U=iγdB-(k+rP(V/U))dt/2 and dV/V=-P(V/U)dt, with r=w+2, P(x)=(1+x)/(1-x).
**Proof.** By 7.6(a) the reversed gap solves the forward equation with its own noise -γB, a functional of the gap path after t₀; D_{t₀} is generated by the gap before t₀ and the phase at t₀, which by 7.6(b) is independent of the whole gap. The equation for 𝔳 is the forward one with reversed sign. P(e^{ix})=i cot(x/2).
**Dictionary to check first.** In the library the force angle in the disk is `a.v t = a.w t - a.X t`, so 𝔵=2π-a.X. As μ=0, the law of X is symmetric under x↦2π-x.
**Uses.** 7.6. **IG.** `n20_0`; pathwise `PlaneRay.generated`.

### 7.8 Disk identity for a finite time. Difficulty 4, 650 lines
**Statement.** t₀<T. Let g_{t₀,t} solve ∂_t g=-gP(g/U_t), g_{t₀,t₀}=id. Let G be a free field on 𝔻 modulo constants independent of D_T, and m_t(z)=(2/γ)log|z-U_t|-(r/γ)log|z-V_t|-α0 log|z|. Given D_{t₀}, the law of (G+m_T)∘g_{t₀,T}+Q log|g_{t₀,T}'| modulo constants is that of G'+m_{t₀}.
**Proof.** With x=g(z)/U: dM(z)=-Im P(x)dB+(1-r/2)dt/γ; the derivative of N(z,z')=-log|g-g'|-log|1-g conj(g')| is -ImP(x)ImP(y)+ReP(x)+ReP(y)-1. On mean-zero tests the terms which depend on one point only, or on none, vanish. So M(φ)²+C(φ) is a local martingale. Use 7.2. The point 0 in the support: g(z)/z extends without zeros, so log|g|-log|z| is smooth.
**Uses.** 7.2, 7.7, `martingale_itoDynkin`. Formulas tested numerically. **IG.** None beyond 7.7.

### 7.9 Lemma 7.2. Difficulty 4, 700 lines
**Statement.** Let h=G-α0 log|z|, G a whole-plane field modulo constants, independent of the curve. For each deterministic t and every φ∈C_c^∞(𝔻) with ∫φ=0: E[exp(i(h∘Φ_t+Q log|Φ_t'|,φ)) | D_t]=exp(i(m_t,φ)-½C_𝔻(φ,φ)). So given D_t the field in the chart Φ_t is free plus m_t modulo constants.
**Proof.** 7.8 from t to T with an independent disk field; condition on the whole curve. On supp φ: |g_{t,T}|≤C e^{t-T}, and e^T g_{t,T}→Φ_t uniformly with derivatives, because Φ_T∘g_{t,T}=Φ_t and e^{-T}Φ_T is a normalized univalent function. Hence the two boundary logarithms tend to 0, the reflected kernel tends to 0, and the constants from the scaling e^T vanish on φ. The conditional means and variances converge to those of h∘Φ_t+Q log|Φ_t'|. Take E[·|D_t] by bounded convergence.
**Uses.** 7.8, Koebe distortion. **IG.** `n20_0` (`radiusEstimate`), Φ_t from `PlaneRay.inv`.

## Section 8 (13 nodes, 7,600 lines)

### 8a Components of a stopped chord. Difficulty 3, 700 lines
**Statement.** 0<w<k/2, η∼SLE_k(0;w-2) from 0 in ℍ, force 0⁺, E={v:η(v)∈ℝ}. A.s.: E={v: gap Z_v=0}; η is strictly increasing on E; and for all T∈E the bounded components of ℍ∖η[0,T] are exactly the interiors C of the Jordan curves η[v₀,v₁]∪[η(v₀),η(v₁)], one for each bounded component (v₀,v₁) of [0,T]∖E.
**Proof.** For the whole chord every component is a pocket. A pocket closed before T is a component of ℍ∖η[0,T], since its boundary is drawn. The unbounded component D_T contains η((T,∞))∩ℍ. A pocket closed after T has on its boundary points of η((T,∞))∩ℍ⊂D_T, D_T is open, so the pocket meets D_T; it is connected and misses η[0,T], so it lies in D_T. (This replaces the index argument.)
**Uses.** 7.5. **IG.** `n4_5`, `n23_1` (chordal part: simple, prescribed points polar), `n6_2`; "contacts = zeros of the gap" for all times at once (edition 15527–15565; found only in parts: `trace_ne_of_gap_eq_zero`, `tendsto_gap_eq_zero_of_visit` in ISLE `Spec/Supplement/G12RemSwallow.lean`, for one marked point).

### 8b Moving strip, chordal. Difficulty 3, 600 lines
**Statement.** In 8a fix a gap (v₀,v₁), p=η(v₀)<q=η(v₁), and a conformal ψ:S→C with -∞↦q, +∞↦p. Then ψ extends to a homeomorphism of the closed strip; the bank y=π is the real interval (p,q), the bank y=0 the arc. There is a decreasing homeomorphism m:(v₀,v₁)→ℝ with ψ(m(v))=η(v). For v∈(v₀,v₁) put f_v=centered forward map and F_v(z)=f_v(ψ(z+m(v))). Then F_v maps S conformally onto a bounded subdomain of ℍ; it extends analytically across both sides of {x>0}, with values in ℝ∖{0}; F_v→V_v as x→+∞, analytically in e^{-z} with derivative ≠0; F_v(S_+) contains a relative neighbourhood of V_v. For v<v'  F_{v'}^{-1}∘f_{v,v'}∘F_v(z)=z+m(v)-m(v').
**Proof.** Carathéodory for a Jordan domain; reflection; f_v extends to the drawn side of the arc.
**Uses.** 8a, 7.1. **IG.** as 8a.

### 8c Contact pairs. Difficulty 3, 400 lines
**Statement.** a∼`wpLaw k (w-2) 0`, w<k/2, l continuous injective with e^l=a.η. 𝒫={(s,u): l(s)=l(u)+2πi}, R={v:∃u<v, a.η u=a.η v}. A.s.: s≠u on 𝒫; for two pairs s<s' iff u<u'; max:𝒫→R is a strictly increasing homeomorphism; min(s,u) is the last visit of a.η(v) before v=max(s,u); R={v:a.X v∈{0,2π}}.
**Proof.** Surjective: if η(u)=η(v), u<v, then l(v)-l(u)=2πin, n≠0. The translates l+2πij are ordered, so each one between passes through l(v), at a time τ_j; the order of pairs makes (τ_j) strictly monotone, so the neighbour gives a pair with maximum v. Injective: two pairs with the same maximum v, one in each coordinate, contradict the order. Inverse continuous: the times stay in a compact set and 𝒫 is closed.
**Uses.** `collision_of_repeat`, `repeat_of_collision`, `ae_goodPlane`. **IG.** `n29_1`, `n29_2`, `n29_5` for one ray (q=k<4, ρ>-2, a.s. for all pairs of times).

### 8d Components and gaps. Difficulty 3, 600 lines
**Statement.** Same a. For w<k/2: for every bounded component (v₀,v₁) of ℝ∖R, with pairs (s₀,u₀)<(s₁,u₁), the closed curve l[s₀,s₁]∪(l[u₀,u₁]+2πi) is Jordan, exp is injective on its interior B, and exp(B) is a component of ℂ∖({0}∪a.η(ℝ)); every component is obtained exactly once. For w≥k/2 there is one component.
**Proof.** `n29_5` is `logPartition a₀ b₀ a₁` with a₀,a₁ two consecutive lifts of the first ray. It is stated for two rays; choose a second angle in the allowed interval and forget it.
**Uses.** 8c. **IG.** `n29_5` (needs `conicPair`, i.e. rays of one plane field; transfer from `wpLaw` through the coupling, pattern in `Lib/N40_4FinCtt.lean`).

### 8e The component in the current disk (= Lemma 8.1). Difficulty 5, 900 lines
**Statement.** w<k/2, a gap (v₀,v₁) as in 8d, C the inverted component, ψ:S→C with closing end q at -∞, opening end p at +∞, x₁(s), x₂(u) the wall coordinates (decreasing homeomorphisms onto ℝ). A.s. for all gaps and all v∈(v₀,v₁), with Φ=Φ_{-v}, F=Φ^{-1}∘ψ:
(1) C⊂Ω. (2) The points of the banks with wall time ≤v are exactly those with x₁≥x₁(min(v,s₁)), x₂≥x₂(min(v,u₁)); near them |F|→1; near points of wall time in (v,v₁) F has a limit in 𝔻. (3) With m=max of the two numbers, F extends analytically across both sides of {x>m} into the circle, and across x=+∞ in the coordinate e^{-z} with derivative ≠0 and value V. (4) F(S) is the component of 𝔻∖(future curve up to v₁) which contains a neighbourhood of V in 𝔻. (5) Let j be the wall whose last time is v₁. For τ<v₁ close to v₁ the point of the future curve at time τ is the image of exactly one boundary point of F(S) (prime end), which lies on wall j, and these tend to q.
**Proof.** (1) C is connected, misses the trace up to v, and has on its boundary points of times in (v,v₁), which lie in the open Ω. (2) ψ(z)→a point of the drawn trace ⊂∂Ω, and Φ^{-1} is proper. (3) Schwarz reflection. Two bank points cannot have the same circle image, else two half-neighbourhoods overlap; so the reflected map is injective near ζ=e^{-z}=0, the singularity is removable, the value P is on the circle, the derivative ≠0. *P=V:* on the two sides of P the boundary values of Φ are a.η(s), s↓b₀, and a.η(u), u↓v₀. By `n29_6` the two arcs from V to the driving point are run through as a.η on [b₀,v] and on [v₀,v]. If P≠V then P corresponds to a time τ in one of them with a.η(τ)=a.η(v₀), so τ=v₀ on the long arc; but there one side is visited just before v₀, and the loop is injective on [b₀,v₀), contradiction. (4) ∂F(S) lies in the circle and the future curve, so F(S) is a component; use (3). (5) s₁≠u₁, so near time v₁ only one wall is present.
**Uses.** 8c, 8d, `injOn_loop`, `exists_last_repeat`, `exists_last_visit`, `fresh_X`. **IG.** `n29_6` in the form "a.s. for all t with a fresh tip: `a.banksAt t`".

### 8f What the driver determines. Difficulty 4, 900 lines
**Statement.** There are Borel maps which give, from the marked driver up to reverse time t (chordal or radial) and on the event that t is inside a gap: v₁, the domain F(S) of 8e(4) (8b in the chordal case), the chart F_t:S→F(S) normalized by q↦-∞, V↦+∞ and cut coordinate 0, and for s<t in the same gap the displacement m(t)-m(s) (reverse time). They are jointly Borel in (s,t,driver). Physical charts Φ_t are not used.
**Proof.** Draw the future curve from the driver by the Loewner equation up to the first closing time; take the component at V; Riemann map with interior normalization; q as the limit in 8e(5) along dyadic times; the circular interval through V from 8e(2). Displacement: H_t^{-1}g_{s,t}H_s(z)-z at one point z.
**Uses.** 7.1, 8b, 8e, §5 (Borel operations on charts). **IG.** `Radial`, `generated`.

### 8g The noncolliding case. Difficulty 3, 500 lines
**Statement.** w≥k/2. C=ℂ∖({0}∪trace), ψ:S→C with -∞↦0, +∞↦∞. For every v, F=Φ_{-v}^{-1}∘ψ has properties (2), (3) of 8e with s₁=u₁=+∞, v₀=-∞, and m(v)=max(x₁(v),x₂(v)). F(S)=𝔻∖(future curve)∖{0}. F at v=0, normalized by m=0, is a Borel function of the driver up to that time. {x≤m(v)} is mapped by ψ into a bounded set.
**Proof.** As 8e; now `banksAt` gives its first alternative: both arcs from V are the whole prefix.
**IG.** `n29_6`, `n29_5`, `n23_1`, `n20_1` (convergence at the ends).

### 8h From geometry to the hypotheses of Theorem 6.3. Difficulty 4, 900 lines
**Statement.** Let D=ℍ or 𝔻, and suppose given: an increasing geometric filtration (𝒢_t); a continuous separation, gaps, block ends as in §6; charts F_t:S→D and displacements as in 8f; a field h_t modulo constants in each chart D, compatible under transitions, whose law given 𝒢_t at deterministic t is free plus the mean m (eq. kernelmean) with r=w+2; a pin fixed in the first chart. Let 𝒪_t be generated by 𝒢_t and, in a gap, by h_t outside F_t(closed right half-strip), at a zero by all of h_t. Suppose finite area of each block. Then (𝒪_t) is increasing and hypotheses (i), (ii) of Theorem 6.3 hold with d=-c.
**Proof.** Increasing: inside one gap by monotonicity of the cut; across a zero because the earlier domain misses the present component. (ii): Lemma 6.2 at a deterministic time, with the pin computed from the observed part. (i): Lemma 6.1 given the geometry, Lemma 3.1 for the area, Lemma 3.2 for null vertical sections.
**Uses.** 3.1, 3.2, 6.1, 6.2, 8f. **IG.** None.

### 8i Chordal filtration. Difficulty 3, 500 lines
**Statement.** The case 2 block of 7.5 (start at zero, stop T, frozen after T, block ends T, T+1, …), with terminal field Y=G-β log|z|, satisfies the assumptions of 8h.
**Proof.** Field law: 7.3 recurrent at deterministic t. Geometry: 8b, 8f. Area: 8k.
### 8j Radial filtration. Difficulty 3, 600 lines
**Statement.** w<k/2. The reverse disk exploration from time 0, S₀=first collision ≥0, S_n=first collision ≥S₀+n, with h=G-α0 log|z| pinned in the chart of time 0, satisfies the assumptions of 8h from S₀ on. The initial record at S₀ may contain the whole field in chart 0, since Ω_0⊂Ω_{S₀} misses all later components.
**Proof.** 7.9, 8e, 8f, 7.6(c) (S_n<∞), 8k. **IG.** as 8c, 8e.

### 8k Areas. Difficulty 3, 500 lines
**Statement.** A.s.: (a) the chord of 7.5 up to T and the whole-plane trace have Lebesgue area 0, hence quantum area 0 for the independent fields; (b) every bounded set has finite quantum area for G-β log|z| on ℍ and for G-α0 log|z| on ℂ; (c) every target domain Ω_t is bounded if w<k/2; (d) the area of ℂ is infinite; (e) each open component has positive area, and vertical sections have area 0.
**Proof.** (a) dimension <2 and Fubini given the curve: E[μ(K∩A)]=0 for null A away from 0. (b) eq. radialmoment (β<Q, α0<Q). (c) enclosing loops. (d) outer drift w/(2γ)>0 and unit bands.
**Uses.** §4; `Lib.N28_4Fin.ae_dimH_range` (plane), `Lib.N35_4FinCho.ae_volume_chordal` (chord with force, ordered word, 0<k<8). **IG.** `n28_1`, `n20_1`.

### 8l Corollary 8.2, chordal. Difficulty 2, 250 lines
**Statement.** In 8i the components with their fields, both ends and measures, in reverse order, are the part of a Poisson process of intensity ds n_w up to a finite random label. The length of the bank y=π of a component is the length of its interval (p,q) for the field Y.
**Proof.** 8h, 8i, Theorem 6.3; for the length, the chart extends across the bank by reflection, and Lemma 3.1 holds on compact subintervals. **Used by** 14.1.
### 8m Corollary 8.2, radial. Difficulty 2, 250 lines
**Statement.** In 8j the components after S₀, in the order from S₀ to ∞, with the pin of chart 0, form a full Poisson process of intensity ds n_w, i.e. have law W_w.
**Proof.** 8h, 8j, Theorem 6.3; total area infinite by 8k: (d), the null trace, and finite area of Ω_{S₀}.

## Section 9 (9 nodes, 4,520 lines)

### 9a Uniform shift. Difficulty 1, 120 lines
**Statement.** (E,ℰ) standard Borel, δ:E→ℝ Borel, Λ a probability on E, b uniform on [N,2N] independent. The laws of (e,b) and (e,b+δ(e)) differ in total variation by at most E min(1,|δ|/N). (Text: eq. uniform; also used by 11.4, 13.2 and 15.3.)
**Proof.** Two intervals of length N shifted by δ; integrate over e. **Uses.** `TV.tvDist` (sup over sets).

### 9b1 Thick case: radial coupling. Difficulty 3, 500 lines
**Statement.** w≥k/2, d=(w-k/2)/γ≥0, m∈ℝ, b>m. Let A(x)=m+√2B_x+dx, x≥0, D=inf{x:A(x)=b}. Then (A(x+D)-b)_{x≥-D} together with D has the law of (X(x))_{x≥-D'}, D', where X is the radial process of eq. firstgauge (v=2) and D'=sup{t≥0: X(-t)=m-b}. So one can put both on one space with equality, X independent of the observations, and D→∞ a.s. as b→∞.
**Proof.** Lemma 4.1 (first part) read backwards, strong Markov at D. True for d=0. **Uses.** 4.1. The library's Williams theorem covers only d>0 and the last-zero chart.

### 9b2 Thick case: lateral coupling and tails. Difficulty 4, 800 lines
**Statement.** Setting of 8g at v=0, h°=field with a pin chosen in the observed part, h°_b=(h°-b) in the strip chart shifted by D. With Y the lateral field of the wedge X+Y, the field on x>-D is X(x)+Y(x,y)+Σ_{n≥1}(a_n(0)-Y_n(-D))e^{-n(x+D)}cos(ny), and this has the correct conditional law. As b→∞, in probability: the fields converge on each compact subset of S; the areas of {x≤x₀} converge for every x₀, and so does the position of area 1.
**Proof.** Y_n(x)=Y_n(-D)e^{-n(x+D)}+(fresh mode); the fresh part is independent of Y_n(-D), D and the observations. On x≥-D+1 the correction is ≤B_b e^{-(x+D)}, B_b tight (eq. polymodes, stationarity). Area left of -D+1: e^{-γb} times a tight variable. Area between -D+1 and -A: ≤e^{γB_b} times the left tail of the wedge. Strict increase and continuity of the area function give the position.
**Uses.** 6.1, 6.2, 3.1, eq. Rdecay, 7.9, 8g, 9b1.

### 9c Unit-circle pin: coupling with the cone. Difficulty 3, 600 lines
**Statement.** w>0. h¹=G-α0 log|z| with G of mean 0 on the unit circle; for b>0 D_b=first x≥0 at which the circle average of radius e^x of h¹, plus Qx, is b. Then h¹-b, pulled back by z↦e^{D_b}z, can be coupled with a first-hit cone field h* of weight w so that they agree on {|z|>e^{-D_b}}; D_b→∞ a.s.; the areas of {|z|≤e^{-D_b}} for both fields tend to 0 in probability.
**Proof.** As 9b1 with v=1, drift w/(2γ)>0, D_b=last visit of the negative half to -b. The lateral field is taken in common. Shifted ball: e^{-γb} times the area of the unit disk. **Uses.** 4.1, eq. radialmoment. **IG.** None. The curve is added independently; its law is invariant under dilations (`PlaneLaw`, `viewedAt`).

### 9d Theorem 9.1, thick case. Difficulty 3, 500 lines
**Statement.** w≥k/2: cone of weight w, independent whole-plane curve; the slit domain in the strip chart (0↦-∞, ∞↦+∞), normalized by area 1, has law W_w.
**Proof.** By 9b2, h°-b→wedge in the area-1 chart; by 9c, h¹-b→cut cone in the area-1 chart (fixed chart of the slit; the areas of {x≤x₀} differ by at most the two missing areas; prefixes are bounded sets). Take b uniform on [N,2N]; by 9a with δ=h°-h¹ the two limits agree. **Uses.** 8g, 8k, 9a, 9b2, 9c.

### 9e Thin case, observed pin. Difficulty 2, 400 lines
**Statement.** w<k/2, ε>0. Let 𝓛_ε be the ordered list of beads of area >ε, each in its half-area chart. As b→∞ the law of 𝓛_ε for h°-b tends in total variation to that for W_w; the same for finitely many ε at once and for b=b_N.
**Proof.** After S₀ the chain has law W_w for every b (8m and eq. poisaction). All earlier beads lie in Ω_{S₀}, of finite area M; for M e^{-γb}<ε none of them is in the list. **Uses.** 8m, 8k.

### 9f Thin case, unit-circle pin. Difficulty 4, 700 lines
**Statement.** w<k/2. In the coupling 9c with a common curve, P(𝓛_ε(h¹-b)≠𝓛_ε(h*))→0 for every ε>0. The components of the cut cone, ordered from 0 to ∞, have a.s. finitely many members of area >ε before any given one, and 𝓛_ε(h*) is infinite of order type ℕ.
**Proof.** Contacts accumulate at 0. For a contact pair v, the beads towards 0 lie in a ball B(0,r_v), r_v→0, and the others miss a neighbourhood of 0 (both walls are proper, and the real part on a lens is bounded by its boundary values). Choose a contact with cone area of B(0,r_v) <ε/2 with probability >1-δ; for b large the ball of 9c misses all other beads and has area <ε/2 for both fields. The list properties pass from h¹-b to h*. **Uses.** 8c, 8d, 9c, 8k. **IG.** `n28_1` or 7.6(c) for contacts near 0 and ∞.

### 9g Thin conclusion. Difficulty 3, 500 lines
**Statement.** w<k/2: the ordered chain of components of the cut cone has law W_w, including both ends, the area and the two bank lengths of every bead and the order.
**Proof.** 9a, 9e, 9f: for every finite set of cutoffs the lists of h* have the law of the wedge lists. Lists at the cutoffs 1/n determine the chain, as every bead has positive area; both are point measures on ordered chains with the σ-algebra generated by lists. **Uses.** 9a, 9e, 9f; word `Chain`.

### 9h Theorem 9.1, final form. Difficulty 2, 400 lines
**Statement.** For all 0<k<4, w>0: (cone of weight w)⊗`wpTrace k (w-2) 0`, cut along the curve; the components, ordered from 0 to ∞, with left and right banks, are a wedge of weight w. The same for the inward curve (`A.map invert`), and for the cone with 0 and ∞ exchanged with the order reversed.
**Proof.** 9d, 9g give the inward curve. `n76_6`: the inward trace has the law of the reversed outward trace; the components and their order depend on the trace only. The banks change sides under reversal of direction, W_w is symmetric (reflection). **Uses.** 9d, 9g. **IG.** `n76_6 k (w-2) 0` (strict).

## Section 10 (1 node, 400 lines)
### 10 Equal lengths on a slit (= Lemma 10.1). Difficulty 2, 400 lines
**Statement.** 0<k<4, T>0, U=γB, F_{s,t} as in 7.1, Y=G+(2/γ)log|z| with G free and independent of U, H=Y∘F_{0,T}+Q log|F_{0,T}'| with any finite additive constant, even random. Let a_t≤0≤b_t be the two preimages of the launch of the slit of F_{0,t}. A.s. for all t∈[0,T]: the length of [a_t,0] equals that of [0,b_t], both finite and positive for t>0.
**Proof.** F_{0,T}(a_t)=F_{0,T}(b_t) is a point of the final slit (7.1(b)); apply `theorem1_3_proved`, second and third clause. It allows a random constant. For any other field, absolute continuity as in §11.
**Uses.** 7.1, `theorem1_3_proved`, `revMapBdry`; bridge from `FieldSample` and `qBoundaryMeasure` to `Fld` and `qLen`. **IG.** None.

## Order of work
7.1, 7.2, 7.6, 9a, 9c, 10 can start at once (7.4, 7.5 after §2 and §4). 8c, 8d, 8e, 8g need only the IG library, not Section 7. Then 7.3 and 7.7→7.8→7.9; 8f→8h→8i, 8j→8l, 8m; 9b1→9b2→9d and 9e, 9f→9g→9h. Critical path: 8c, 8d, 8e, 8f, 8h, 8j, 8m, 9e, 9g, 9h.

---
# 4. Words
| Word | Proposal for Lean | Remark |
|---|---|---|
| marked reverse driver | structure (U, V : ℝ → ℝ, side, start, stop) with the integral equation 7.1(d) | the filtration is that of (U,V), completed; local time is a function of it |
| centered / uncentered maps | F_{s,t}=`revMap (U(s+·)-U s) (t-s)`; g_{s,t}(z)=F_{s,t}(z-U_s)+U_t | the text uses g_t also for g_{0,t} |
| field modulo constants | law on tests φ with ∫φ=0 | never a quotient by hand; use one characteristic function for all φ |
| pin | a real functional; "pinned by σ" = minus the pairing with a probability density σ | the pin may depend on the geometry |
| inward curve, chart Φ_t | Φ_t=invert∘`a.inv (-t)`, Φ_t(0)=0, Φ_t'(0)=e^t | the library already uses this chart |
| D_t | completed σ-algebra of (`cis (a.w s)`, `a.X s`), s≥-t | must not contain Φ_t or a.η |
| repeat, collision, contact pair | R, {X∈{0,2π}}, 𝒫 of node 8c | equal or in bijection by theorem, not by definition |
| gap | keep three words: *angular gap* X; *time gap* (v₀,v₁); *component* C | the text says "gap" for the first two |
| closing end q, opening end p | ψ:S→C, q=-∞, p=+∞ | defined by the chart, not by points of the plane (projection may identify them) |
| wall coordinates, cut | x₁, x₂, m | functions of time |
| observation record 𝒪_t | σ-algebra generated by the driver and by pairings with tests supported off F_t(closed right half-strip) | variable domain: use tests from a countable family and the event "support inside" |
| block ends S_n | stopping times of the marked driver | |
| chain | `Chain (Bead γ)` of the draft of the surfaces | order from 0 to ∞ |
| list 𝓛_ε | finite or infinite sequence of beads of area >ε in half-area chart | the σ-algebra on chains must make all 𝓛_ε measurable |

**Where the text changes a word silently.**
- **r**: k+2-w in case 1, w+2 everywhere else.
- **m**: a mean in §6, the cut coordinate in §8, the value a_0(0) in §9.
- **T**: a stop (§7), the terminal time (§8, §10), the lifetime of a bead (§4), a cone weight (§13).
- **S**: the strip; S_b adds a constant; S_n are times.
- **t, v**: reverse time t=-v in the disk, v=T-t in the half-plane.
- **force**: the point V, or its weight.
- **component**: an open set in the plane, the field on it in a strip, or a bead of the Poisson process.
- **order**: "from zero to infinity" is the order of the reverse exploration, opposite to the capacity of the inward curve.
- **G**: modulo constants in 7.1, 7.2, pinned in 9 and 10.
- **independent**: in 7.1 the terminal field is independent of the driver; the field in an earlier chart is not.

# What I did not settle
- "Real contacts of the forced chord = zeros of the gap, for all times at once" (node 8a): I found only the version for one marked point. If there is no other, add about 200 lines to 8a.
- The transfer of `n29_5` from a pair of rays to one ray of `wpLaw` (8d) is described, not tried in Lean.
- Line numbers are estimates.
