# The classical theorems which the text uses without proof

> **Working paper of 24 December 2026.** What the libraries had before this work; "missing" means missing then. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../SCOPE.md) and [`OPEN.md`](../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

*Reader's report. Part A: tables (there and fits / there, needs a bridge / missing). Part B: the missing ones with proofs.
Part C: missing ones by size, and what can be avoided. Part D: what was checked.*

**Short names.** QZ = `QuantumZipper`, LM = `LQGMetric`, IS = `InteractingSLE`, IGB = `IGBlueprint.Lib`, SCC = `SupercriticalConformalCovariance`,
BM = package `BrownianMotion`, MF = `MathFin`, M = Mathlib. All are importable. Paths are relative to the root of the library.
**[ax]** = `#print axioms` was run: only `propext`, `Classical.choice`, `Quot.sound`. No [ax] = found and read, axioms not run.
**Line numbers "≈ n" are my estimates of Lean lines, not measurements.** "Missing" = searched in the declaration index (names and docstrings,
several words) and by `rg` in the sources of the importable libraries, and not found.

**In six lines.**
1. Planar topology, conformal maps, Brownian motion, Itô, Girsanov, Bessel (dimension > 1), Prokhorov, Skorokhod, Kahane, moments of chaos and all cited SLE
   estimates except one are there with full proofs.
2. **Missing and large:** Moore's theorem (1.1) and the Minkowski content of SLE by Lawler–Rezaei (23.5, 23.6). The uniformization theorem is
   missing too, but only lines of 16.2 use it which are not to be formalized. Zhan's reversals (13.2, 15.1) are replaced by nodes of the IG library.
3. **Missing and middle:** Poisson random measures (nothing in Mathlib), stable processes. General Lévy theory is **not** needed (B2, B4).
4. Moore cannot be avoided: 1.1 is itself DMS 1.8. Lawler–Rezaei serves only the second half of DMS 1.12 and can wait to the end.
5. The full area theorem Σ n|c_n|² ≤ 1 is missing (only |c_1| ≤ 1 is there), but bounds with other constants suffice (the reading of Section 23) and they are there.
6. The concave case of Kahane (0<q<1) follows from the library theorem: tested in Lean, see A5.

---

## A1. Topology

| Theorem in the form used | Where | State | Name, file, remark |
|---|---|---|---|
| Moore: closed equivalence relation on S² with ≥ 2 classes, classes connected with connected complement ⇒ quotient ≅ S² | 1.1 (= DMS 1.8), through it 1.3 | **missing**, large | B1; the separate task on topology has it as nodes M1–M11 (`MoT/TopMoore.lean`) |
| Janiszewski: A, B compact, A∩B connected or empty, neither separates a from b ⇒ A∪B does not | 1.1, 21.2 | **fits** [ax] | `QZ.CA.Topo.janiszewski`, Proofs/Complex/TopoJaniszewski.lean:34; Eilenberg's criterion by logarithms: TopoEilenberg.lean `hasLogOn_of_not_separates` [ax], `not_separates_of_hasLogOn` |
| Jordan curve in ℂ: exactly two components, one bounded, each with the whole curve as boundary | 01b, 8.1, 11.5, 12, 15.4, 21, 24.7, 27 | **fits** [ax] | `IS.jordan_curve_components`, Foundations/Topology/Jordan/Complex.lean:83; curve = `LQGMetric.JordanMap.IsJordanCurve` |
| the same on S² | same | bridge ≈ 60 | move a point off the curve to ∞; IGB `SphereTopology.toPole` is the homeomorphism of `Sph = OnePoint ℂ` |
| an embedded closed arc does not separate the plane | 01b, 11.5, 21, 24.7 | **fits** [ax] | `IS.Foundations.Jordan.arc_not_separates` with hypothesis `BrouwerFPT`, which is proved: `….Jordan.Brouwer.brouwerFPT` (Brouwer.lean:475) |
| Schoenflies: a homeomorphism h of ℂ with h(∂𝔻)=Γ, h(𝔻)=inside, h(0)=p | 01b, 12, 21.1, 24.7, 27 | **fits** [ax] | `IS.schoenflies_plane`, Schoenflies/Plane.lean:153; exterior: `….Schoenflies.schoenflies_exterior` |
| every homeomorphism of the circle extends to the closed disk (radially) | 01b, 12.2, 21.1 | **fits** [ax] | `IS.Foundations.Schoenflies.alexander_trick`, Schoenflies/Radial.lean:105 |
| crosscut: the open part of an arc in a Jordan domain gives exactly two domains with the expected boundaries | 01b, 11.5, 21.1, 24.7 | fits / bridge ≈ 50 | IS Topology/ThetaCurve.lean (three arcs with the same ends; `exists_arcInt_subset_jordanIn`:338, complement of the theta curve :536) |
| local straightening of a simple path at an interior time | 01b, 21.1, 24.7 | bridge ≈ 150 | crosscut + Schoenflies on both halves + `alexander_trick`, exactly as in 01b |
| locally connected boundary: images of locally connected compacta | 16.2, 27 | **fits** | `IS.locallyConnectedSpace_range`, PathComplement/Torhorst.lean:56 |
| deformation of loops, winding number: homotopic loops in ℂ∖{0} have the same degree | 8.1, 15.4, 19, 24, 25 | **fits** [ax] | `QZ.CA.Topo.loopDeg_homotopy`, Proofs/Complex/TopoDegree.lean:151 |
| injective holomorphic maps keep the winding number (argument principle) | 25, 19 | bridge ≈ 120 | f(z)−f(p) = (z−p)·g(z), g without zeros on a simply connected domain ⇒ g has a logarithm (`IS.exists_differentiableOn_exp_eq_of_isSimplyConnected`, SimplyConnected.lean:111) ⇒ degrees agree. No argument principle needed |
| Baire in complete metric and in locally compact spaces | 12.1, 21.2 | **fits** | M `dense_iInter_of_isOpen`, instances `BaireSpace` |
| compact totally disconnected sets do not separate a disk | 21.2 | proved in the text | needs only Jordan curves; ≈ 250 |
| Hausdorff limit of connected compacta is connected | 21.2, 27.4 | **missing**, small | B9 |
| `NonemptyCompacts X` is compact metric for compact X | 27.4, 26.1, 21.2 | **fits** | M Topology/Sets/VietorisTopology.lean:1026 and `Metric.NonemptyCompacts` |
| proper continuous surjection is a quotient map; finite parts | 23.3, 23.4, 27 | **fits** | M `IsClosedMap.isQuotientMap`, `IsProperMap.isClosedMap` |
| Hausdorff quotient of a compact metric space is metrizable | 1.1, 27, 35 | **missing**, small | B9 (only *open* quotient maps in Topology/Bases.lean:1141) |
| proper metric space X ⊂ [0,1]^ℕ by x ↦ (e^{−d(x,x_j)})_j, closure = one-point compactification | 27.4 | **missing**, small | B9 |
| one-point compactification of the open disk = S² | 1.3 | **fits** | M `onePointEquivSphereOfFinrankEq` (used in IGB/SphereTopology.lean:29) and `ℂ ≃ₜ ball` |

## A2. Complex analysis

| Theorem in the form used | Where | State | Name, file, remark |
|---|---|---|---|
| Riemann map, normalized at an interior point, unique | everywhere | **fits** [ax] | `IS.exists_isConformalBijection_ball`, Foundations/Complex/RiemannMap.lean:113; unique: :149; onto ℍ: Torhorst.lean:68. Simple connectivity = M `IsSimplyConnected` |
| Jordan domain: the Riemann map extends to a homeomorphism of the closures | 01b, 11.5, 12.2, 16.2 | **fits** [ax] | `LM.JordanMap.jm_jordan_closedDisc_extension'`, Complex/JordanMapCurve.lean:158 |
| locally connected boundary ⇒ continuous extension (Milnor 16.5, 16.6) | 5, 16.2 | **fits** [ax] | `IS.exists_continuousOn_extension_of_ulc` (PathComplement/Basic.lean:155, domains in ℍ cut by a compact set); bounded domains: `IGB.SphereRiemann.extended_of_conformal` (:453) [ax] |
| uniform convergence up to the boundary with one common modulus of connectedness (Pommerenke 2.4) | 11.5, 16.2, 26.1 | **fits** [ax] | `IGB.ExtPommerenke.cor_2_4`, ExtPommerenke.lean:150 |
| Carathéodory kernel theorem, both directions | 11.5, 22, 26.1 | **fits** [ax] | `IS.kernel_convergence_iff`, Foundations/Complex/Kernel.lean:366 |
| Montel for sequences bounded on compacta | 11.5, 22.2, 26.1 | **fits** [ax] | `QZ.CA.montel`, Proofs/Complex/BasicsMontel.lean:138 |
| Hurwitz: limits of injective maps are injective or constant; zeros persist | 11.5, 22, 26.1 | **fits** [ax] | `QZ.CA.hurwitz_injOn`, `QZ.CA.hurwitz_eventually_exists_eq`, BasicsHurwitz.lean:138, :38 |
| Schwarz reflection across ℝ | 11.5, 14, 17, 22 | **fits** [ax] | `QZ.CA.exists_reflection_extension`, BasicsReflection.lean:37 |
| \|a₂\| ≤ 2 | 01b, 6.1, 7.2, 14.2 | **fits** [ax] | `IGB.KoebeBieberbach.secondCoeffBound_of_exterior` applied to `IGB.KoebeAreaBound.norm_first_exterior_coefficient_le_one` (form ‖f''(0)‖ ≤ 4 for f(0)=0, f'(0)=1) |
| Koebe 1/4 | 6, 7, 14, 22 | **fits** [ax] | `IGB.KoebeAreaBound.ball_subset_image_quarter` (:243) |
| sharp distortion: \|(1−\|z\|²)f''/f' − 2z̄\| ≤ 4 and (1−r)/(1+r)³ ≤ \|f'(z)/f'(0)\| ≤ (1+r)/(1−r)³ | 01b, 6.1, 7.2, 14.2 | bridge ≈ 120 | from \|a₂\| ≤ 2 by the disk automorphism and radial integration. With a non-sharp exponent it is there: `QZ.CA.Koebe.distortion_le_norm_deriv`, KoebeDistortion.lean:294. **6.1 and 14.2 need only some power**, so take that one |
| area theorem Σ n\|c_n\|² ≤ 1 for f(z)=z+c₀+Σc_n z^{−n} injective on \|z\|>1; then \|a\| ≤ diam A ≤ 4\|a\|, \|b−v\| ≤ 2\|a\| | 22, 23.3 | exact form **missing, not needed** | up to constants **fits** [ax]: `IGB.KoebeAreaBound.exterior_estimates` (constants 4 and 5). the reading of Section 23 checked for Section 23 that constants do not matter; for Section 22 its reader should say. Proof: B6 |
| Harnack in a disk, ratios 3 and 3/2 | 6.3 | **fits** [ax] | `IGB.N25_6Fin.harnack_im` (1/3 on the half disk); with factor (1−t)/(1+t): `IGB` N20_1.lean:25 `harnack_re`, which gives 3/2 at t = 1/5 |
| Poisson kernel of ℍ = exit law of planar Brownian motion | 2.6, 24 | **fits** [ax] | `IS.IsPlanarBrownian.map_re_exitPoint_H`, Foundations/Brownian/HalfPlane.lean:377 |
| conformal invariance of harmonic measure | 2.6, 24 | **fits** | `IS.PrimeEnd.harmonicMeasure_eq_map_pullback`, Foundations/Harmonic/HarmonicMeasure.lean |
| Weyl's lemma; ACL + weak Cauchy–Riemann ⇒ holomorphic | 12.1 | fits / bridge ≈ 100 | `LM` Field/MarkovWeyl3.lean:205; removability used in 12.1 is `QZ.JS.ae_removable_doubledHull'` (Proofs/Thm14/OptB.lean:46) and QZ Proofs/Complex/JSShadowACL7.lean:137 |
| isolated points are removable | 16.2, 17 | **fits** [ax] | harmonic: `IGB.N80GreenDisk.harmonicAt_removable`; holomorphic: M `Complex.differentiableOn_update_limUnder_of_bddAbove` |
| automorphisms of 𝔻, of ℍ, of ℂ; injective holomorphic sphere map is Möbius | 16.2, 23.3, 26.1 | 𝔻 and ℍ **fit** [ax], ℂ and sphere bridge ≈ 120 | `IS.exists_eqOn_mul_diskMobius_of_isConformalBijection`, `IGB.N1_1.affine_of_aut_H`. For ℂ: 1/(f(z)−f(0)) at ∞ is bounded ⇒ f polynomial of degree 1 |
| uniformization of a topological sphere with conformal atlas (Milnor 1.1) | 16.2, only 22-zip line 540 | **missing, not needed** | B5 |

## A3. Measures and descriptive set theory

| Theorem in the form used | Where | State | Name, file, remark |
|---|---|---|---|
| Lusin–Souslin: injective Borel image is Borel | 5, 23.3 | **fits** | M `MeasurableSet.image_of_measurable_injOn` |
| analytic sets are universally measurable | 2.3 | **fits** [ax] | `IS.analyticSet_uMeasurableSet`, Foundations/Measure/AnalyticUniversal.lean:54 (also "∃ over a standard Borel parameter") |
| measurable choice (Jankov–von Neumann) | 12, 16, 27.4 | **fits** [ax] | `SCC.Selection.analytic_uniformization`, Selection/JVN.lean:286 |
| regular conditional laws, disintegration | everywhere | **fits** | M `condDistrib`, `Measure.condKernel`; a.e. statements: `IGB.CondKernelAe` [ax] |
| conditionally independent copies which agree a.s. ⇒ function of the condition | 3.3, 12.2, 16.2, 23.3, 26 | **fits** [ax] | `LM.aeDeterminedSigma_of_condIndepEv_of_ae_eq`, Prob/CondIndepDetermined.lean (σ-algebra form); to a Borel map: `IGB.AeFactor.exists_factor`, `ae_factor` [ax] |
| closed relations survive weak limits of couplings | 6.3, 11.6, 24 | **fits** [ax] | `IGB.CoupledOn.coupledOn_of_tendsto`, CoupledMix.lean |
| maximal coupling, gluing in total variation | 24, 26 | **missing**, small | B9; gluing alone: M `condDistrib` + `compProd` |
| Scheffé | 24 | **fits** [ax] | `IGB.N81_3Fin.scheffe` (limit density 1; general limit by dividing) |
| continuity of translation in L¹ | 23.4, 31.1 | bridge ≈ 60 | dense: M `MemLp.exists_hasCompactSupport_…`, then uniform continuity |
| ergodicity of the integer shift of Brownian increments | 16.2 | bridge ≈ 80 | shift-invariant event is approximated by a cylinder event A; A and its far shift are independent ⇒ P(E)=P(E)². M has no shift theorem |

## A4. Brownian motion and stochastic calculus

| Theorem in the form used | Where | State | Name, file, remark |
|---|---|---|---|
| strong Markov, law form, independent extra information at time 0 | everywhere | **fits** [ax] | `QZ.StrongMarkov.map_restrict_smPath_eq`, Proofs/Probability/StrongMarkov.lean:261 (filtration only needs independence of the future) |
| reflection principle, killed kernel p(y−x)−p(y+x) | 1.2, 2, 4 | bridge ≈ 150 | from the row above. LM KilledHeatRefl2.lean:68 has it for the bridge only |
| B_t/t → 0; all large times | 01b, 4, 24 | **fits** | BM `IsBrownianReal.tendsto_div_id_atTop`; QZ Proofs/Probability/BMLLN.lean |
| Blumenthal 0–1 | 2.5, 27.1 | **fits** [ax] | BM `ProbabilityTheory.IsBrownianReal.indep_zero`; `IGB.ExtMillerWu.natFilt_zero_one`; with null sets: `IGB.N24_3.brownian_completed_germ_zero_one` |
| Kolmogorov 0–1 | 16.2, 24 | **fits** | M `measure_zero_or_one_of_measurableSet_limsup_atTop` |
| planar Brownian motion misses points | 1.2, 2.3, 22.2 | **fits** [ax] | `IS.IsPlanarBrownian.ae_ne_of_ne`, Foundations/Brownian/Polar.lean:120 (from another point; from the point itself: start at rational times) |
| Dambis–Dubins–Schwarz | 2.6, 16.1 | **fits** [ax] | `IGB.N1_1.brownian_of_timeChange` + Lévy; `IS.ZhanGT4.isFilteredBrownianReal_timeChange` (clock with speed ≥ c > 0) |
| conformal invariance of Brownian paths up to exit | 2.6 | bridge ≈ 300, **not needed** (the reading of Sections 1 and 2 replaces the conformal construction in 2.6 by scaling) | Itô on Re f, Im f stopped in compact subdomains, then the row above for ℝ². The needed *planar* time change is not there |
| Itô formula in several dimensions | 2.6, 7, 10, 14, 16.1 | **fits** [ax] | `IGB.Semimart.ItoData.martingale_itoProc` (bounded coefficients, F ∈ C³; localize with SemimartStop.lean); one-dimensional with stochastic integrals: MF Ito/ItoFormula*.lean |
| Lévy's characterization | 01b, 7 | **fits** [ax] | MF `MathFin.LevyCharacterization.isBrownianReal_of_localMartingale` |
| Girsanov, bounded drift / bounded energy, with E Z² ≤ e^A | 01b, 7, 11, 13, 15, 20 | **fits** [ax] | `IGB.N6_1.girsanov_energy` (N6_1Gir.lean:593); equivalent measure: `IGB.ChartGirs.exists_girsanov` |
| continuous martingale of finite variation is constant | 10.1 | **fits** | IGB SemimartItoE.lean `ae_eq_of_martingale_sq` |
| optional stopping, Doob's L² inequality | 2, 27, 32 | **fits** | BM StochasticIntegral/OptionalSampling, DoobLp; right-continuous: IS Stochastic/Martingale/OptionalSampling.lean:570. **Right-continuous paths suffice, so this serves for jump processes too** |
| Bessel processes of dimension δ=1+2c > 1: existence, pathwise uniqueness, comparison, zeros | 4, 7, 11.7, 15 | **fits** | IS Stochastic/Bessel/{Existence,Uniqueness,Comparison}.lean; `IsBesselPath.le`; zeros: IGB BesselRec.lean |
| norm of 3-dim. Brownian motion = Brownian motion conditioned to stay positive, kernel (y/x)(p(y−x)−p(y+x)); with drift | 1.2, 2.6, 4.1, 24, 26 | **missing**, small | B7 |
| occupation of the 4-dim. heat kernel = C\|y\|^{−2}, \|U_t\| → ∞ in dimension 4 | 2.6 | **missing**, small | B7 |
| Jacobi processes: martingale problem, uniqueness, stationary law | 16.1 | **fits** | IS Spec/Sec2/Jacobi (`IsJacobiMP`), WangWu/SeedJacobi.lean |
| Kolmogorov–Chentsov | 19.3, 6.1 | **fits** | BM Continuity/KolmogorovChentsov.lean |
| continuous process with stationary independent increments is Gaussian | 19.3, 2.4 | **fits** [ax] | `IGB.ContinuousLevy.continuous_levy_gaussian`, ContinuousLevy.lean:841. This replaces the semigroup of characteristic functions in 19.3 |

## A5. Weak convergence, Gaussian fields, chaos

| Theorem in the form used | Where | State | Name, file, remark |
|---|---|---|---|
| Prokhorov, subsequences | 11, 24, 26 | **fits** [ax] | `IS.Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet`; countable products: :91 |
| Skorokhod representation on a Polish space | 11.6, 24, 26 | **fits** [ax] | `LM.DFGPS.L217.exists_skorokhod_representation_sb` (converges everywhere) |
| Portmanteau, continuous mapping | 11, 24, 26 | **fits** | M Measure/Portmanteau.lean |
| tightness in C([0,∞), closed disk) from a modulus in probability | 24.10 | bridge ≈ 120 | model: `LM` LFPP/Tight.lean:151 (compact X×X → ℝ); IGB N73_1FinPath.lean:127 |
| measures of bounded mass on a compact metric space: compact, metrizable | 26.1 | bridge ≈ 60 | normalize and use Prokhorov on [0,C] × X |
| Kahane, convex F and x^q, q ≤ 0 or q ≥ 1 | 3.1 | **fits** [ax] | `LM.Kahane.kahane_convexity`, `kahane_convexity_rpow` |
| Kahane, concave x^q, 0<q<1 | 6.3, 30.1 | **fits** (tested) | apply `kahane_convexity` to F = −x^q: a test file, `kahaneFun_neg_rpow`, 35 lines, passes the check |
| chaos in dimension 2: existence a.s. along dyadic radii, no atoms | 3.1, 5 | **fits** on ℍ [ax] | `QZ.AreaExist.ae_isVagueLimitOn_qAreaMeasure`; other domains: see the library map |
| chaos on the line: existence | 3.1 | **fits** on ℝ=∂ℍ [ax] | `QZ.BdryExist.ae_isVagueLimitR_qBoundaryMeasure` |
| independence of the regularization (Berestycki 1.1) | 3.1, 23.5 | bridge ≈ 400 | not there in general. Text needs circle against smooth radial averages: L² comparison as in 23.5 plus truncation |
| moments in dimension 2: all q<0 and 1<q<4/γ² | 4, 6.3, 31 | **fits** as uniform bounds for sums [ax] | `LM.DGMC.LogCorr.exists_uniform_moment`, `exists_uniform_neg_moment` for every log-correlated family on the unit square |
| moments on the line: 0<q≤1, and 1<q<4/γ² (Rhodes–Vargas 2.11, d=1) | 3.1, 4, 6.3, 31 | q ≤ 1 **fits** [ax]; 1<q≤min(2, 4/γ²) **fits** [ax]; q>2 bridge ≈ 500 | `QZ.FracMom.lintegral_qBoundaryMeasure_rpow_le`; `QZ.GMCMoments.innerMomentStmt_holds`; q>2 (only for γ²<2): repeat LM GMCMomentPos2 on a dyadic interval |
| Cameron–Martin; Palm/Campbell for chaos; H^{−ε} regularity | 3.4, 12.1, 15.4, 30.1 | **fits** | QZ Proofs/Probability/CameronMartin.lean, Proofs/LQG/PalmFormula.lean; IS Spec/Sobolev/GFFRegularity.lean; details in the library map |

## A6. SLE

| Theorem in the form used | Where | State | Name, file, remark |
|---|---|---|---|
| Beffara Prop. 4: P(dist(z,η)<ε) ≍ (ε/y)^{1−κ/8}(sin arg z)^{8/κ−1}, 0<κ<8, ε<y/2 | 8.2, 12.1, 30.1 | **fits** [ax] | `IGB.ExtBeffara.one_point`, ExtBeffaraOnePoint.lean:201 (both bounds). 30.1 with K<8 is covered |
| dimension min(2,1+κ/8), zero area | 8.2, 15.4, 16.2 | **fits** [ax] | `IGB.ExtBeffara.dimH_trace` |
| covering numbers ≤ 2^{n·d'} for d' above the dimension | 15.4, 16.2 | **fits** [ax] | `IS.Dimension.ae_dimH_sleTrace_inter_H_le`, second half |
| inverse maps Hölder at fixed times, κ<4 (Rohde–Schramm 5.2) | 12.1 | **fits** [ax] | `QZ.RS.revMapHolder`: for the reverse map at a fixed time on a box up to ℝ; to the forward inverse by time reversal of the driver ≈ 60 |
| trace, transience | everywhere | **fits** [ax] | `IS.ae_tendsto_norm_sleTrace_of_pos` (κ>0) |
| Schramm–Wilson, change of target | 11.7, 15.1 | **fits** before the target interval is swallowed [ax] | `IS … retargetEvolutionStatement`, Spec/Zhan/TargetChangeProcessBrownian.lean:247. Beyond a collision: to be checked by the readers of 11 and 15 |
| two orders of a pair of flow lines (Yu 2.1) | 15.1 | **fits** [ax] | `IGB.ExtYu.prop_2_1`, ExtYuFull.lean:109, any ordered word |
| reversal of SLE_k(ρ₁;ρ₂), forces at 0± | 15, 20 | **fits** [ax] | `IGB … adjacent_reversal`, N14_1FinTrcTrbMap.lean:150 (all ρ>−2) |
| reversal, one force on one side **away from the start**: absolute continuity (Zhan 2022 Thm 1.1(I)) | 15.1 | **fits** [ax] | `IGBlueprint.n6_5` (S06.lean:58): for a legal word with at most one force on each side the reversed law is the normalized tilt of `chordal k w.check`. Found by the reading of Sections 14 to 16 and the map of Imaginary Geometry; I ran the axioms |
| whole-plane reversal, not colliding (Zhan 2015, 6.5) | 13.2 | **fits, proved in the final commit of the library** | `IGBlueprint.n74_2` (S74Reversal.lean:31; 0<q<4, ρ ≥ `avoid q`). |
| Minkowski content of chordal SLE (Lawler–Rezaei) | 23.5, 23.6 only | **missing**, largest of all | B3 |
| KPZ, exponents of Lawler–Schramm–Werner, Holden–Sun, Schramm–Sheffield | remarks at 15.4, 22, 23.5 | **not needed** | comparisons only |

## A7. Poisson and Lévy

Nothing in Mathlib or the libraries except the Poisson law on ℕ (M `poissonMeasure`, sums of independent ones) and a finite "soup" on a countable
set (`SupercriticalLQGUniqueness` B2/QPos/P2Soup.lean). Common word of the project: `MoT.Lev.IsPoisson` (lean/MoT/LevBasic.lean:112). the reading of Sections 1 and 2 (nodes B1a–B6, C9) and the reading of Sections 27 and 28 (F1–F8) cut the same matter into nodes. BM has càdlàg definitions (StochasticIntegral/Cadlag.lean).

| Theorem in the form used | Where | State | Proof |
|---|---|---|---|
| Poisson measures: existence for σ-finite intensity, void probability, Laplace, Mecke, mapping, marking, thinning, tilt e^{−N(f)}, compensation | 2.1–2.6, 4, 6.3, 8, 9, 14, 24, 27, 29, 32–35 | **missing** | B2 |
| vector of counting processes, stationary independent increments, unit jumps, never two at once ⇒ independent Poisson | 2.1, 2.2, 8, 32.1 | **missing** | B2(h) |
| Poisson strong law: δ^β #{jumps>δ up to v} → v/Γ(1−β) | 2.1, 29.2 | **missing** | B2(i) |
| range of a stable subordinator | 2.1 | **missing** | proved in the text from B2 |
| Lévy triplet, Lévy–Itô | 2.1, 2.4 | **missing, not needed** | B2(h) and B4(d) |
| spectrally positive p-stable, 1<p<2: existence, exponent λ^p, càdlàg, strong Markov, recovery from jumps, reversal at a fixed time, no atoms, first passage | 2.4, 27, 29, 32 | **missing** | B4 |

---

# Part B. The missing ones

## B1. Moore's theorem (≈ 4000; the reading of Sections 1 and 2 says 4000–8000)

*Form.* ~ closed on S², classes connected with connected complement, not one class ⇒ Y = S²/~ is homeomorphic to S². π : S² → Y.
The argument follows V. Timorin, *Moore's theorem* (`paper/refs/moore.txt`); homology there is replaced by logarithms, which the library has.
The nodes are the separate task on topology's; here is what each step rests on.

1. **Y** is compact, Hausdorff, connected, locally path connected (M `Topology.IsQuotientMap` instances), metrizable (B9b). π is closed with connected
   fibres, so π⁻¹ of a connected set is connected, and the components of Y∖K are the images of those of S²∖π⁻¹K, K closed. ≈ 150.
2. **Janiszewski in Y.** Put the pole of S² in the complement of π⁻¹(A∪B), away from the two points; apply `QZ.CA.Topo.janiszewski`; then 1. ≈ 120.
   *Consequence:* arcs do not separate (halve the arc; the halves meet in one point; in the end a tiny piece lies in a small neighbourhood of a point
   that does not separate). ≈ 100.
3. **Borsuk's lemma.** K ⊂ ℂ compact, ℂ∖K connected, f : K → ℂ* continuous ⇒ f = e^L on K, L continuous.
   *Proof.* Extend f continuously to ℂ (Tietze); it has no zero on the union N of the squares of a fine grid which meet K. Let R be a big square of the
   grid. *Claim:* for every union N ⊂ R of closed grid squares and F : N → ℂ* there are integers n_b, b running over the centres of the squares of R not in N,
   such that F·∏(z−b)^{n_b} has a logarithm on N. Induction on the number of missing squares. None missing: R is convex. Otherwise take a missing square s
   with centre b. Extend F from ∂s∩N to ∂s without zeros, edge by edge (ℂ* is path connected). Let n be its degree on ∂s. F·(z−b)^{−n} has degree 0
   on ∂s, so a logarithm there, which extends to s (Tietze). So F·(z−b)^{−n} extends without zeros to N∪s; apply the induction hypothesis.
   Now each b is outside K, which does not separate it from ∞; so z−b has a logarithm on K (`IGB` N29_6Early.lean `hasLogOn_of_mem_unboundedComp`, `hasLogOn_far`). ∎ ≈ 350.
4. **Two connected closed sets A, B in S² with A∩B = P ⊔ Q, P, Q closed and nonempty: A∪B separates.**
   *Proof.* Suppose S²∖(A∪B) is connected and nonempty, with the pole in it. Take u : A → [0,1] continuous, 0 on P, 1 on Q; f = e^{2πiu} on A, f = 1 on B.
   By 3, f = e^L. On B, L = 2πi m; on A, L = 2πi(u+n). On P: m = n; on Q: m = n+1. Contradiction. (The case A∪B = S² is not treated; it does not occur
   in 5: a circle minus two points is disconnected, but Y minus two points is connected by 2, so a simple closed curve is not all of Y.) ∎ ≈ 120.
5. **Jordan's theorem in Y.** A simple closed curve J separates by 4 (two arcs). The frontier of each component is J, because a component with smaller frontier would be
   cut off by an arc. *At most two components:* suppose U, V, W are three. Join two points p, q of J inside U by an arc c (accessible points are dense in J, by local path
   connectedness). J = A₁∪A₂ with ends p, q. V∪W∪(A₂ without ends) is connected and misses A₁∪c; likewise with A₂∪c. The two sets meet in c, connected. By 2, J∪c does
   not separate V from W. Contradiction. ∎ ≈ 350.
6. **Small Jordan curves.** x ∈ O open, y ∉ O ⇒ a simple closed curve in O separates x from y.
   *Proof.* Take a compact S ⊂ O∖{x} which separates x from y. Cover S by finitely many connected open W_i ⊂ O with π⁻¹W_i inside a disk that misses two chosen points a ∈ π⁻¹x,
   b ∈ π⁻¹y, and choose compact W_i' ⊂ W_i which still cover S. Only finitely many components of W_i∩W_j meet W_i'∩W_j'; choose a point in each. H_i ⊂ W_i: a finite tree
   through the chosen points of W_i. H = ∪H_i. If H did not separate, (z−a)/(z−b) would have a logarithm on π⁻¹H; it has one on each π⁻¹W_i; fit the constants
   along H_i; the logarithms then agree on the relevant components, so one on π⁻¹S results and S would not separate. So the finite graph H separates.
   Take a subgraph Γ, minimal among those that separate. It is not a forest (2: glue at points). Let C be a circle in Γ and e an edge of it. Γ∖e does not separate; if C did not either,
   then, as (Γ∖e)∩C = C∖e is an arc, Γ would not separate by 2. So C separates. ∎ ≈ 600.
7. **From here to the homeomorphism:** Timorin Sections 2–4 (extension property, bump lemma, grids subordinate to a covering, nested cells), or the separate task on topology's way (tilings refined alternately in Y and
   in S²; both spaces have properties 1–6). ≈ 2000–2500. That a path contains an arc: Timorin 2.5, ≈ 250.

## B2. Poisson random measures (≈ 1500)

M σ-finite on a standard Borel space S. E = expectation.

(a) *Existence.* M = ΣM_j with M_j finite. K_j Poisson(M_j(S)), points i.i.d. of law M_j/M_j(S), all independent; N = ΣΣδ. ≈ 350.
(b) *Laplace.* E e^{−N(f)} = exp(−M(1−e^{−f})), f ≥ 0 measurable. One finite M_j: sum over K_j. Then product and monotone convergence. With f = Σt_i1_{A_i}: the counts are
independent Poisson; the law of N is unique; restrictions to disjoint sets are independent; images and superpositions are Poisson. ≈ 300.
(c) *Mecke.* E∫H(x, N−δ_x)N(dx) = ∫E H(x,N)M(dx), H ≥ 0. For finite M: Σ_n e^{−m}m^n/n! · n · (one point fixed) = m·Σ_{n≥1}e^{−m}m^{n−1}/(n−1)!. In general apply this to N_j with the
rest frozen and sum over j. ≈ 200.
(d) *Compensation.* On (0,∞)×S, if H(t,x,N) depends on N only through N|_{(0,t)×S}, then H(t,x,N) = H(t,x,N−δ_{(t,x)}), so (c) gives E∫H dN = E∫H dM. **No predictable σ-algebra is needed.** Also
Var N(f) = M(f²), and N(f1_{(0,t]})−tM(f) is a martingale. ≈ 120.
(e) *Marks.* M(dx)K(x,dy): given the projection, the marks are independent with laws K(x,·): compare Laplace functionals. ≈ 200.
(f) *Tilt.* If M(1−e^{−f}) < ∞, then under e^{−N(f)}/E e^{−N(f)} N is Poisson with intensity e^{−f}M: exp(−M(1−e^{−f−g})+M(1−e^{−f})) = exp(−∫e^{−f}(1−e^{−g})dM). ≈ 60.
(g) *Random label.* Poisson on (0,∞)×S, σ a stopping time of the label: the points after σ are independent and Poisson: approximate σ from above by dyadic times. ≈ 150.

**(h) Counting processes with stationary independent increments are Poisson, without Lévy–Khintchine.** C = (C¹,…,C^r) with values in ℕ^r, C_0 = 0, right-continuous, nondecreasing, stationary independent increments, unit
jumps, never two components at once. Then the C^i are independent Poisson processes.
*Proof.* Divide (0,1] into n equal cells. e_n, b_n, p_n^i: probabilities that a cell has no jump, at least two, exactly one and of type i.
(1) P(no jump in (0,1]) = e_n^n =: e^{−λ}. It is positive: otherwise e_n = 0 for all n, every cell has a jump, and C_1 is infinite. So e_n = e^{−λ/n}.
(2) Almost surely the finitely many jumps are at different times, so for large n no cell has two: (1−b_n)^n → 1, hence n b_n → 0.
(3) The same as (1) for C^i alone: P(C^i does not jump in a cell) = e^{−λ_i/n}, so |p_n^i−(1−e^{−λ_i/n})| ≤ b_n and n p_n^i → λ_i.
(4) For z_i ∈ [0,1]: E∏z_i^{C_1^i} = (1−Σp_n^i(1−z_i)+O(b_n))^n → ∏e^{−λ_i(1−z_i)}. At time s ∈ ℚ, then for all s: rate sλ_i. Independent increments finish it. ∎
*Consequence:* a random point set on (0,∞)×S with stationary independent increments, finite on (0,t]×S_j for some S_j ↑ S, with distinct labels, is Poisson with intensity dt⊗n: apply this to disjoint A_i, then π–λ. ≈ 300.

(i) *Strong law.* Intensity dv⊗β/Γ(1−β)x^{−1−β}dx; the number of jumps > δ up to v has mean and variance vδ^{−β}/Γ(1−β). Along δ_j = j^{−2/β} Chebyshev is summable; between them use
monotonicity and δ_{j+1}/δ_j → 1. So δ^β·# → v/Γ(1−β). ≈ 100.

## B3. Minkowski content of SLE_k, k < 4 (Lawler–Rezaei). the reading of Section 23's guess: 10,000–20,000

*Used only by 23.5 and 23.6.* Needed: for chordal SLE_k in ℍ, d = 1+k/8, the limit of ε^{d−2}·area(ε-neighbourhood of η[s,t]) exists for all rational s<t at once and is m(η[s,t]) for a diffuse measure m of full
support; E m(Γ)² ≤ C2^{−dn}∫_Γ G on dyadic squares Γ of side 2^{−n}.
**I have no short proof, and I do not claim one.** The paper needs the Green function (the library has the one-point bound up to constants, not the asymptotics), the two-point estimate, and an L² argument with
quantitative independence between scales. Options:
1. **23.5 and 23.6 are left out of the project** (decided on 24 December).
2. *Idea, not worked out:* the natural measure as the conditional mean of quantum length given the curve, divided by the deterministic density of the field (Benoist, `paper/refs/benoist.txt`). Existence, no atoms and full support would
   then come from the length measure of the zipper library. But this does not show that m *is* the Minkowski content, which 23.6 speaks about. So it helps 23.5 at most, with a changed statement.

## B4. Spectrally positive p-stable processes, 1 < p < 2 (≈ 1100)

Π(dz) = c_p z^{−1−p}dz, c_p = p(p−1)/Γ(2−p), so ∫(e^{−λz}−1+λz)Π(dz) = λ^p. N Poisson with intensity dt⊗Π.

(a) *Construction.* X^δ_t = Σ_{s≤t, z>δ}z − t∫_{z>δ}zΠ(dz). For δ_j = 2^{−j}, Doob: E sup_{s≤t}|X^{δ_{j+1}}−X^{δ_j}|² ≤ 4t∫_{δ_{j+1}<z≤δ_j}z²Π = O(2^{−j(2−p)}): summable after taking roots. So almost surely
uniform convergence on compacts; X is càdlàg, its jumps are the points of N. Independent stationary increments. E e^{−λX_t} = e^{tλ^p}: true for X^δ with the truncated integral; E e^{−2λX^δ_t} is bounded, so pass to the limit. ≈ 350.
(b) *Uniqueness.* E e^{−λX} = e^{tλ^p} for λ ≥ 0 fixes the law: E e^{−sX} is holomorphic on Re s > 0 and continuous up to Re s = 0 (|e^{−sX}| ≤ 1+e^{−λ₀X} for Re s ≤ λ₀). So any càdlàg process with stationary independent
increments and this exponent has the law of (a). *Hence its jumps are Poisson and it is a function of its jumps:* both hold for (a) and are statements about the law. **No Lévy–Itô.** ≈ 150.
(c) *Strong Markov* for right-continuous paths: dyadic times from above. ≈ 120 (model: `QZ.StrongMarkov.map_restrict_smPath_eq`).
(d) **2.4 without Lévy–Khintchine.** *Form.* Y = (Y¹,Y²) càdlàg, stationary independent increments, jumps on the two positive axes, never both at once, (Y_{ct}) ~ c^{1/p}Y, 1<p<2 ⇒ Y¹, Y² independent, spectrally positive p-stable.
*Proof.* The jumps are Poisson by B2(h), intensity dt⊗ν. Scaling: ν(cA) = c^{−p}ν(A), so ν is C_i z^{−1−p}dz on the axis i, and |z|²∧|z| is integrable. Let M be the compensated sum of *all* jumps as in (a). D = Y−M is continuous
with stationary independent increments, so for each θ, θ·D is Brownian motion with drift (`IGB.ContinuousLevy.continuous_levy_gaussian`): mean bt, variance σ²t. M is built from Y by an operation that commutes with scaling, so D has the scaling of Y:
bc = c^{1/p}b and σ²c = c^{2/p}σ². As p ≠ 1, 2: b = σ = 0. So Y = M; Yⁱ depends only on N on the axis i; these parts are independent. ∎ ≈ 350. (the reading of Sections 1 and 2, node C9, has another direct proof; one of the two suffices.)
(e) *Passage.* τ = inf{t : X_t ≤ −x}. No negative jumps: X_τ = −x. The martingale e^{−λX_t−tλ^p} is ≤ e^{λx} up to τ, and on τ = ∞ it tends to 0. So E e^{−λ^pτ} = e^{−λx}, that is E e^{−qτ} = e^{−xq^{1/p}}. ≈ 100.
(f) *No atoms.* |E e^{iθX_t}| = exp(−t|cos(πp/2)||θ|^p) is integrable, and P(X_t=a) = lim_T (2T)^{−1}∫_{−T}^{T}e^{−iθa}E e^{iθX_t}dθ = 0. ≈ 80.
(g) *Reversal.* (X_t−X_{(t−s)−})_{s≤t} ~ (X_s)_{s≤t}: equal at finitely many times, both càdlàg. ≈ 80.
(h) *β-subordinator, 0<β<1.* Z_v = sum of the jumps up to v in B2(i): E e^{−qZ_v} = e^{−vq^β} by B2(b); strictly increasing, unbounded. ≈ 120.

## B5. Uniformization of a sphere (Milnor 1.1)

Only at 22-zip, line 540, inside "Using the corrected reversal" (proof.tex 6746–7030). By the reading of Sections 14 to 16 these lines are not formalized: node 76.6 replaces them. So **nothing to do**, once 76.6 is importable.
If it were needed after all: ≥ 1000 lines, no proof given here.

## B6. Area theorem (≈ 200; only if exact constants are wanted)

f(z) = z+c₀+Σ_{n≥1}c_nz^{−n} injective on |z|>1. For r>1 the inside of f(|z|=r) has area π(r²−Σn|c_n|²r^{−2n}) ≥ 0 (Green and Parseval); r ↓ 1. The library has Green and the Fourier part for the first coefficient
(`IGB` KoebeAreaFourier.lean, KoebeAreaBound.lean); keep all terms instead of two.

## B7. Small Brownian facts

(a) *Norm of three-dimensional Brownian motion* (≈ 250). For |x| = r the density of |x+B_t| at ρ is, integrating over the sphere with u = cos of the angle,
(2πt)^{−3/2}2πρ²∫_{−1}^{1}exp(−(r²+ρ²−2rρu)/2t)du = (ρ/r)(p_t(ρ−r)−p_t(ρ+r)). It depends on x only through r, so the norm is Markov with this kernel: the kernel of Brownian motion killed at 0, multiplied by ρ/r. For all times at once:
product of kernels. With drift μ>0 conditioned to stay positive: factor sinh(μρ)/sinh(μr)·e^{−μ²t/2} instead of ρ/r, since P_x(no zero) = 1−e^{−2μx}.
(b) *Excursion* (≈ 250). On [s,t] ⊂ (0,T) the three-dimensional bridge of duration T has, relative to Brownian motion in ℝ³ from time s, the density p³_{T−t}(B_t)/p³_{T−s}(B_s); with (a) this gives the absolute continuity used in 1.2.
(c) *Dimension 4* (≈ 120). ∫_0^∞(2πt)^{−2}e^{−|y|²/2t}dt = 1/(2π²|y|²). |U_t|^{−2} is a positive supermartingale for t ≥ 1 with mean c/t, so it converges to 0: |U_t| → ∞.

## B8. Reversals of Zhan

Nothing to prove: `n6_5` for 15.1 (axioms clean). For 13.2 `n74_2`, as soon as the merged IG library can be imported.

## B9. Small general facts

(a) *Hausdorff limits of connected compacta are connected* (≈ 40). If K = A ⊔ B, nonempty compact at distance 3δ, then for large n K_n lies in the δ-neighbourhoods of A and B and meets both: not connected.
(b) *Hausdorff quotient Y of a compact metric X is metrizable* (≈ 60). q is closed. For finite unions U of sets of a countable basis of X the sets Y∖q(X∖U) form a countable basis: q⁻¹(y) compact, in some U ⊂ q⁻¹(O). Then Urysohn (M).
(c) *Proper X in the cube* (≈ 100). x ↦ (e^{−d(x,x_j)})_j, (x_j) dense: injective, continuous, every coordinate → 0 at ∞, and 0 is not in the image. So the extension to `OnePoint X` is a continuous injection of a compact space into a Hausdorff space.
(d) *Maximal coupling* (≈ 120). μ, ν with densities f, g relative to μ+ν; κ = (f∧g)(μ+ν), mass m. If m<1: (x,x)_*κ + (μ−κ)⊗(ν−κ)/(1−m) has marginals μ, ν, and the coordinates differ with probability ≤ 1−m.
(e) *Shift of ℤ on independent increments is ergodic* (≈ 80). E invariant; A depends on finitely many increments, P(E△A)<ε. A and its far shift are independent; P(E△θA)<ε. So |P(E)−P(E)²| ≤ 4ε.

---

# Part C. Size, and what can be avoided

| | Missing | ≈ lines | Used by | Can it be avoided? |
|---|---|---:|---|---|
| 1 | Minkowski content of SLE (B3) | 10,000–20,000 (the reading of Section 23) | 23.5, 23.6 | left out of the project |
| 2 | Moore (B1) | 4000 | 1.1, 1.3 | No: 1.1 is DMS 1.8. But 1.3 alone would need only the special classes (points and trees) |
| 3 | Poisson measures (B2) | 1800 | 2.1–2.6, 4, 6.3, 8, 9, 14, 24, 27, 29, 32–35 | No. General Lévy theory: yes, by B2(h) |
| 4 | Stable processes (B4) | 1350 | 2.4, 27, 29, 32 | No. Lévy–Khintchine and Lévy–Itô: yes, by B4(b), (d) |
| 5 | Uniformization (B5) | ≥ 1000 | 16.2 | **Yes**, already avoided by node 76.6 |
| 6 | Chaos independent of the regularization | 400 | 3.1, 23.5 | Partly: define every measure by circle averages and state chart rules for these |
| 7 | Boundary moments of order q>2 | 500 | where q>2 is used | Yes, if q ≤ 2 is enough there; readers of 3, 4, 6, 31 should look |
| 8 | Bessel-3, excursion, dimension 4 (B7) | 620 | 1.2, 2.6, 4.1, 24, 26 | No (a, b); (c) only for 2.6 |
| 9 | Conformal invariance of Brownian paths | 300 | 2.6 | **Yes** (the reading of Sections 1 and 2) |
| 10 | Area theorem with sharp constants (B6) | 200 | 22, 23.3 | **Yes**: other constants suffice in 23 |
| 11 | Facts of B9 together | 400 | 1.1, 16.2, 21.2, 24, 26, 27.4 | (c) perhaps: the reading of Sections 27 and 28 shortens 27.4 without measurability on spaces of continua |

Bridges marked in Part A come to about 2000 lines in addition. KPZ and the exponents in remarks are not needed at all.

# Part D. What was checked

* Axioms: files `T1`, `T2`, `T4` to `T8` in a test file (75 names), all compiled without error; every name marked [ax] is clean. **Not clean:** `n74_2`, `n74_3` in the tree used for the test; both are proved in the final commit of the library.
* `T3.lean`: concave Kahane, a complete small proof, passes.
* Statements were read in the sources; that they fit was judged by reading, not by applying them to the text's objects. Rows without [ax] deserve one `#print axioms` before use.
* The proofs in Part B are my own write-ups of standard arguments, checked by hand only. B3 and B5 have **no** proof here; B1 step 7 refers to Timorin.
