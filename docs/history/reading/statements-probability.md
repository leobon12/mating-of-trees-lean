# Definitions and statements of the probabilistic part in Lean

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

Nothing of the text is proved. The words are defined, the statements are written and compile, and the proofs are planned as nodes.
40 declarations have the body `sorry`: 21 for the numbers of the text, 19 for obligations and proof parts (section 2).

*The names in square brackets are the readings in `docs/reading/`; the letters after them are the pieces there.*

## 1. Files (`MoT/`, namespace `MoT.Lev`, all built)

| File | Lines | Content |
|---|---:|---|
| `LevBasic` | 145 | planar Brownian motion, Lévy and stable processes, filtrations, Poisson processes, marks, Wiener measure. No `sorry` |
| `LevRegen` | 137 | regenerative sets, gaps, local time and its inverses; 2.1, 2.2 |
| `LevCone` | 189 | sector, entrance density, cone excursion, ancestor-free times; 2.3 to 2.6, 1.13 |
| `LevDrift` | 64 | motion conditioned to stay positive; 4.1 |
| `LevTree` | 193 | looptree, line, circles, contour relation; 27.1, 27.2, 27.5 (stable part) |
| `LevRecord` | 90 | simultaneous minima; 24.1, 24.2 |
| `LevLadder` | 96 | excursions above the infimum; 32.1 |
| `LevOpen` | 50 | existence and uniqueness of the objects |
| `LevGood` | 127 | good paths ([Sections 27 and 28] 4.1), 2.2 with jumps ([Sections 1 and 2] B7, [Sections 29 to 35] L2), path and time from the jumps |
| `LevTests` | 163 | tests. No `sorry` |

Main words: `IsPlanarBM σ ρ Z P` (time `ℝ≥0`), `IsPlanarBM2` (time `ℝ`), `IsLevy`, `IsStable`, `IsAsymStable` (the paper's words), `IsPosStable p c`
(`E e^{-λX_t} = e^{ctλ^p}`), `IsPosStablePair`, `IsStableSub β c`, `IsIncrFilt`, `IsPoisson N M P` (the one word for a Poisson process), `markMeasure`,
`CondIndepMarks`, `IsRegen`, `IsLocalTime`, `GapClock`, `invR` (T_v), `invL` (T_{v-}), `gapLabels`, `gapMark`, `gapMarkD`, `ancFree`, `simMin`, `coneExc`,
`loopDist`, `Looptree`, `contour`, `contourRel`, `IsGoodPath`, `excRecord`, `ladderInt`.

## 2. Statements

| Text | Lean | File |
|---|---|---|
| 2.1 | `lemma_2_1`; uniqueness `localTime_unique` | LevRegen |
| 2.2 | `lemma_2_2` (continuous X, as in the text) | LevRegen |
| 2.3 | `lemma_2_3`, `lemma_2_3_gap` | LevCone |
| 2.4 | `theorem_2_4_le` (ρ ≤ 0), `theorem_2_4` (ρ > 0) | LevCone |
| 2.5, 2.6 | `lemma_2_5`, `lemma_2_6` | LevCone |
| 1.13 | `item_1_13` | LevCone |
| 4.1 | `lemma_4_1_last`, `lemma_4_1_zero` | LevDrift |
| 24.1, 24.2 | `lemma_24_1`, `lemma_24_2` | LevRecord |
| 27.1 | `lemma_27_1` | LevTree |
| 27.2 | `lemma_27_2`, `lemma_27_2_time` | LevTree |
| 27.5 | `lemma_27_5_stable`, with `bandJump_bij` | LevTree |
| 32.1 | `infSet_regen`, `lemma_32_1` | LevLadder |

These are 21 names.

The other 19:
- `simMin_regen`: the text states it before 24.1, without a number;
- the objects exist and are determined: `exists_poisson`, `exists_posStable`, `isAsymStable_iff`, `IsLevy.identDistrib`, `jumps_isPoisson`, `existsUnique_coneExc`;
- small facts: `isGap_iff`, `lintegral_entrance`, `bridgeLaw_mass`, `coneExc_limit` (agreement with the definition of Ang and Gwynne);
- parts for the proofs: `ae_isGoodPath`, `IsGoodPath.core`, `.geodesic`, `.disjoint`, `line_single`, `jumpClock`, `recovery`, `lemma_2_2_cadlag`.

`lemma_27_1_of_parts` puts 27.1 together from its parts; it has no `sorry` of its own.

## 3. Where a statement differs from the text

**Added or changed hypotheses**
1. *Filtrations.* Measurable null sets lie in `𝓕 0`, and "observed by time t" is meant up to null sets. The text says "usual augmentation" only in the prose ([Sections 1 and 2], G1). 2.3, 2.4, 2.6, 24.1, 24.2, 32.1 are stated for every filtration `IsIncrFilt`, which is more general.
2. *Marks* in 27.5 and 32.1 take values in a standard Borel space.
3. *`lemma_2_2_cadlag`* is not in the text; §32 needs it ("Repeat Lemma 2.2"). The marks of the disks are attached afterwards ([Sections 29 to 35], G1).

**Parts that are not covered**
4. **27.5** itself speaks of beaded quantum surfaces. Only the symmetry of the stable process is stated here. The surface form needs the draft of the surfaces.
5. **1.13** is stated for a Brownian motion with the covariance of 1.9 and 1.10. The item of the paper is this together with 1.9.

**Choices**
6. The observed process in 2.3 to 2.6 is Z = (L,R), not B = AZ.
7. The local time is normalized by `E e^{-qT_v} = e^{-v q^β}`. 32.1 is stated for this normalization with constant 1; the text only says "deterministic normalization". This is stronger than the text. It agrees with [Sections 29 to 35] L4.
8. `item_1_13` allows every positive multiple of the local time.
9. In 24.1 and 24.2 the integral against dℓ is an integral in the label. Convergence in total variation in 24.2 is stated for each finite family of windows.
10. `coneExc` is defined by its finite-dimensional densities (entrance, killed motion, exit).
11. 27.1: the geodesics are split off (`IsLooptreeCore`, `IsLooptreePath`), but both parts are still in `lemma_27_1`. The clause "least closed relation" is still a part of `lemma_27_2`. By [Sections 27 and 28] no later number uses the geodesics or that clause.

## 4. Tests

Proved in Lean, axioms only `propext`, `Classical.choice`, `Quot.sound`:
- `exists_isPlanarBM`: the Brownian motion exists for all σ > 0, -1 < ρ < 1, so 2.3 to 2.6 are not empty; `isIncrFilt_augFilt`: it has such a filtration.
- `isRegen_univ`: the extreme case F = [0,∞), β = 1, satisfies the hypotheses of 2.1; `isClock_id`, `gapLabels_id`: its clock is t, without gaps.
- `whiten_zero`, `expo_zero`: ρ = 0 gives the identity and p = 2. `expo_eq`: ρ = -cos(πk/4) gives p = 4/k.
- `isGoodPath_neg`: the path -t is a good path (its looptree is the line).

Numerical (a test file, ρ = 0.4 and -0.3; output in `num.txt`): the formula for U; the lifetime of the cone excursion computed in two ways, on both rays; the Laplace exponent λ^p with c_p = p(p-1)/Γ(2-p); the exponent p-1 of the undershoots in 32.1; the total mass 1 of the duration law in 4.1.

By reading only: ρ ≤ 0 in 2.3 and 2.4, d = 0 in 4.1, n = 0 in 24.2, equal jumps in `bandJump`. [Sections 1 and 2] read `LevBasic` and `LevRegen`, and [Sections 27 and 28] read `LevTree`, against the text; they found agreement. **`LevCone`, `LevDrift`, `LevRecord`, `LevLadder` and `LevGood` have had no second reader.** Existence of the stable and of the Poisson processes is still `sorry`, so that 27.1 to 32.1 are not empty is known only from the literature.

## 5. What exists

Every library name below was found in the sources or in the compiled index. I did not apply them, so whether each fits is judged by reading only.

| Subject | Names |
|---|---|
| Mathlib | `ProbabilityTheory.IsBrownianReal` (`.shift`, `.smul`, `.neg`, `indepFun_shift`), `HasIndepIncrements`, `IsGaussianProcess`, `IsCadlag`, `Function.leftLim`, `poissonMeasure`, `poissonMeasure_conv_poissonMeasure`, `strong_law_ae`, `Measure.ext_of_charFun`, `eqOn_complexMGF_of_mgf`, `IsStoppingTime` |
| Existence of Brownian motion | `QuantumZipper.BMExist.exists_isBrownianReal_stdP` |
| Strong Markov (real) | `QuantumZipper.StrongMarkov.isBrownianReal_smShift`, `.indep_smPath`, `.map_restrict_smPath_eq`, `dyadicTime` |
| Germ 0-1 law, long times | `QuantumZipper.GermZeroOne.isTrivialSigma_iInf_bmPast`; `QuantumZipper.BMLLN.ae_tendsto_div_atTop` |
| Williams (4.1, d > 0) | `QuantumZipper.Williams.williamsDriftDecomposition_holds`, `markov_fixed`, `strongMarkov_hit`, `lintegral_killed_fd_eq`, `lintegral_hatKill_eq_revKill`; words `hitLevel`, `lastPass`, `postLast` |
| Reversal | `QuantumZipper.Thm14FromThm13.isBrownianReal_revBM` |
| Planar Brownian motion | `InteractingSLE.IsPlanarBrownian` with `.martingale_dynkin`, `.integral_exitPoint_eq`, `.ae_exitTime_H_lt_top`, `.ae_ne_of_ne`; `poissonKernelH`, `map_re_exitPoint_H` |
| Girsanov | `InteractingSLE.Girsanov.isFilteredBrownianReal_girsanov`; `QuantumZipper.CameronMartin.map_tiltMeasure_path` |
| Bessel, local time of Brownian motion | `InteractingSLE` `Stochastic/Bessel`, `Stochastic/LocalTime`. Not needed for these numbers |
| Lévy's characterization | `MathFin.LevyCharacterization.isBrownianReal_of_localMartingale` |
| Continuous process with stationary independent increments | `IGBlueprint.Lib.ContinuousLevy.continuous_levy_gaussian` |
| Analytic sets | `IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic`; `InteractingSLE.analyticSet_nullMeasurableSet`; `QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet` |

**Missing in all allowed libraries:** Poisson point processes, subordinators, stable and Lévy processes, regenerative sets, looptrees, the killed kernel of a sector, Bessel I, Dynkin's formula with time dependence, strong Markov for pairs.


## 6. Nodes

I add no second plan. The statements belong to the nodes of the readers; sizes are their estimates of Lean lines, those with * are mine. One node is one worker, except where a cut is marked.

| Goal | Nodes, in order | Lines |
|---|---|---:|
| `exists_poisson`, Laplace, Mecke, marking | [Sections 1 and 2] B1a, B1b | 1,400 |
| Counts with independent increments are Poisson | [Sections 1 and 2] B2 | 500 |
| `lemma_2_1`, `localTime_unique`, `isGap_iff` | [Sections 1 and 2] B3, B4, B5, B6 | 2,900 |
| `lemma_2_2_cadlag`, then `lemma_2_2` | [Sections 1 and 2] B7 = [Sections 29 to 35] L2 | 700 |
| Sector: exit, kernel, consequences | [Sections 1 and 2] C0, C1, C2 (cut), C3 | 3,300 |
| `lemma_2_3`; `lemma_2_3_gap` | [Sections 1 and 2] C4, C5; C6 | 2,100 |
| `theorem_2_4_le`, `theorem_2_4`, `item_1_13` | [Sections 1 and 2] C8a, C8b (cut), C9, C11 | 2,400 |
| `lemma_2_6`, `existsUnique_coneExc` | [Sections 1 and 2] C10; from C3, C8b * | 500 + 400* |
| `coneExc_limit` | from C3 *; optional | 400* |
| `lemma_2_5` | [Sections 1 and 2] C7, C12; C12 optional | 900 |
| `lemma_4_1_last`, `lemma_4_1_zero`, `bridgeLaw_mass` | [Sections 3 to 6] L1, L2, L3 | 2,700 |
| `lintegral_entrance`, `simMin_regen` | [Sections 1 and 2] C3(d), C7, and the index from §22 * | 400* |
| `lemma_24_1`; `lemma_24_2` | * ; [Section 24] calls 24.2 its node N5a | 700*; 900* |
| `exists_posStable`, `jumps_isPoisson`, `recovery`, `IsLevy.identDistrib` | [Sections 27 and 28] F1 (the library map B4) | 900 |
| `isAsymStable_iff` | the library map B4(d) | 350 |
| `ae_isGoodPath` | [Sections 27 and 28] F2, F3, F4 | 2,900 |
| `IsGoodPath.core`, `.disjoint` | [Sections 27 and 28] F5, F6(a),(b) | 800 + part of 1,000 |
| `lemma_27_2_time`, `line_single`, two clauses of `lemma_27_2` | [Sections 27 and 28] F7 | 700 |
| `jumpClock` | [Sections 27 and 28] F8 | 350 |
| `IsGoodPath.geodesic`; "least closed relation" | [Sections 27 and 28] F9; F10. Optional | 400; 500 |
| `lemma_27_5_stable`, `bandJump_bij` | [Sections 27 and 28] O3: 250 after 33.1, or alone 1,000 | 250 or 1,000 |
| `infSet_regen`, `lemma_32_1` | [Sections 29 to 35] L1, L3, L4, L5, L6(a) | 3,300 |

**Order.** First and independent of each other: B1a, C0, `isGap_iff`, F5, L1 of [Sections 3 to 6]. The bottleneck for 2.3 to 2.6 and 24 is C1, C2, C3. The bottleneck for 27 and 32 is B1a, B1b, F1, F2, F3.

**General Lévy theory is not needed** (the library map B2(h), B4; [Sections 1 and 2] C9): no Lévy–Khintchine, no Lévy–Itô.
**Imaginary Geometry is not used** by any statement or node here. Of IGBlueprint only the lemma on analytic sets and the continuous Lévy lemma would serve.

## 7. For the others
- The two words for excursions do not collide: `Top.IsBrownianExcursion` is one-dimensional with given duration, `Lev.coneExc` lives in the quadrant with a given end.
- Scratch: a test file (`num.py`, `num.txt`, two axiom checks).
