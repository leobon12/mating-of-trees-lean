# Second reading of the definitions of the surfaces and of items 1.1 to 1.5

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

*24 December. Read against `paper/refs/wedges_final.tex` (checked against `paper/dms.pdf`: Definition 1.1, Theorems 1.2, 1.4, 1.5, Remark 1.3) and the text: §3 (parts 05, 07), §4 (06), §12 (16), §13 (17, 18), §15 (21), §16 (22), also 03, 04, 13, 19, 20. No file of the author was changed.*

**Result.** Items 1.1, 1.2, 1.3 say what the text says. Items 1.4 and 1.5 too, up to one small addition (repair 2). One definition is wrong outside the ordinary weights (repair 1): it makes four statements of `SrfOpen` false as written; nothing built so far uses it there.

**How far this goes.** RIGHT = the sentence agrees with the text, for all parameters, by reading and by the tests named. It is not a proof of the statement. Where I say that a statement is *true* I give the argument; it is on paper, not in Lean.

## 1. Repairs

### Repair 1. `diskAt`, `sphereAt` (SrfLaws) and four statements of SrfOpen: the weight must be bounded above
The law biases by D₀^a, a = 2c/γ. This needs E D₀^a < ∞. The mass of a boundary interval, or of a piece of the cylinder, has moments of order q only for q < 4/k. For the disk a = (2W − k)/k, so a < 4/k means **W < 2 + k/2**. For the sphere a = W/k, so it means **W < 4** (Lean: `disk_exponent`, `sphere_exponent`).
Beyond this the moment is infinite: by scaling the q-th moment of the mass of a piece of size 2^{-n} is about 2^{-nζ(q)}, with ζ(q) ≤ d for q ≥ 4/k (d = 1, 2), and there are 2^{nd} pieces; strict superadditivity of x ↦ x^q then contradicts a finite moment. In the bead this mass is multiplied by an independent positive factor.
Then `normalize` divides by ∞ and the "probability measure" is the **zero measure** (Lean: `diskAt_eq_zero`, `sphereAt_eq_zero`, with the infinite moment as hypothesis). So these are false as written, for example at k = 1, W = 3 (disk) and W = 4 (sphere):
`diskAt_spec`, `diskField_disintegration`, `sphereAt_spec`, `sphereField_disintegration`.
The text claims the fixed size laws only for the ordinary disk W = 2 and the ordinary sphere W = 4 − k (§4.3: "Take a < q < 4/k"). Both are inside the ranges (Lean: `ordinary_in_range`).

*New wording.* The definitions stay. Docstrings:
- `diskAt`: "The disk of weight `W` and perimeter `l > 0`: a probability measure for `γ^2/2 < W < 2 + γ^2/2`; for larger `W` the moment is infinite and this is the measure `0`."
- `sphereAt`: "The sphere of weight `W` and area `A > 0`: a probability measure for `0 < W < 4`; for `W ≥ 4` the measure `0`."

In `SrfOpen` one more hypothesis:
- `diskAt_spec`, `diskField_disintegration`: `(hW' : W < 2 + γ ^ 2 / 2)` after `hW`.
- `sphereAt_spec`, `sphereField_disintegration`: `(hW' : W < 4)` after `hW`.

In the draft of the surfaces, row "disk of given perimeter, sphere of given area": add the two ranges.
All uses found (`ZipDisk`, `ForBase`, the reading of Section 24, the reading of Sections 25 and 26, the reading of Sections 27 and 28) are `diskAt γ 2`: not touched.

### Repair 2. `item1_4` clause 4 and `item1_5` clause 5: "the curve has no area" can be true for a wrong reason
`qArea` is `0` where the limit does not exist (Lean: `qArea_junk`), and then `qArea γ h (c 0).finiteTrace = 0` says nothing. The existence is only in `SrfOpen` (`ae_wedge_area_length`, `ae_cone_area`), not in the item, so somebody who reads only the item cannot see it. Write (compiled in `T5.lean`):
- 1.4: `QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧ qArea γ h (c 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) h ∧ …`
- 1.5: `QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ (restrictField deletedPlane q.1)) (planeArea γ q.1) ∧ planeArea γ q.1 (q.2 0).finiteTrace = 0 ∧ …`

It costs nothing: it is what the two statements of `SrfOpen` give. The lengths do not have this fault: `Matched` *fails* if the lengths are the default `0` (Lean: `matched_no_junk`).

## 2. Questions (nothing has to change)
1. **`areaSeq`, `lenSeq`: exactly n = 2^j.** The text has "one deterministic subsequence n_j ≥ 2^j", free to be chosen. With n = 2^j fixed one needs L¹ convergence with a rate which is summable along ε = e^{−2^j}. I believe it (for these mollifiers a power of ε is expected, and any power suffices), but it is not in the text. The other way: a sequence `n : ℕ → ℕ` with `2 ^ j ≤ n j`, chosen once by `epsilon`, depending only on γ. Decide before Lemma 3.1 is proved.
2. **`Competitor` (1.4) asks less than the slit comparison of the text.** The text takes a *simple* chord there; Lean takes any continuous path (as the text does in 1.5). The statement stays true, but the proof needs one step which the text writes only for 1.5: the maps extend continuously, paste to a continuous map Φ of the closed half-plane, Φ is holomorphic by Lemma 12.1, `outer` gives Φ(∂ℍ) ⊆ ∂ℍ, so Φ is proper, hence an automorphism fixing 0 and ∞. The outer arcs shrink because they are disjoint. The author of the proof of 1.4 must be told.

## 3. Table

### SrfBase
| Name | In words | Verdict |
|---|---|---|
| `Q` | 2/γ + γ/2 | RIGHT |
| `corr`, `chg` | h∘f + Q log\|f′\|, `f` from the new chart into the old | RIGHT |
| `Conf`, `ConfOnto` | holomorphic and injective, into / onto | RIGHT |
| `measurable_chg` and the other lemmas | proved | RIGHT |
| `Srf` | any open domain, a distribution, n marks | RIGHT (not connected is allowed, as in the paper) |
| `IsMark` | neighbourhoods of an interior point, or nested nonempty open sets which leave every compact set, modulo cofinality | RIGHT, word for word §3 |
| `Srf.Valid`, `Srf.pull`, `SameSrf` | marks carried by ψ⁻¹; equality through a conformal map onto | RIGHT |
| `bdryMark`, `inftyMark`, `halfSrf`, `planeSrf` | accesses at 0 and at ∞ | RIGHT (they are admissible marks) |

### SrfChain
| Name | In words | Verdict |
|---|---|---|
| `mulDec` | z ↦ az: field h(a·) + Q log\|a\|, curves by a⁻¹ | RIGHT |
| `SameDisk`, `SameSphere` | a > 0 in ℍ; a ∈ ℂ, a ≠ 0 in ℂ | RIGHT |
| `DBead`, `DSphere`, `mk`, `Bead`, `Bead.of` | quotient with the quotient σ-algebra | RIGHT (a rule on the quotient is measurable exactly when it is on representatives; the gauges of §7 give one) |
| `RawChain`, `SameChain`, `Chain` | countable, labelled; only the order of the labels counts | RIGHT. Two equal labels would mean "not ordered"; this has probability 0. The label of a single object has no meaning (Lean: `single_label`) |
| `single`, `map`, `beads`, `plainBeads`, `forget` | | RIGHT |

### SrfMeas
| Name | In words | Verdict |
|---|---|---|
| `bulkBump`, `edgeBump` | smooth densities of mass 1: disk of radius 1/2; disk around i/2 of radius 1/4 | RIGHT |
| `logEnergy`, `evenPart`, `atScale` | I_φ, symmetrization, scale e^{−s} | RIGHT |
| `areaDens` | ε^{k/2} e^{γh_ε} e^{−(k/2)I} | RIGHT: b = k, factor e^{−bI/2} |
| `lenDens` | ε^{k/4} e^{(γ/2)h_ε} e^{−(k/4)I}, I of the even part | RIGHT: the variance at the edge is 2 log(1/ε) + 2I, b = k/2 |
| `areaApp`, `lenApp` | mean over n < s < 2n | RIGHT |
| `areaSeq`, `lenSeq` | n = 2^j | QUESTION 1 |
| `qArea`, `qLenOn`, `qLen` | vague limit, else 0; no mass at the mark 0 | RIGHT; the default matters in repair 2 |
| `planeArea` | area on ℂ∖{0} | RIGHT (Lemma 3.3) |
| `bankLen`, `bankTotal` | by distance from the opening; left = negative ray | RIGHT |
| `qArea_eq`, `bankTotal_eq` | proved | RIGHT |

### SrfPoisson, SrfRad (not in the task; everything below uses them)
| Name | In words | Verdict |
|---|---|---|
| `prb`, `poissonSample`, `samplePoints`, `poissonSeq`, `pointMeasure` | Poisson number of independent points on each finite piece | RIGHT. A piece of mass 0 gives no point, so the default in `prb` is never seen |
| `wiener`, `twoSided` | one path and two triples, all independent | RIGHT |
| `condPos` | norm of a 3-dimensional Brownian motion, variance v per coordinate, drift vector of length d | RIGHT, also at d = 0 |
| `firstHit` | X(−t) = −R, X(t) = √v B + dt | RIGHT (4.1); 0 is the finite end |
| `hat` | two independent copies of −R, maximum 0 at 0 | RIGHT |

### SrfLaws
| Name | In words | Verdict |
|---|---|---|
| `latH`, `latC` | pinned kernel minus the covariance of Brownian motion of rate 2, 1 | RIGHT (Lean: `latH_eq`, `latC_eq`) |
| `IsGaussField`, `gaussField` | centered Gaussian field with this kernel | RIGHT; a point mass until `exists_latH`, `exists_latC` are proved. **First obligation of all** |
| `radField` | h = X(log\|z\|) − Q log\|z\| + Y | RIGHT |
| `wedgeDrift`, `coneDrift` | (W − k/2)/γ and W/(2γ) | RIGHT; the table is equation (4.2) (Lean: `drifts`); the docstring says (4.4), which is another formula |
| `thickField` | W ≥ k/2, v = 2, first-hit chart | RIGHT |
| `maxInt` | n(H > r) = e^{−2cr/v} | RIGHT (Lean: `maxInt_tail`) |
| `beadOf`, `beadMeasure` | maximum m plus `hat`, independent lateral field | RIGHT |
| `thinRaw` | Poisson of intensity ds ⊗ n_W, s > 0, c = γ/2 − W/γ | RIGHT |
| `rawWedge`, `wedge` | thick for W ≥ k/2, thin below | RIGHT, with ≤ on the right side: at W = k/2 the bead measure is 0 and the thin rule would give the empty chain (Lean: `beadMeasure_critical`) |
| `attach`, `rawDecorated` | independent curves in the beads, given the wedge | RIGHT; `attach` is measurable, so no hidden point mass (Lean: `measurable_attach`). Not on the list of `SrfOpen`; it can be taken from a test file |
| `asProb` | μ if it is a probability | RIGHT |
| `coneField`, `cone` | v = 1, drift W/(2γ) | RIGHT |
| `diskField`, `sphereField` | W > k/2, v = 2; W > 0, v = 1 | RIGHT; ordinary weights 2 and 4 − k, exponent 4/k − 1 for both (Lean: `ordinary_exponents`) |
| `thinRaw_eq_disk` | bead of weight W = disk of weight k − W; proved | RIGHT |
| `perimeter`, `sphereArea` | total size, `toReal` | RIGHT (finite almost surely) |
| `withSize` | bias by D^a, then add λ⁻¹ log(l/D) | RIGHT if the moment is finite; else the measure 0 |
| `diskAt`, `sphereAt` | a = 2c/γ, λ = γ/2 and γ | **REPAIR 1** |

### SrfCut
| Name | In words | Verdict |
|---|---|---|
| `planeRegion`, `rayCurve` | ℂ in the sphere; the real rays from 0 to ∞ | RIGHT; `rayCurve` is continuous up to ∞, so not a default curve (Lean: `ray_cont`) |
| `Piece`, `RunsAlong` | a component with chart; the bank follows the wall outwards | RIGHT |
| `IsPiece` | component of K minus the walls; both marks and both banks on the right walls | RIGHT. The side is fixed by the holomorphic chart. Can be met: with no curve the half-plane with the identity is a piece (Lean: `whole_piece`; that ℍ is a component and `id` a uniformization is taken as hypothesis) |
| `lab`, `fieldAt` | default 0 | RIGHT: only read where the entry exists |
| `CutData.Of` | every piece once; order "bead, then wall" | RIGHT; an empty chain gives only empty entries (Lean: `cut_none`) |
| `cut`, `sector`, `coneCut`, `walls`, `slitWalls` | sector i between the curves i−1 and i | RIGHT. The default (empty chain) is excluded by items 1.2, 1.3, 1.5 themselves: a wedge is almost surely not empty |
| `bankPos` | earlier beads, plus the initial part | RIGHT |
| `Matched` | same moment of the curve ⇔ same finite length | RIGHT; false for default lengths |

### SrfFan
| Name | In words | Verdict |
|---|---|---|
| `oneCurve`, `cutWedge` | weight W₁+W₂, SLE_k(W₁−2; W₂−2) in each bead | RIGHT: first force left, second right |
| `coneSlit` | cone ⊗ whole-plane SLE_k(W−2) from 0 to ∞ | RIGHT |
| `fanData`, `fanLaw` | heights 0, (T−2)λ; position x has angle (1−x)λ/χ; curve j at w₀+…+w_j | RIGHT: with the sign convention of the library the forces are x−2 and T−x−2 (Lean: `fan_forces`) |
| `sideOf` | left 0, right 1 | RIGHT |

### Items
| Statement | In words | Verdict |
|---|---|---|
| `item1_1` | composition; equivalence on admissible marks; marks stay admissible; the square map with two accesses over 1/4 | RIGHT, nothing missing |
| `item1_2` | the two ordered sides have the law W_{W₁} ⊗ W_{W₂}, all W₁, W₂ > 0 | RIGHT; thin and critical ambient wedge included, `HasLawOn` contains the measurability |
| `item1_3` | n+1 sectors of one fan are independent wedges w₀, …, w_n | RIGHT; n = 0 is the wedge itself |
| `walkWeights`, `sum_walkWeights`, `item1_3_exponent` | V = nW₀ + 2(n+1), Δ = (V−2)/k = n(W₀+2)/k | RIGHT; the walks themselves are not stated (the draft of the surfaces 9; the paper calls it an expectation) |
| `kpz`, `item1_3_kpz` | at k = 8/3 the exponent of Δ = n is n(2n+1)/3 | RIGHT, proved |
| `Competitor` | competing path and maps in one bead | RIGHT, see question 2. Can be met: the sampled curve is a competitor, if every component is a piece of exactly one side (Lean: `sampled_competitor`) |
| `item1_4` 1 | inner banks matched by length | RIGHT |
| `item1_4` 2 | the ordered pair determines the decorated chain | RIGHT |
| `item1_4` 3 | every competitor is the sample up to a dilation | RIGHT |
| `item1_4` 4 | no area on the curve; unique field in H^{−1/8}_loc | **REPAIR 2**; the field part RIGHT |
| `ConeCompetitor` | continuous path, distinct components, landing for a dense set of times on both banks | RIGHT, word for word Theorem 16.2. Can be met by the sample without further hypothesis (Lean: `sampled_coneCompetitor`) |
| `item1_5` 1 to 4 | law of the cut; matching; recovery; uniqueness up to z ↦ az | RIGHT |
| `item1_5` 5 | no area on the curve; unique field in H^{−1/8}_loc on the plane | **REPAIR 2**; the field part RIGHT |

## 4. Files
a test file to `T5.lean`, checked with `lean/tools/check`, no `sorry`; the axioms printed are the three standard ones. Of `SrfGroup` and `SrfOpen` only what the words need was read: apart from the four statements in repair 1 I saw no error in `SrfOpen`, but part 5 (bridges to the libraries) was not checked.
