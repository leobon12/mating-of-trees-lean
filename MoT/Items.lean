import MoT.ItemsA
import MoT.ItemsB
import MoT.ItemsC
import MoT.ItemsD

/-!
# The 19 numbered items of Section 1 of "Liouville quantum gravity as a mating of trees"

B. Duplantier, J. Miller, S. Sheffield, arXiv 1409.7055v4. Each item is one theorem `MoT.Items.item_1_n` with its full statement written out, or two or three theorems.
The comment above it gives the item in words, says what each clause of the Lean says, and names the differences from the paper.

| Item | Theorem | File |
|---|---|---|
| 1.1 quantum surfaces | `item_1_1` | `ItemsA` |
| 1.2 cutting a wedge | `item_1_2` | `ItemsA` |
| 1.3 weights add; the exponents | `item_1_3`, `item_1_3_exponent` | `ItemsA` |
| 1.4 welding wedges | `item_1_4` | `ItemsA` |
| 1.5 cutting and welding a cone | `item_1_5` | `ItemsA` |
| 1.6, 1.7, 1.8 topological mating, Moore's theorem | `item_1_6`, `item_1_7`, `item_1_8` | `ItemsA` |
| 1.9 cone and space-filling curve: Brownian motion | `item_1_9` | `ItemsB` |
| 1.10 the covariance for all `κ' > 4` | `item_1_10` | `ItemsB` |
| 1.11 the pair of lengths determines everything; each half by itself; the scale | `item_1_11`, `item_1_11_halves`, `item_1_11_scale` | `ItemsB` |
| 1.12 observations on a mesh | `item_1_12` | `ItemsB` |
| 1.12 last sentence, the Euclidean analogue | `MoT.N23.item_1_12_last` | `Num/N23_6Remark` |
| 1.13 ancestor free times: stable processes | `item_1_13`, `item_1_13_brownian` | `ItemsB` |
| 1.14 forested wedges; the glued space; left and right | `item_1_14`, `item_1_14_quotient`, `item_1_14_sides` | `ItemsC` |
| 1.15 two forested lines make a wedge | `item_1_15` | `ItemsC` |
| 1.16 forested wedges and `SLE_{κ'}(ρ₁;ρ₂)` | `item_1_16` | `ItemsC` |
| 1.17 forested lines and the cone | `item_1_17` | `ItemsC` |
| 1.18 the quantum zipper for `SLE_{κ'}` | `item_1_18` | `ItemsD` |
| 1.19 the changes of the lengths | `item_1_19` | `ItemsD` |

## The words

`k = γ²` and `κ' = 16/γ²`. Files without a folder are in `MoT`, those with `IG/` in the library `IGBlueprint`.

**Reading the formulas.** `∀ᵐ ω ∂P, A` means: `A` holds `P`-almost surely. `P.map X` is the law of `X`, `μ.prod ν` and `Measure.pi`, `Measure.infinitePi` are product measures, so equality with a product
law says independence. `∃!` means: exactly one. `Ioo`, `Ioc`, `Icc` are intervals with open and closed ends; `ℝ≥0` is `[0,∞)`; `𝓝` is a neighbourhood filter.

**Probability**

| Word | Meaning | File |
|---|---|---|
| `HasLawOn P X μ` | the random variable `X` on `(Ω, P)` is measurable (up to a null set) and has the law `μ` | `IG/Laws` |
| `Recovers P X Y` | `X` almost surely determines `Y`: there is a Borel map `f` with `f(X) = Y` almost surely | `IG/Laws` |
| `IdentDistrib X Y P P` | `X` and `Y` have the same law | Mathlib |
| `Lev.IsPlanarBM σ ρ Z P` | `Z` on `[0,∞)` is a planar Brownian motion with variances `σ² t` and correlation `ρ` | `LevBasic` |
| `Sfc.BrownianPair σ ρ Z P` | the same for the time set `ℝ`, with `Z 0 = 0` | `SfcTree` |
| `Lev.IsPosStable p c X P` | `X` is a Lévy process with `E e^{-λ X_t} = e^{c t λ^p}`; for `1 < p < 2` it is `p`-stable with upward jumps only | `LevBasic` |
| `Lev.IsPosStablePair p c X P` | the two coordinates of `X` are independent processes of this kind | `LevBasic` |
| `Lev.path`, `Lev.jump`, `Lev.jumps` | the path of a process; its jump at a time; the set of its upward jump times | `LevBasic`, `LevTree` |
| `Lev.CondIndepMarks` | given the path, the marks at the jumps are independent with the given laws | `LevBasic` |
| `Lev.ancFree z` | the set of ancestor free times of the path `z` | `LevCone` |
| `Lev.IsClock F ℓ` | `ℓ` is continuous, nondecreasing, from `0` to `∞`, and increases exactly on the set `F` | `LevRegen` |
| `Lev.GapClock β F ℓ` | `ℓ` is the limit of the normalized number of the gaps of `F` | `LevRegen` |
| `Lev.invR ℓ s` | the inverse `inf {t : ℓ_t > s}` | `LevRegen` |

**Fields, curves, surfaces**

| Word | Meaning | File |
|---|---|---|
| `Window`, `Fld U` | an open set of the plane; the distributions on `U` | `IG/Fields` |
| `HField`, `PlaneField` | the distributions on the upper half-plane `ℍ`; on `ℂ` | `IG/Fields` |
| `chg γ V f h` | coordinate change: `h ∘ f + Q log \|f'\|` on `V`, `Q = 2/γ + γ/2` | `SrfBase` |
| `Conf`, `ConfOnto` | conformal map into, onto | `SrfBase` |
| `Srf n`, `SameSrf γ`, `Srf.pull` | a surface with `n` marks in one embedding; equality of surfaces; change of the embedding | `SrfBase` |
| `IsMark`, `bdryMark` | admissible marks: interior points and accesses of the boundary | `SrfBase` |
| `halfDisk`, `slitDisk` | the upper half of the unit disk; the disk slit along `[0,1)` | `Item11` |
| `Curve` | a curve in the Riemann sphere up to change of time; `run`: one parametrization by `[0,1]`; `trace`: its image; `finiteTrace`: the image in `ℂ` | `IG/Curves` |
| `Sph`, `pt z`, `pole` | the Riemann sphere, its point `z`, its point `∞` | `IG/Curves` |
| `H`, `half` | the upper half-plane in `ℂ`; in the sphere | `IG/Geometry` |
| `planeRegion` | the plane `ℂ` in the sphere | `SrfCut` |
| `Side`, `opp` | `.left` or `.right`; the opposite side | `IG/Geometry` |
| `IsComp A U` | `U` is a connected component of `A` | `IG/Geometry` |
| `adjLaw q ρ₁ ρ₂` | the law of chordal `SLE_q(ρ₁;ρ₂)` in `ℍ` from `0` to `∞`, force points `0⁻`, `0⁺` | `IG/Chordal` |
| `wpTrace q ρ 0` | the law of whole-plane `SLE_q(ρ)` from `0` to `∞` | `IG/PlaneGrowth` |
| `oneCurve μ` | the law `μ`, for a family of one curve | `SrfFan` |
| `fanLaw γ w` | the law of the flow lines of one free field whose angles belong to the weights `w` | `SrfFan` |
| `Dec U n` | a field on `U` with `n` curves; `Dec hWin n` in `ℍ`, `Dec ⊤ n` in `ℂ` | `SrfChain` |
| `Bead γ`, `DBead γ n` | a disk with two marks, as a surface: fields on `(ℍ; 0, ∞)` up to dilations; the same with `n` curves | `SrfChain` |
| `DSphere γ n` | a sphere with two marks and `n` curves, as a surface: `(ℂ; 0, ∞)` up to `z ↦ a z` | `SrfChain` |
| `RawChain`, `Chain` | a countable list with labels; an ordered chain (only the order of the labels counts) | `SrfChain` |
| `RawChain.single x` | the chain with the one member `x` | `SrfChain` |
| `plainBeads γ r`, `beads γ r` | the ordered chain of the surfaces of a list of fields; the same with the curves | `SrfChain` |
| `forget` | leaves the curves out | `SrfChain` |
| `attach (X, c)` | gives the bead `i` of the list `X` the curves `c i` | `SrfLaws` |

**The laws**

| Word | Meaning | File |
|---|---|---|
| `wedge γ W` | the quantum wedge of weight `W > 0`, as an ordered chain of beads; a thick wedge (`W ≥ k/2`) has one bead | `SrfLaws` |
| `wedge₀ γ W` | the same, and the empty chain for `W = 0` | `ForSurf` |
| `coneField γ W`, `cone γ W` | the quantum cone of weight `W` as a field in the normal embedding, where `0` is the first zero of the radial part plus `Q log`; as a surface | `SrfLaws` |
| `rawDecorated γ W μ` | the wedge in the normal embedding with independent curves of law `μ` in its beads | `SrfLaws` |
| `cutWedge γ W₁ W₂`, `coneSlit γ W` | the wedge of Theorem 1.2 with its curves; the cone of Theorem 1.5 with its curve; both in the normal embedding | `SrfFan` |
| `diskAt γ 2 l`, `rootedAt γ l` | the quantum disk of boundary length `l` with two marked points; with one, as a surface | `SrfLaws`, `ForBase` |
| `qLen`, `qArea`, `planeArea` | quantum length on the real line; quantum area; area of a plane with marks `0`, `∞` | `SrfMeas` |
| `areaSeq` | the approximations of the area | `SrfMeas` |
| `NegSobolev s h` | `h` is locally in the Sobolev space `H^{-s}` | `IG/S04Path` |

**Cutting and welding**

| Word | Meaning | File |
|---|---|---|
| `IsPiece K A p` | `p` is a component of the complement of the walls `A .left`, `A .right` in `K`, with a chart from `(ℍ; 0, ∞)` whose banks run along the walls | `SrfCut` |
| `d.Of γ K A r` | `d` lists all pieces between the walls `A`, in all beads of `r`, each once, in order; `d.out` are their fields, `d.idx` their beads | `SrfCut` |
| `walls i`, `slitWalls`, `sideOf` | the walls of the sector `i`; both walls are the curve; left is sector `0`, right is sector `1` | `SrfCut`, `SrfFan` |
| `sector γ i r` | the sector `i` between the curves, as an ordered chain of surfaces; for one curve `0` is the left, `1` the right side | `SrfCut` |
| `coneCut γ (h, c)` | the plane cut along the curve, as an ordered chain of surfaces | `SrfCut` |
| `Matched γ d s e t` | the bank `s` of `d` and the bank `t` of `e` are the same curve, identified by quantum length | `SrfCut` |
| `bankPos γ r s m x` | length on the bank `s` of the whole chain `r`, from its opening to the point at distance `x` on the bead `m` | `SrfCut` |
| `Anc.InterfaceClock γ r d ℓ` | `ℓ i` reads this length along the curve in the bead `i`, the same on both banks of the curve | `Anc15Def` |
| `Anc.LenRealization` | a conformal realization of the welding of two chains by length, with no ambient field, see 1.4 | `Anc15Def` |
| `Anc.ConeRealization` | the same for the two banks of one chain, on the sphere, see 1.5 | `Anc16Def` |
| `walkWeights`, `kpz` | the weights `2, W₀, 2, …, 2`; the boundary KPZ formula | `Item13` |

**The topological mating (1.6 to 1.8)**

| Word | Meaning | File |
|---|---|---|
| `Top.S2`, `Top.IsTopSphere` | the unit sphere of `ℝ³`; homeomorphic to it | `TopDefs` |
| `Top.IsBrownianExcursion T X P` | `X` is a Brownian excursion of duration `T`: the norm of a three-dimensional Brownian bridge | `TopDefs` |
| `Top.IndepOn` | independence of two processes on `[0,T]` | `TopDefs` |
| `Top.Rect`, `Top.matingSetoid`, `Top.Mating` | the rectangle; the equivalence relation; the quotient | `TopDefs` |

**The space-filling curve (1.9 to 1.13)**

| Word | Meaning | File |
|---|---|---|
| `Contour`, `η.η`, `η.proper` | a map `ℝ → ℂ`; its values; it is continuous and tends to `∞` at both ends | `IG/S32ContourData` |
| `kappa' γ` | `16/γ²` | `SfcItems` |
| `Sfc.Coupled`, `Full.AnyCoupled` | the setting of 1.9 in the normal embedding; in any embedding | `SfcCone`, `FullEDef` |
| `quantumCurve γ h ξ` | the curve `ξ` in the time of the quantum area of `h` | `SfcLength` |
| `MeasureTime μ η` | `μ(η([s,t])) = t - s` | `SfcCurve` |
| `retime`, `reroot`, `rotate` | change of time; `η(· + t) - η(t)`; rotation | `SfcCurve` |
| `rerootField γ h η t` | `h(· + η(t))` | `SfcSides` |
| `increment γ h η i s t` | the change of the length of the boundary `i` between the times `s` and `t` | `SfcLength` |
| `lengthPair γ h η`, `IsPair` | the continuous pair `(L, R)` of the changes since time `0`; this property | `SfcLength` |
| `coord i` | `L` for `.left`, `R` for `.right` | `SfcTree` |
| `lengthWalk` | the walk along the boundary from `η(t)`, parametrized by length | `SfcTree` |
| `Sfc.cut η t` | the common boundary of `η((-∞,t])` and `η([t,∞))` | `SfcCurve` |
| `onSphere₁ γ h η` | the surface `(ℂ, h, η; 0, ∞)` | `SfcSides` |
| `IsHalf γ h η t e r` | `r` lists the components of the past (`.left`) or the future (`.right`) at time `t`, with field and curve | `SfcSides` |
| `halfLaw γ` | the wedge of weight `2 - k/2` with independent chordal space-filling `SLE_{κ'}` in its beads | `SfcCone` |
| `similar γ a (h, η)` | field and curve moved by `z ↦ a z` | `SfcInverse` |

**Forests (1.14 to 1.19)**

| Word | Meaning | File |
|---|---|---|
| `crit κ'`, `avoid κ'`, `dual k` | `κ'/2 - 4`; `κ'/2 - 2`; `16/k = κ'` | `IG/Chordal` |
| `midW γ`, `sideW γ ρ` | the weights `2 - k/2` and `k - 2 + kρ/4` | `ForCut` |
| `Forest γ s`, `forestLaw γ s` | the record of a forested line on the side `s` of its contour: a path, and a disk for each jump; its law | `ForBase` |
| `FSurf γ` | forested surfaces, with contour and time forgotten | `ForSurf` |
| `lineSurf`, `forested`, `doubly` | the surface of a forested line; of a wedge with one forest; with two | `ForSurf` |
| `forestedWedge γ W s`, `doublyForestedWedge γ W` | their laws, Definition 1.14 | `ForSurf` |
| `plainBeads γ r = c` | `r` is a choice of the embeddings of the beads of the chain `c` | `SrfChain` |
| `bare`; `only s G`, `both F` | the chain without beads; one forest, of side `s`; two forests | `ForCut`, `ForSurf` |
| `glued γ r F` | the space of a chain `r` of beads with the forests `F`, with the charts of its disks | `ForSurf` |
| `beadPt`, `linePos`, `diskPt` | a point of a bead; the point of the line at a given length; a point of the disk of a forest, in this space | `ForSurf` |
| `S14HS.Pieces`, `gluing`, `Pasted`, `paste` | the closed pieces side by side; the equivalence relation; the quotient; the class of a point | `S14HSDef` |
| `S14HS.backSpace`, `forestSpace`, `closedBead` | the closed wedge; a closed forest; a closed bead | `S14HSDef` |
| `S14HS.bankPt`, `natural` | the point of a bank at a given length; the natural map from the pieces to the coordinates of `glued` | `S14HSDef` |
| `WellFormed` | a chain of beads and forests with the regularity which almost all have | `ForSurf` |
| `SameBeaded γ A B` | `A` and `B` are the same surface: a homeomorphism, conformal in the charts with the change of the fields | `ForSurf` |
| `S14LR.IsReflection γ x y` | `y` is the mirror image of the surface `x` under `z ↦ -z̄` | `S14LRDef` |
| `critWedge γ` | the wedge of Theorem 1.15 with its curves | `ForCut` |
| `outwards` | reverses the curves | `ForCut` |
| `IsWelded γ m F` | the beads `m` with their curves are the gluing of the two forests `F` at equal natural times | `ForCut` |
| `forestsOf γ m` | these two forests | `ForCut` |
| `Outer`, `IsWall`, `wall` | a component is outside the curve on a side; the outer boundary of the curve on a side | `ForCut` |
| `extWalls s`, `midWalls` | the walls of the region outside on the side `s`; of the region between the outer boundaries | `ForCut` |
| `exterior γ s r`, `between γ r` | these regions as chains of surfaces: `𝒲₁`, `𝒲₂` and `𝒲₃` of 1.16 | `ForCut` |
| `IsMiddle`, `middle` | the region between, with the part of the curve in each piece | `ForCut` |
| `sideForests γ r`, `fullSide γ r s` | the forests which the curve surrounds on its two sides; the exterior with its forest | `ForCut` |
| `IsConeWall`, `coneWall`, `coneMid`, `coneRestWalls` | the outer boundaries of a lift of the curve, and the walls which they make | `ForCut` |
| `S28K1.OneLift` | one lift of the curve with its two outer boundaries | `S28K1Def` |
| `coneForests γ q`, `coneRest γ q` | the two forests of 1.17; the remaining components `𝒲₃` | `ForCut` |

**The zipper (1.18, 1.19)**

| Word | Meaning | File |
|---|---|---|
| `Zip.Full`, `Full.SurfFull` | the setting of Figure 1.19 in the normal embedding; in any embedding | `ZipCode`, `FullZA` |
| `ctr γ` | `16/γ² = κ'` | `ZipCut` |
| `deco γ (h, c)`, `one (h, c)` | the path-decorated surface; the same data as a chain with one bead | `ZipCut`, `ZipDisk` |
| `forestOf γ (h, c) e` | the forest which `c` surrounds on the side `e` | `ZipDisk` |
| `qnt γ (h, c) u` | the capacity time `𝔮_u` at quantum natural time `u` | `ZipDisk` |
| `cutNat γ (h, c) u` | `(h ∘ f⁻¹ + Q log \|(f⁻¹)'\|, f(c))` with `f = f_{𝔮_u}` | `ZipDisk` |
| `IsExtList γ (h, c) e d` | `d` lists the beads of the exterior of `c` on the side `e`, in order | `ZipSkel` |
| `sideSpace γ r F G` | one side of the figure: the exterior beads `r`, the forest `F` of the curve, the forest `G` below the real line | `ZipSkel` |
| `skel γ r F G t` | the contour of this side at the time `t ∈ ℝ`; the tip is at `t = 0` (`skel_mem`: it lies in the side) | `ZipSkel` |
| `DiskAt γ r F G t φ g` | the disk of the time `t` of this side has the chart `φ` and the field `g` | `ZipSkel` |
| `netChange γ (h, c) e u` | the net change of the length of the half-line on the side `e` under this cut | `ZipSlide` |
| `codeOf γ (h, c) F`, `shift`, `lower` | the code of the figure; its shift; its forests below the real line | `ZipCode` |
-/
