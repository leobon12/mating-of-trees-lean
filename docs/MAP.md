# Map of the proof of "Mating of trees", Section 1 (DMS), for the Lean project

> **Working paper of 24 December 2026.** A guide to the architecture of the proof. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](SCOPE.md) and [`OPEN.md`](../OPEN.md). What it calls left out or not in the library was proved later.

**In ten lines, for a mathematician who has not read the proof.**

1. The proof gives all 19 numbered items of Section 1 of Duplantier, Miller and Sheffield, several of them in corrected form. It has 98 numbered statements in 35 sections. One third of the argument (5145 of 15681 lines of TeX) stands in running text between the statements.
2. The route: field and area measure → beads and wedges → cutting a cone by an inward curve → adding wedges (15.4) → cutting a cone by an outward curve (16.2) → the space-filling curve and its two Brownian trees (19.1 to 22.2) → the trees determine everything (23.3) → disks (26.1) → forests of disks (27.6) → counterflow lines (28) → the two-sided zipper (31.1, 35.2).
3. The longest chain passes through 31 of the 98 statements. The heaviest chain has 5810 lines, more than a third of the whole.
4. The input from imaginary geometry is in our library almost everywhere. Every passage of the corrected edition which the proof cites belongs to a proved statement, except passages of 76.2 to 76.5, and there the proof supplies its own arguments. Details: part 3.
5. Our library proves the reversal of whole-plane SLE (76.6) without 76.2 to 76.5. About 265 lines of §16 can therefore be left out.
6. The division into two halves is proposed in `docs/history/DIVISION.md`.

**Numbers** come from scripts run on `proof.tex`. "Edition" means the corrected Imaginary Geometry manuscript, which the proof cites by line numbers. Nothing was compiled for this map. Classical theorems, `quantum_zipper` and the LQG libraries, definitions, and errors in the text are read separately and are not in this file.

**Contents:** 1 Architecture · 2 Table of the 98 statements · 3 Imaginary geometry (pointer)

## 1. The architecture

Notation of the proof: k = γ² with 0 < k < 4, K = 16/k, Q = 2/γ + γ/2. W is the weight of a wedge or cone. A wedge is *thin* if W < k/2 (a chain of beads) and *thick* otherwise (one half-plane). The space-filling curve has parameter K, and the forests of disks exist for 4 < K < 8, that is 2 < k < 4.

**The route by sections**

| Sections | What is done | DMS items reached |
|---|---|---|
| 1 | The finite rectangle relation gives a sphere. Stands alone. | 1.6, 1.7, 1.8 |
| 2 | Times without ancestors of a planar Brownian motion, their local time, the two stable processes. Pure probability. | half of 1.13 |
| 3–5 | Free field, area, boundary length, change of chart; excursion laws of beads; laws of wedges, cones, disks, spheres; which maps are Borel. | 1.1 |
| 6 | Conditional law of the field in a strip; the abstract theorem 6.3, which recognizes a Poisson chain of beads. | |
| 7–9 | Reverse coupling. A cone of weight w cut by the inward whole-plane curve is a wedge of weight w. | |
| 10–12 | The two lengths along a cut agree; zooming at a boundary point gives a wedge; removability. | |
| 13–15 | Cones cut by several rays; a contact point seen from inside; **15.4: a wedge of weight W₁ + W₂ is cut into independent wedges of weights W₁ and W₂, and can be glued back**. | 1.2, 1.3, 1.4 |
| 16 | **16.2: a cone of weight W cut by an outward curve is a wedge of weight W, and conversely.** | 1.5 |
| 17–19 | The space-filling curve in area time is stationary; at a fixed time its two halves are independent wedges; the pair of boundary lengths is a Brownian motion. | 1.9 |
| 20–21 | The two trees; which times are mapped to one point (21.2). | |
| 22 | The correlation is −cos(πk/4) on the whole range. | 1.9, 1.10, 1.13 |
| 23 | The Brownian pair determines field and curve. | 1.11, 1.12 |
| 24–26 | The filled disks cut off by the Brownian cone excursions are independent quantum disks (26.1). | |
| 27 | Stable looptrees with disks; the critical chord cuts a wedge into two independent forests. | 1.14, 1.15 |
| 28 | Counterflow lines on wedges and cones. | 1.16, 1.17 |
| 29–31 | Quantum natural time; unzipping by it preserves the law. | first half of 1.18 |
| 32–35 | The disks in order of disconnection are the jumps of stable processes; both directions of time. | 1.18, 1.19 |

**The longest chain** (31 numbered statements; running text left out):

6.1 → 6.2 → 6.3 → 8.2 → 9.1 → 11.4 → 11.6 → 11.8 → 13.1 → 13.2 → 13.3 → 15.2 → **15.4** → **16.2** → 18.1 → **19.1** → 20.1 → 23.1 → 24.9 → 24.10 → **26.1** → 27.3 → **27.6** → **28.1** → 29.1 → 29.2 → 30.1 → **31.1** → 34.1 → 34.2 → **35.2**

**The heaviest chain** (5810 lines with the text between the statements):

3.1 → 3.3 → text of §4 → 6.3 → 8.2 → 9.1 → 11.4 → 11.6 → 11.8 → 13.1 → 13.2 → 13.3 → 15.2 → 15.4 → 16.1 → 18.1 → 19.1 → text of §19 → 20.1 → 21.2 → text of §22 → 24.6 → 24.10 → 26.1 → text of §27 → 27.3 → 27.6 → 28.1 → 29.1 → 29.2 → text of §§29, 30 → 30.1 → 31.1 → 34.1 → 34.2 → 35.2

The chain counts only explicit references by number. References of the kind "by §5" are not in it; they are in the table of part 2.

**What each goal costs**, counting only proofs of numbered statements (all: 10536 lines):

| Goal | Statements needed before it | Lines |
|---|---:|---:|
| 1.3 (DMS 1.6–1.8) | 2 | 93 |
| 2.4 (stable processes) | 3 | 197 |
| 15.4 (DMS 1.2–1.4) | 35 | 2813 |
| 16.2 (DMS 1.5) | 36 | 2923 |
| 22.2 (DMS 1.9, 1.10, 1.13) | 46 | 4130 |
| 23.3 (DMS 1.11) | 51 | 5293 |
| 27.6 (DMS 1.15) | 73 | 7783 |
| 28.1 (DMS 1.16) | 75 | 8170 |
| 35.2 (DMS 1.18, 1.19) | 86 | 9596 |

**Loose ends.** Nothing later uses 1.3, 22.2, 23.6, 25.3, 28.2 and 35.2. All of these are DMS items except 25.3, which corrects a remark standing after DMS 1.13; 2.5 is used only by it. The block 23.4–23.6 (560 lines of proofs) serves only the last sentence of DMS 1.12. **It is left out of the project** (24 December).

## 2. Table of all 98 numbered statements

How to read it. **Needs (statements)**: explicit references by number. **Needs (text of §)**: arguments standing outside the numbered statements of that section. **From outside**: `CL` classical theorem, `IG1`, `IG2`, `IG4` imaginary geometry (with lines of the edition, "ed."), `QZ` Sheffield's zipper paper. **Proof lines**: lines of TeX of the proof environment. **Used by**: number of numbered statements which cite it.

**§1 The finite topological mating** (3 statements; 93 lines of proofs; 9 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 1.1 | Moore's criterion: quotient of S^2 by a closed relation with connected proper classes is a sphere iff every class has connected complement (DMS 1.8) **[DMS 1.8]** | – | – | CL:Moore decomposition theorem (Bonk-Meyer 13.8), cited | 14 | 1 |
| 1.2 | Two independent Brownian excursions: no vertical touches horizontals at both ends; at most 3 verticals per horizontal | – | – | CL:Brownian excursion = Bessel-3 bridge, planar BM misses points, reflection | 46 | 1 |
| 1.3 | Rectangle relation closed, quotient a sphere, continuous surjection from [0,T] (DMS 1.6, 1.7) **[DMS 1.6 1.7]** | 1.1, 1.2 | – | CL:one-point compactification of disk is sphere | 33 | 0 |

**§2 A clock on the original path** (6 statements; 320 lines of proofs; 116 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 2.1 | Scale-invariant regenerative set with a jointly restarting process: index beta, local time as limit of gap counts, (T_v, X_{T_v}) Levy | – | – | CL:Levy triplet and Levy-Ito (Sato), Poisson compensation, subordinators | 82 | 8 |
| 2.2 | Gaps marked by path pieces are a Poisson process in local time | 2.1 | – | CL:Levy-Ito, Poisson measures | 12 | 4 |
| 2.3 | Ancestor-free set F of correlated planar BM satisfies 2.1; gaps occur iff angle > pi/2 | 2.1 | 2 | CL:analytic sets universally measurable (Kechris 21.10), cone survival estimates (Banuelos-Smits, reproved) | 55 | 4 |
| 2.4 | BM at inverse local time of F: two independent spectrally positive p-stable processes, p=pi/theta (DMS 1.13 given covariance) **[DMS 1.13]** | 2.1, 2.2, 2.3 | – | CL:Levy exponent splitting | 48 | 6 |
| 2.5 | For s in F, t>s: t in F iff t has no ancestor in (s,t), simultaneously | 2.3 | – | CL:Brownian germ 0-1 law | 36 | 1 |
| 2.6 | Given the jump vectors, gap paths are independent cone excursions with these ends | – | 2 | CL:conformal invariance of BM, Doob transforms, Poisson kernel | 87 | 2 |

**§3 Fields, measures and changes of chart** (3 statements; 255 lines of proofs; 222 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 3.1 | LQG area and boundary length: existence, no atoms, full support, mean, Weyl scaling, coordinate change simultaneously in all conformal charts, moments | – | – | CL:GMC (Berestycki Thm 1.1), Kahane (Rhodes-Vargas 2.1), Duplantier-Sheffield 1.1/6.1 | 144 | 10 |
| 3.2 | Vertical sections and circles have zero area; negative moments of area of small balls | – | – | – | 42 | 6 |
| 3.3 | The field is a Borel function of its area measure in every similarity chart at once | 3.1, 3.2 | – | - (argument of Berestycki-Sheffield-Sun, reproved) | 69 | 5 |

**§4 Levels, Bessel clocks and the laws of the surfaces** (1 statements; 37 lines of proofs; 428 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 4.1 | Last-passage reversal for drifted BM conditioned positive (v,d); bridge before last zero | – | – | CL:Girsanov, Bessel-3 | 37 | 3 |

**§5 Marked charts and observation** (0 statements; 0 lines of proofs; 154 lines of argument outside statements)

No numbered statement.


**§6 Observations in moving strip charts** (3 statements; 399 lines of proofs; 70 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 6.1 | Vertical Fourier coefficients of a component field in a strip: continuous versions, cubic growth bound, read from the open strip | – | 4 | CL:Koebe distortion | 80 | 3 |
| 6.2 | Conditional law of the field on a right half-strip given the exterior: radial BM with drift + decaying modes + mixed GFF | 6.1 | 3 | – | 40 | 2 |
| 6.3 | Abstract theorem: complete component fields seen by an exploration are an initial segment of the Poisson process of beads n_w | 3.2, 4.1, 6.1, 6.2 | 3, 4 | – | 279 | 2 |

**§7 The two reverse couplings** (2 statements; 81 lines of proofs; 175 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 7.1 | Chordal reverse SLE/GFF coupling with one force point at driver stopping times (kappa=gamma^2; no-force version for every kappa) | – | 6, 7 | IG1:trace and contact facts ed.15511-15565, Thm 1.3 | 27 | 2 |
| 7.2 | Reverse radial (disk) coupling with force point given the driver | 7.1 | 6, 7 | IG4:whole-plane construction ed.13990-14154, IG IV Thm 1.12 | 54 | 2 |

**§8 Which components are observed** (2 statements; 106 lines of proofs; 307 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 8.1 | At each cut of the inward whole-plane curve, which component is being cut off, its accesses and strip coordinates | – | – | IG4:lift, separated walls, exposed banks ed.15511-15727,18499ff,19345-19353,19691-19831 | 87 | 0 |
| 8.2 | Actual chordal/radial components in reverse order are a Poisson bead chain (law W_w) | 6.3 | 4, 6 | CL:Beffara dimension upper bound (trace null) | 19 | 3 |

**§9 Taking the cone limit** (1 statements; 160 lines of proofs; 5 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 9.1 | Cone of weight w cut by independent inward whole-plane SLE_k(w-2) gives a wedge of weight w | 3.2, 4.1, 6.1, 6.2, 7.2, 8.2 | 3, 4, 5, 7, 8 | – | 160 | 3 |

**§10 Equality of the two lengths on a finite slit** (1 statements; 159 lines of proofs; 42 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 10.1 | Sheffield's zipper length identity: the two quantum lengths along a finite unforced slit agree (proved by reflection) | 3.1 | 3 | – | 159 | 1 |

**§11 Two matched boundary roots** (8 statements; 462 lines of proofs; 104 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 11.1 | Zooming at a boundary point with -theta log singularity converges in total variation to a wedge | 4.1 | 3 | – | 56 | 6 |
| 11.2 | Length matching for the finite SLE_k(rho) slit stopped at collision | 7.1, 10.1 | – | – | 42 | 2 |
| 11.3 | Zooms at the two preimages of the root converge jointly to independent wedges w, 2 | 3.1, 11.1, 11.2 | 3, 11 | – | 55 | 1 |
| 11.4 | Zoom at the terminal root: wedge of weight w+2 with independent complete SLE_k(rho) | 9.1, 11.1 | – | IG1:Thm 1.3 (no continuation threshold) | 15 | 1 |
| 11.5 | Convergence of conformal maps onto slit domains including boundary values | – | – | CL:Hurwitz, normal families, Jordan boundary correspondence | 48 | 3 |
| 11.6 | w>k/2: weight w+2 wedge cut by SLE_k(w-2) gives independent W_w, W_2 with matching lengths | 3.1, 11.2, 11.3, 11.4, 11.5 | 5 | CL:Prokhorov, Skorokhod | 83 | 2 |
| 11.7 | SLE_k(rho) converges to SLE_k(k/2-2) uniformly on [0,infinity] as rho decreases to it | 11.5 | – | CL:Schramm-Wilson coordinate change | 146 | 2 |
| 11.8 | 11.6 at the critical weight w=k/2 | 11.5, 11.6, 11.7 | 4 | – | 17 | 1 |

**§12 Matching through contacts** (2 statements; 144 lines of proofs; 72 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 12.1 | Local removability and zero area for SLE_k(l;r) chords and whole-plane traces, k<4 | 8.2 | 8 | CL:Beffara Prop 4 one-point bound, Rohde-Schramm Holder inverse maps 5.2; IG1:simplicity, contacts ed.640-747,1480-1534,2265-2319 | 86 | 6 |
| 12.2 | Two decorated configurations with the same two ordered chains of marked surfaces are equal up to dilation | – | 3, 5 | CL:Jordan extension | 58 | 5 |

**§13 Independent sectors for arbitrary positive weights** (4 statements; 289 lines of proofs; 130 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 13.1 | Defines P_w for thin weights; cuts (2,w) and (u,2-u) independent with matching lengths | 3.2, 11.8, 12.2 | 5, 12 | IG1:Prop 7.4 conditional laws of flow lines ed.2940ff | 131 | 2 |
| 13.2 | Grid of rays around a cone of weight 2n: common lengths, sectors have law P_d | 3.3, 12.1, 12.2, 13.1 | 5, 12 | IG4:conical flow lines ed.14528-14589,19008ff,19345ff,19691ff,20342-20374; noncolliding whole-plane reversal ed.50695-50776 (Zhan Thm 6.5) | 85 | 1 |
| 13.3 | For all a,b>0: P_{a+b} cut by SLE_k(a-2;b-2) = P_a x P_b with matching | 13.2 | – | IG4:three-angle law ed.20342-20374 | 37 | 3 |
| 13.4 | The cut of 13.3 is inverted measurably by welding along length | 3.3, 12.1, 12.2, 13.1, 13.3 | – | – | 36 | 1 |

**§14 The real contact clock and its mean** (4 statements; 189 lines of proofs; 121 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 14.1 | Counting measure of real contacts of the chord via gaps of length > eps; Weyl rule | 6.3, 8.2 | 4, 7, 8, 14 | – | 54 | 3 |
| 14.2 | Contact measure has locally finite mean | – | 14 | – | 63 | 1 |
| 14.3 | Conformal covariance (exponent d) and density of the averaged contact measure | 14.1, 14.2 | 14 | – | 49 | 2 |
| 14.4 | Disintegration at a contact chosen from the contact measure: independent curve and field with log insertion | 14.1, 14.3 | 14 | – | 23 | 4 |

**§15 A thin sector seen from one contact** (4 statements; 525 lines of proofs; 68 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 15.1 | Palm view from a contact: incoming arc is SLE_k with forces rho and w; its reversal is locally abs. cont. to SLE_k(rho;w) | 2.1, 11.7, 14.3, 14.4 | 14 | CL:Zhan same-side reversal 2022 Thm 1.1(I), Yu 2023 Prop 2.1; IG2:Thm 1.1 reversal ed.1579ff; IG1:order ed.1443-1481; target change ed.12458-12500 | 187 | 1 |
| 15.2 | Chain seen from the contact along the incoming arm, after adding b, tends in TV to P_w | 11.1, 13.3, 14.4, 15.1 | 3, 11 | – | 85 | 1 |
| 15.3 | The same chain tends in TV to the Poisson wedge W_w | 9.1, 14.1, 14.4 | 4 | – | 69 | 1 |
| 15.4 | Main wedge theorem: W_{W1+W2} cut by SLE_k(W1-2;W2-2) = W_{W1} x W_{W2}; welding recovers it; uniqueness of conformal structure and field (DMS 1.2, 1.4, 1.3) **[DMS 1.2 1.3 1.4]** | 12.1, 12.2, 13.3, 13.4, 15.2, 15.3 | 4, 12, 13 | IG4:H^{-1/8} ed.2049-2063; CL:Beffara dimension; (Remark 1.3 comparison: DS KPZ, LSW exponents) | 184 | 5 |

**§16 Closing the cone and the order of use of IG IV** (2 statements; 417 lines of proofs; 426 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 16.1 | Inward cone cut: lengths on the two lifted shores agree as measures on the time line of the curve, multiple points null, common clock a homeomorphism | 3.1, 7.2, 9.1, 15.4 | 4, 5, 7, 8, 12 | IG4:ed.14047-14090,15522-15578,15607-15616,14064-14083,15638-15665 | 307 | 1 |
| 16.2 | Weight-w cone cut by outward whole-plane SLE_k(w-2) gives W_w; welding recovers cone and curve (DMS 1.5). Contains the zero-drift colliding whole-plane reversal (with the subsection before it) **[DMS 1.5]** | 3.3, 12.1, 12.2, 15.4 | 4 | IG4:reversal proof ed.51042-52595 with substitutions, noncolliding reversal; CL:uniformization of a simply connected Riemann surface (Milnor 1.1), Caratheodory-Torhorst extension (Milnor 16.6) | 110 | 3 |

**§17 The plane order, area and stationary rooting** (1 statements; 94 lines of proofs; 129 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 17.1 | gamma-cone with independent space-filling curve in quantum area time is stationary under re-rooting (DMS 1.9 first part) **[DMS 1.9]** | 3.2, 3.3, 11.1 | 3, 17 | IG4:space-filling order, continuity, hulls ed.22950-23295, 24091-24104, 32083-32095 | 94 | 4 |

**§18 Measuring directed rays** (2 statements; 511 lines of proofs; 139 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 18.1 | All countably many flow-line rays from spatial marks and fixed quantum times have a common quantum length on both sides; contacts and repeats null; merger rules | 16.1, 16.2 | 3, 5, 17 | IG4:ed.14576-14584,15511ff,17686-17696,18153-18166,19008-19015,19181-19223,20001-20014,23230-23267 | 174 | 6 |
| 18.2 | At every common point of flow-line passages the real field offsets differ by an element of a lattice in (0,k lambda/2), with closed-side order (simultaneous, pathwise) | – | 5 | IG4:freshpair, orderedgates, twogates, returngraph, sidedsecant ed.17434-17449,17611-18341,18680-19006,16961-16987,22533-22599 | 337 | 2 |

**§19 Two independent halves and the Brownian law** (3 statements; 247 lines of proofs; 51 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 19.1 | At a fixed quantum time the two halves are independent wedges of weight 2-k/2 with independent space-filling SLE_K (DMS 1.9) **[DMS 1.9]** | 15.4, 16.2, 17.1, 18.1 | 5, 17 | IG4:component fillings and bands ed.20001ff,23264-23295,23874-24093,24909-25229 | 82 | 8 |
| 19.2 | Each half alone determines the length increments of its times | 17.1, 18.1 | 17, 18, 19 | IG4:matching merger, plainjordan ed.23967-24080,24909-25229 | 102 | 4 |
| 19.3 | Length increments = two-sided correlated Brownian motion, variance sigma^2, correlation r in (-1,1) **[DMS 1.9]** | 17.1, 18.1, 19.2 | 17, 19 | CL:characteristic function semigroup, Kolmogorov-Chentsov | 63 | 1 |

**§20 Lengths at all times and the two trees** (1 statements; 265 lines of proofs; 9 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 20.1 | Real trees of the merged flow lines completed; their contour is Z^i; rays at ALL times are the frontiers with these lengths **[DMS 1.9]** | 18.1 | 3, 17, 18, 19 | IG4:ordered tree walk ed.22961-23042 | 265 | 5 |

**§21 Coincident landings** (2 statements; 360 lines of proofs; 26 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 21.1 | Uniform bound on number of tree vertices over one plane point | 18.2 | – | IG4:sidedsecant ed.17633-17684,19701-19718; CL:Schoenflies | 114 | 1 |
| 21.2 | eta(s)=eta(t) iff linked by a finite chain of the two scalar relations; at most 6M points per fibre; same inside a half | 18.1, 19.1, 19.2, 20.1, 21.1 | – | IG4:ed.23965-24066,25190-25218; CL:Baire in path space | 246 | 9 |

**§22 Determination of the correlation** (2 statements; 64 lines of proofs; 511 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 22.1 | Two real gaps of SLE_K, K>=8: survival up to separation c has exponent q=8/k-2 (up to alpha<1) | – | – | – | 47 | 0 |
| 22.2 | Correlation r=-cos(pi k/4) on 0<k<4, plus 2.4 (DMS 1.9, 1.10, 1.13). Real proof is the text of section 22 **[DMS 1.9 1.10 1.13]** | 2.4, 17.1, 19.1, 19.3, 20.1 | 17 | IG4:ed.19396-19432,23306-23333,24909-24926; IG1:real flow ed.640-747,11744-11794; CL:area theorem, Koebe | 17 | 0 |

**§23 Reconstruction** (6 statements; 1043 lines of proofs; 189 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 23.1 | Every curve interval image of diameter D contains a disk of radius D^{5/4}/C, C with all moments | 20.1 | 3 | IG4:locality of the graph ed.15474-15505,18680-18687,19177-19223,23065-23142 | 164 | 4 |
| 23.2 | Expected sum of (diam/capacity)^3 over a partition tends to zero | 3.2, 23.1 | 4 | – | 63 | 1 |
| 23.3 | Z determines curve and field up to rotation; each half from its own path (DMS 1.11), with counterexample **[DMS 1.11 1.12]** | 3.3, 19.1, 19.2, 21.2, 23.2 | 4, 5, 17, 22 | CL:Efron-Stein (proved), area theorem | 256 | 1 |
| 23.4 | In Euclidean area time the two closed relations determine the curve up to rotation (part of DMS 1.12) **[DMS 1.12]** | 20.1, 21.2, 23.1 | 3, 17 | – | 226 | 1 |
| 23.5 | LQG chaos on Minkowski content of the chord = constant times quantum length | 3.1, 11.1, 11.6, 12.1 | 3, 11, 18 | CL:Lawler-Rezaei Minkowski content (Thms 1.1, 3.1, Prop 3.3) | 121 | 1 |
| 23.6 | The pair of Minkowski lengths of Holden-Sun is continuous and determines the curve (part of DMS 1.12) **[DMS 1.12]** | 12.1, 18.1, 20.1, 23.4, 23.5 | 3, 4, 17, 18, 20, 23 | IG4:ed.18153ff,18680-19026 | 213 | 0 |

**§24 The disk limit at a simultaneous record** (10 statements; 1158 lines of proofs; 125 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 24.1 | Path back from a simultaneous record under the potential measure: density U, sector kernels | 2.1, 2.2 | 2 | – | 75 | 1 |
| 24.2 | Conditioned on a large endpoint this path converges in TV on interior windows to the cone excursion of 2.6 | 2.6, 24.1 | 2, 24 | – | 77 | 1 |
| 24.3 | Point sampled on one bank: law of the tagged bead, independent of the rest of the chain | 19.1 | 24 | – | 38 | 2 |
| 24.4 | Bead law with a third boundary point: Gaussian strip field with explicit drift and insertion | 3.1 | 3, 4 | – | 85 | 2 |
| 24.5 | Two marks of the quantum disk are independent samples from boundary length | 24.4 | 4 | – | 83 | 4 |
| 24.6 | Tagged bead with large bank converges (area and length measures, totals) to the quantum disk with marked point | 3.1, 24.3, 24.4, 24.5 | 3, 4, 22 | – | 211 | 2 |
| 24.7 | Topological: common cap after a bank record in two stopped domains | – | 5 | IG4:ed.2501-2535; CL:Jordan crosscuts | 100 | 1 |
| 24.8 | Flow-line rays of two different disk fields that agree in a cap agree until exit | 18.2, 24.7 | 3 | IG4:plainjordan, insidegraph, freshpair ed.2411-2666,16961-16987,17633-17684,17870-18124,24765-24906,24963-25229 | 268 | 1 |
| 24.9 | Interval images inside a cap are functions of the field in the cap | 21.2, 23.1, 24.8 | – | IG4:planecontour ed.22950ff,25106-25168 | 101 | 1 |
| 24.10 | Tightness of disk space-filling curves when the two ends merge | 19.1, 23.1, 24.6, 24.9 | 3, 17 | – | 120 | 1 |

**§25 The actual components of the critical chord** (4 statements; 250 lines of proofs; 113 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 25.1 | Critical chord of each bead: SLE_K(K/2-4;K/2-4), complementary components filled in one interval each, independent rooted fillings | 19.1 | 17 | IG4:ordinaryprojection, lowerblock, lowerchord, loweralltargets, subcriticalbubbles, rootedfilling, lowcellpast, mixedstoppedorder, IV 1.16 ed.24092ff,32065-32114,32445-32750,33234-33772,34951-35137,45048-45596 | 63 | 5 |
| 25.2 | These filling intervals are exactly the gaps of the ancestor-free set F | 2.3, 2.4, 21.2, 25.1 | 19, 22 | – | 76 | 3 |
| 25.3 | Which times of F are boundary visits (correction of a remark after DMS 1.13) | 2.3, 2.4, 2.5, 21.2, 25.2 | – | – | 45 | 0 |
| 25.4 | Order in which boundary points of an inserted loop are visited (clockwise or counterclockwise) | 21.2, 25.1 | 4, 22 | IG4:rootedfilling, fusionloop, fusionoldbanks, orientedfusionforce ed.33270-33337,39291-39445,41796-42044 | 66 | 1 |

**§26 Transporting the disk law to the jumps** (2 statements; 349 lines of proofs; 158 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 26.1 | If two timed disk curves have the same finite records on interior windows, a disk automorphism matches them (normal families) | 2.6, 3.1, 21.2, 24.2, 24.3, 24.5, 24.6, 24.10, 25.1, 25.2, 25.4, 26.2 | 4, 17, 19, 22, 23, 26 | CL:Montel, Cauchy estimates | 302 | 4 |
| 26.2 | Given the two boundary processes in local time, the filled disks at the jumps are independent quantum disks with the jump size as perimeter; the visits to their boundary are read from the excursion | – | 17 | IG4:boundary map of a swallowed disk; CL:Billingsley 1.1,1.3,2.1 | 47 | 1 |

**§27 The two forests** (6 statements; 887 lines of proofs; 599 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 27.1 | A spectrally positive stable process gives a proper geodesic looptree with line: heights, distance, zero set **[DMS 1.14]** | – | 27 | CL:Levy strong Markov, compensation formula | 131 | 7 |
| 27.2 | The contour relation of the looptree is the least closed relation containing the root pairs of the jumps **[DMS 1.14]** | 27.1 | – | CL:Levy strong Markov | 64 | 1 |
| 27.3 | The actual cut of the wedge along the chord gives two independent forested lines glued at equal natural times **[DMS 1.15]** | 2.4, 19.1, 21.2, 25.1, 25.2, 26.1, 27.1, 27.2 | 22, 26, 27 | IG4:rootedfilling 33685-33689, fusionloop 39137-39151,39291-39304 | 162 | 5 |
| 27.4 | From the topological attachment with its conformal disks one reads the line, the roots, the order, the clock and the background wedge (Borel) **[DMS 1.14]** | 27.1 | 27 | CL:hyperspace of compact sets, Hilbert cube | 243 | 1 |
| 27.5 | The two orientations of the forested line have the same law (rearrangement of the stable path) **[DMS 1.14]** | 27.1 | 27 | CL:Levy strong Markov | 118 | 0 |
| 27.6 | DMS 1.15: the critical chord cuts the wedge of weight 2-k/2 into two independent forested lines that determine it **[DMS 1.15]** | 19.1, 19.2, 21.2, 23.3, 25.1, 26.1, 27.3 | 17, 19, 22, 26 | IG4:widefill ed.13679ff (only the remark on the range) | 169 | 3 |

**§28 Counterflows on wedges and cones** (2 statements; 246 lines of proofs; 111 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 28.1 | DMS 1.16 corrected: a counterflow line SLE_K(rho1;rho2) cuts a wedge into three independent wedges; for K<8 the forested sides determine it **[DMS 1.16]** | 15.4, 26.1, 27.3, 27.4, 27.6 | 5, 13 | IG4:IG I 1.4 (outer boundaries of a counterflow line) ed.11563-11616, component word 11572-11597, table 13123-13167,13872-13970, IG II 1.1, IG III 1.2 ed.13097-13121, widefill 13679ff | 144 | 3 |
| 28.2 | DMS 1.17: whole-plane SLE_K(rho) on a cone gives two independent forested lines and an independent wedge W-w; they determine everything **[DMS 1.17]** | 15.4, 16.2, 27.6 | 4 | IG4:IV 1.11, 1.15, 1.20 (reversal), oneauxlow, allconerange ed.14576ff,19008ff,19359ff,20001ff,28165-28242,33061-33099,36752-36778,47250-47261,50788-50815,52493ff | 102 | 0 |

**§29 Swept arcs and the natural clock** (2 statements; 167 lines of proofs; 164 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 29.1 | Which times the ordinary chord sweeps the boundary of a cut-off disk, and when it is cut off **[DMS 1.18]** | 27.1, 27.3, 28.1 | 27, 28 | IG4:contact order ed.11598-11616, 2670-2677 | 103 | 5 |
| 29.2 | Quantum natural time equals the limit of rescaled counts of cut-off disks by area or perimeter **[DMS 1.18]** | 2.1, 2.2, 2.4, 26.1, 29.1 | 4, 27 | CL:Poisson strong law | 64 | 2 |

**§30 The field at a natural time** (1 statements; 123 lines of proofs; 184 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 30.1 | Palm formula: at a typical natural time the field near the tip is a free field with the log insertion of the wedge 3k/2-2 **[DMS 1.18]** | 14.4 | 29, 30 | QZ:Sheffield Thm 1.2 (reverse SLE/GFF coupling); CL:Beffara Prop.4 one-point bound; Kahane comparison | 123 | 1 |

**§31 Stationarity of the actual cut** (1 statements; 159 lines of proofs; 10 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 31.1 | DMS 1.18 upper surface: unzipping by quantum natural time u preserves the law **[DMS 1.18]** | 11.1, 29.2, 30.1 | 3, 4, 5, 29 | IG4:Loewner map/driver facts ed.345-444 | 159 | 2 |

**§32 The complete descending excursions** (1 statements; 179 lines of proofs; 12 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 32.1 | Excursions of a spectrally negative stable process above its infimum: Poisson, explicit jump law, reversed path law **[DMS 1.18,1.19]** | 2.1, 2.2, 2.4, 27.1 | 27 | CL:Levy excursion theory (proved there), duality | 179 | 4 |

**§33 The order of the disks on a side** (2 statements; 243 lines of proofs; 81 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 33.1 | A forest segment read backwards has the law of a forward segment with the other placement **[DMS 1.18]** | 27.3, 27.6, 29.1, 29.2 | 4, 27 | IG4:IG III 1.2 (reversal of the critical chord) | 123 | 2 |
| 33.2 | Disks in order of disconnection form the marked jumps of a spectrally negative stable process on each side; they determine the surface **[DMS 1.18,1.19]** | 2.1, 24.5, 28.1, 29.1, 32.1, 33.1 | 4, 27, 28 | – | 120 | 4 |

**§34 Actual signed bank lengths** (2 statements; 212 lines of proofs; 46 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 34.1 | After the actual cut the two processes are just shifted, and exposed arcs have the stated length **[DMS 1.19]** | 29.1, 31.1, 32.1, 33.2 | 29 | IG4:continuous lifting ed.345-377 | 65 | 2 |
| 34.2 | The net change of boundary length when unzipping to u is Y_u, simultaneously for all u **[DMS 1.19]** | 3.1, 29.1, 33.2, 34.1 | – | – | 147 | 1 |

**§35 The two-sided zipper** (2 statements; 343 lines of proofs; 39 lines of argument outside statements)

| No. | What it says | Needs (statements) | Needs (text of §) | From outside | Proof lines | Used by |
|---|---|---|---|---|---:|---:|
| 35.1 | The doubly forested side described by one two-sided stable process **[DMS 1.18]** | 27.1, 32.1, 33.1, 33.2 | 19, 27, 34 | – | 166 | 1 |
| 35.2 | DMS 1.18 full picture and Corollary 1.19: stationarity under shifts, stable boundary length processes **[DMS 1.18,1.19]** | 24.5, 27.3, 28.1, 31.1, 32.1, 33.2, 34.1, 34.2, 35.1 | 27, 29 | – | 177 | 0 |

## 3. Imaginary geometry

Made by group A: `docs/history/LIBRARY-IG.md` and `docs/history/LIBRARY-IG.tsv`.
