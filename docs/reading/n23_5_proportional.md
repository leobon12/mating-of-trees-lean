# 23.5, step e (`n23_5_proportional`): a proof on paper, with a cut into lemmas

> This page is the plan from before the proof. The statement and all inputs which it calls open are proved now (`MoT/Num/N23_5e_*.lean`).

The statement is in MoT/Num/N23_5_proportional.lean. Two readers found it true as typed; no extra hypothesis is needed. Nothing of the
proof is written in Lean. The page was written from the text (paper/proof.tex l.10834-10961) without the definitions of this
repository at hand; a row "NOT CHECKED" means this. File names N23_Root and N23_Zip refer to MoT/Num; lines are approximate.

What is known by now about the gaps G1 to G10 of section 5:

- G2: `n23_5_lenC` is the coupling; its proof is written by us and waits for its compile. Use the statement. `cutLaw g 2 2` is by
  definition `thickField g 4` times `adjLaw (g^2) 0 0` (MoT/Sk11Def.lean), so the coupling feeds `n23_zip` directly.
- G3, the chart rule for the chaos over the content: the engine of the area does it. `chaosDens g` is `areaDens (g/2)`, and
  MoT/S03A4E.lean (`sch_cmp`, `locData_area`, `locTest_chg`, `area_main`) with MoT/S03A4A.lean (`Chart`, `limit_chart`, `bands_chart`)
  works for a general base measure, with exponent `Q g * g/2 = 1 + g^2/4 = dim g + g^2/8`. The obstacle: `Chart` has one base measure
  for both sides, the content has two. One of us is writing this lemma (`chaos_chart`, used in 23.6 as well); we send its statement
  as soon as it is typed. It can be taken as a hypothesis until then.
- G7: `pos_chaos` (base of finite p-energy, p > g^2/4; a continuous test function, nonnegative, with compact support in the half-plane
  and with positive integral against the base: the chaos integrates it to a positive number) is written by us and waits for its compile.
- G8: `measurable_content_image` is proved (N23_image). G9: a common length is unique, `wallLen_eq` in MoT/SfcLength.lean.
- Adding a function which is continuous on the half-plane changes `chaosDens` by a factor locally, so step S4 can be one
  deterministic local lemma; no continuation of the function to the plane is needed.
- Open: G1, G4 (`bankLen` against the common length, and how the length moves with the cut), G5 (a constant added to the wedge of
  weight four), G6 (the length of the chord is finite at the start and infinite in total), G10.

## 1. The statement as typed (N23_Root.lean:81–89)

| Item | Lean | Note |
|---|---|---|
| hypotheses | `hγ`, `g` with law `planeGFF`, `A` with law `adjLaw (γ^2) 0 0`, `IndepFun g A P`, `hm : IsChordContent γ m`, `hchart : type_of% @content_change_of_chart` | these are the free field on the plane and an independent chord; there is no wedge |
| conclusion | a.s. for every `M` with `IsVagueLimitOn H (chaosSeq γ (g x) ((m (A x)).map (point (A x)))) M` and every `ν` with `Sfc.IsCommonLength γ (g x) (A x) ν`, there is `C : ℝ≥0∞` with `C ≠ 0`, `C ≠ ∞`, `M = C • (ν.restrict (Ioo 0 1)).map (point (A x))` | `C` may depend on `x` (it is made deterministic in step f, `n23_5_constant`, :93) |
| compared with the text l.10834–10840 | the text says "on compact interior parts"; Lean asks for equality of whole measures on ℂ | this is harmless: `M Hᶜ = 0` (Measures.lean:49), and both sides live on `point '' (0,1)` (step S10). Near the ends of the chord both sides may be infinite, and Lean does not exclude that |
| possible point of falsity | the statement holds for *every* `ν` with `IsCommonLength` | so it needs the common length to be unique (G9). Definition NOT CHECKED |

## 2. Given lemmas (statements opened, with hypotheses)

| Name | File:line | What it gives | Limits for this use |
|---|---|---|---|
| `n23_5_energy` | N23_Root.lean:35 | a.e. chord: `(m A).map point` has finite `p`-energy on compacts of H for `0<p<dim γ` | — |
| `n23_5_chaos` | N23_Root.lean:41 | plane GFF + independent chord, measurable base `ρ` with energy `p>γ²/4`: a.s. there is `M`, and for every continuous `φ` on ℂ the chaos of `g+φ` converges vaguely on H to `e^{γφ/2}M` | only for a `PlaneField` with law `planeGFF`; `φ` must be `Continuous` on all of ℂ; says nothing about `M ≠ 0`; needs `Measurable ρ` |
| `n23_5_length_weyl` | N23_Root.lean:51 | a.s., for every common length `ν` of `g` and every continuous `φ`: `ν·e^{γφ(point t)/2}` is a common length of `g+φ` | plane field only |
| `n23_5_length` | N23_Root.lean:60 | a.s. some common length exists | does not give uniqueness, finiteness at the start, or infinite total length |
| `n23_ratio` | N23_Root.lean:69 | measurable `ρ`; `ρ x (Ioc 0 b) ≠ ∞` a.s. for all `b`; law of `ρ(Ioc a b)/(b−a)` equals law of `ρ(Ioc 0 1)` for all `0≤a<b` ⇒ a.s. `ρ|Ioi 0 = C·Leb`, `C : ℝ≥0∞` | the case `a = 0` is needed as well, and finiteness at 0 is a hypothesis |
| `content_change_of_chart` | N23_Chord.lean:66 | deterministic: simple arc `c` on `[a,b]`, diffuse finite `m` with contents, `f` holomorphic and injective on an open `U ⊇ c[a,b]` ⇒ contents of `f∘c` are `∫|f'|^d dm` | needs `d ∈ (1,2)`: `dim γ = 1+γ²/8 ∈ (1, 3/2)` (N23_ContDef.lean:19) ✓; it is about the base measure only, not the chaos |
| `n23_zip` | N23_Zip.lean:31 | for each `s>0` there is `T` with a.s. `AtLength γ s x (T x)`, and `deco γ (cutAt γ x (T x))` has the law of `deco γ x` under `cutLaw γ 2 2` | law of the surface with its curve *modulo dilations*. The lengths in `AtLength` (:24) are `bankLen` of the pieces, not `IsCommonLength` (G4). `cutLaw γ 2 2` = weight-4 wedge ⊗ independent chord is stated only in the docstring (:6–7); definition NOT CHECKED |

Other names used: `isVagueLimitOn_unique` (QuantumZipper/Proofs/LQG/VagueUniqueOn.lean:19); `content_measure_unique`
(N23_Root.lean:174, proved); `measurable_content_image` (N23_Root.lean:219, open `sorry`, not on the given list);
`n23_5_lenC` (N23_5_lenC.lean:16, open, not given); `HalfLength` (N23_5_lengthDef.lean:43); `OpenChord` (N23_5_lengthDef.lean:22).
Mathlib: `indepFun_iff_map_prod_eq_prod_map_map` (Probability/Independence/Basic.lean:703),
`ae_of_ae_map` (MeasureTheory/Measure/Map.lean:253), `ae_ae_of_ae_prod` (MeasureTheory/Measure/Prod.lean:433),
`Measure.measurable_of_measurable_coe` (MeasureTheory/Measure/GiryMonad.lean:55),
`MeasurableSet.image_of_continuousOn_injOn` (MeasureTheory/Constructions/Polish/Basic.lean:822),
`ext_of_Ioc` (MeasureTheory/Constructions/BorelSpace/Order.lean:514), `ContinuousMap.exists_restrict_eq`
(Topology/TietzeExtension.lean:68). All of these were checked with Grep at that line.

## 3. Proof in numbered steps

Notation: λ := e^{γc/2}; ρ_x is the chaos written in length coordinates (S5); a "law" is taken under `cutLaw γ 2 2` unless P is named.

| # | Step | Status |
|---|---|---|
| S0 | **Reduction to the joint law.** Let Q(h,a) be the property in the conclusion, for a field `h` and a curve `a`. It depends only on `(g x, A x)`. By `hg, hA, hi` and `indepFun_iff_map_prod_eq_prod_map_map`: `P.map (g,A) = planeGFF.prod (adjLaw γ² 0 0)`. By `ae_of_ae_map` (needs only `AEMeasurable`, from `HasLawOn`, IGBlueprint/Laws.lean:19) it is enough to prove `∀ᵐ y ∂ planeGFF.prod adjLaw, Q y`. Q need not be a measurable set; `ae_of_ae_map` does not require that. | PROVED here |
| S1 | **M is unique.** Two vague limits on H are equal (`isVagueLimitOn_unique`, applied with `isOpen_H` as at VagueUniqueOn.lean:66). So "∀ M" amounts to "the M". | QUOTED (VagueUniqueOn.lean:19) |
| S2 | **Plane chaos.** Base `ρ(a)=(m a).map (point a)`. Measurability: `measurable_content_image` (open; G8). Energy `p=1`: copy N23_Root.lean:240–245 (from `n23_5_energy`; `γ²/4<1<dim γ`). Then `n23_5_chaos` gives a.s. M_g and the factor `e^{γφ/2}` for every continuous `φ`. With `φ=0` (`regular_zero`, :210) M_g is the M of the statement, by S1. | QUOTED, except measurability (G8) |
| S3 | **Coupled space (point d).** Ω' = (PlaneField × Curve) × Z with law (planeGFF ⊗ adjLaw) ⊗ ρ_Z, where `W(g,z)` is the wedge field of `n23_5_lenC`: `W` has law `thickField γ 4`, and a.s. `restrictField hWin g = W + regular hWin φ` with `φ` continuous on H. Since `A` is independent of `(g,z)`, `(W,A)` has law thickField ⊗ adjLaw. That this is `cutLaw γ 2 2` is NOT CHECKED. If Q holds a.s. on Ω', then `ae_ae_of_ae_prod` gives, for a.e. y and a.e. z, Q y. Since Q y does not depend on z and ρ_Z(univ)=1, Q y holds for a.e. y; with S0 this closes the proof. The coupling is exact on all of H, so **no absolute continuity of laws is needed**. The text's route (l.10950–10960: local couplings on disks, countable exhaustion) would need it; `lenC` replaces that route. | `lenC` is a GAP (G2); the rest is PROVED here |
| S4 | **Chaos and length of the wedge.** M_W := e^{−γφ/2}·M_g on H, and ν_W := e^{−γφ(point t)/2}·ν_g. The difference `φ` from `lenC` is only `ContinuousOn H`, but `n23_5_chaos` and `n23_5_length_weyl` need `Continuous` on ℂ. So on each compact K ⊂ H take `ψ_K = χ_K φ` (χ_K a bump in H, equal to 1 near K) and use locality: `chaosDens` is 0 unless `closedBall z e^{−s} ⊆ H` (N23_5.lean:23), so on a neighbourhood of K and for large `j` the approximations see only the field near K. That the support of `atScale bulkBump z s` lies in that ball is NOT CHECKED. For the law arguments (S6, S7), M_W and ν_W must be **Borel functions of (W,A) alone**, F_M(W,A) and F_ν(W,A). `chaosSeq` takes a `PlaneField` (N23_5.lean:29), not an `HField`, so F_M has to be defined. For F_ν, `HalfLength` (N23_5_lengthDef.lean:43) is the natural candidate, but `n23_5_lenD` (N23_5_lenD.lean:16–18) gives only that *some* common length of `g` exists, not that it equals e^{γφ/2}·(wedge length). | GAP (G1) |
| S5 | **Length coordinates.** L(t) := ν_W(Ioc 0 t). This needs: L finite for t<1 (finite at the start), continuous (ν_W diffuse), strictly increasing (ν_W charges intervals), and L(1−)=∞ (infinite length of the weight-4 wedge along the chord; the text gives the matching fact for weight 2, l.10870–10871 and l.10876–10877). Then L is a homeomorphism (0,1) → (0,∞). M_W lives on `point '' (0,1)`, because tests supported in H away from the trace give 0. Set M_t := M_W pulled back to times; `point` is injective on (0,1) for a simple chord, so images are Borel by `MeasurableSet.image_of_continuousOn_injOn`. Set ρ_x := (M_t).map L. | GAP for the properties of ν_W (G6) and for the chord being simple and inside H (G10); the construction is PROVED here |
| S6 | **Stationarity (point a).** Fix s>0, T from `n23_zip`, x' = cutAt x (T x). Claim: ρ_{x'}(B) = ρ_x(B+s) for Borel B ⊆ (0,∞). (i) Content: the cut chord is g_T(chord after T), where g_T is holomorphic and injective on H∖chord[0,T]. Interior arcs lie in that open set, so `hchart` with f = g_T gives the contents of the cut chord as ∫|g_T'|^d dm, and `content_measure_unique` identifies its content measure. Here `m` is the Borel choice, which is a content measure only a.e. under `adjLaw`. The cut chord's law as a `Curve` is not `adjLaw` (only modulo dilations), so one must use *the* content measure, not `m(A')`. (ii) Chaos: the field of x' is the pulled-back field with the Q-log rule, and aQ = d + b/2 (text l.10811) turns |g_T'|^d·m into the chart rule f_*M_{f^*h} = M_h (l.10812–10815). (iii) Length: by `AtLength` the cut point has length s from both sides, and the length of x' is the image of the remaining length. (iv) ρ is unchanged by dilations, which are case (ii) with f(z)=rz, so ρ_x(Ioc a b) is a function of `deco γ x`. Then law ρ_x(Ioc s, s+ℓ) = law of that function at `deco x'` = law at `deco x` = law ρ_x(Ioc 0 ℓ). | Law step: QUOTED (`n23_zip`). (i): PROVED here from `hchart` and `content_measure_unique`, except that `arc A s t = point A '' Icc s t` off ∞ is NOT CHECKED. (ii) is GAP G3; (iii) and (iv) are GAP G4 |
| S7 | **Adding a constant (point b).** For h ↦ h+c the chaos density gains the factor e^{γc/2} (chaosDens has `exp(γ/2·h(test))`, N23_5.lean:24; the test having mass 1 is NOT CHECKED). For the plane field this is `n23_5_chaos` with φ≡c. The length gains the same factor e^{γc/2} (`n23_5_length_weyl` with φ≡c, :54–56). Both exponents are γ/2; the area measure, which would get e^{γc}, does not enter. So M ↦ λM, ν ↦ λν, L ↦ λL and **ρ_{h+c}(B) = λ·ρ_h(B/λ)**, which gives ρ_{h+c}(Ioc a b)/(b−a) = ρ_h(Ioc a/λ, b/λ)/((b−a)/λ). **The constant depends on the interval**: for (0,ℓ] take λ = 1/ℓ, i.e. c = −(2/γ)·log ℓ. Then ρ_{h+c}(Ioc 0 1) = ρ_h(Ioc 0 ℓ)/ℓ. Next, (W+c, A) has the law of (W,A) modulo dilations: the wedge law is invariant under adding a constant up to a dilation, and the chord law is invariant under dilations (text l.10923–10926). With S6(iv) this gives law ρ(Ioc 0 ℓ)/ℓ = law ρ(Ioc 0 1). For a general (a,b], first use S6 with s=a (when a>0) to get to (0,b−a], then this step with ℓ=b−a. This is `hlaw` of `n23_ratio`, including a=0. | computation PROVED here; for the wedge the factor needs G1; invariance of the law is GAP G5 |
| S8 | **Finite at the start (point c).** `hfin` asks ρ_x(Ioc 0 b) < ∞ for all b at once. By S6, ρ_x(Ioc 0 b) has the law of ρ_x(Ioc 1, 1+b) = M_W(point '' [L⁻¹(1), L⁻¹(1+b)]). That set is the image of a compact time interval inside (0,1), so a compact subset of H (G10), where M_W < ∞ (second clause of `IsVagueLimitOn`, Measures.lean:49). Hence it is finite a.s. Take b ∈ ℕ and use monotonicity. So **no moment estimate near the log singularity of the wedge at 0 is needed**: the singularity sits at 0 ∉ H, and stationarity moves the start into the interior. For the plane field nothing is claimed near the ends. | PROVED here, given S6 and G6, G10 |
| S9 | **Ratio.** Apply `n23_ratio` with μ = law of (W,A) and ρ as in S5; this needs ρ measurable (G8). Result: a.s. ρ_x|Ioi 0 = C·Leb. | QUOTED (N23_Root.lean:69) |
| S10 | **Back to times and to ℂ.** L carries ν_W|(0,1) to Leb on (0,∞) (diffuse, L(0+)=0, L(1−)=∞), so M_t = C·ν_W on (0,1) (`ext_of_Ioc` on the images, locally finite). Pushing by `point`: M_W = C·(ν_W|(0,1)).map point. | PROVED here, given G6 |
| S11 | **0 < C < ∞ (point e).** C = ρ_x(Ioc 0 1), which is < ∞ a.s. by S8, so C ≠ ∞. For C ≠ 0, M_W must charge some interior arc a.s. Neither `n23_5_chaos` nor the other given lemmas say M ≠ 0. The text asserts full support of the chaos on the chord (l.10801–10804, "positivity of its mean on each open subarc and the Gaussian tail argument") and uses it without comment at l.10933–10934. If M_W ≡ 0 had positive probability, the conclusion would fail; nothing given excludes it. | C≠∞ PROVED here; C≠0 GAP (G7) |
| S12 | **Back to the plane field.** On H, M_g = e^{γφ/2}M_W = C·e^{γφ/2}(ν_W|(0,1)).map point = C·(ν_g|(0,1)).map point, since the two densities agree (both have exponent γ/2; text l.10955–10956). By S1 this holds for the M of the statement. It holds for every ν of the statement only if the common length is unique (G9). Then S3 and S0 finish. | PROVED here, given G1 and G9 |

## 4. Cut into lemmas (sizes are guesses)

| Lemma | Content | Lines (guess) | Library facts needed |
|---|---|---|---|
| P1 `law_transfer` | S0 + the end of S3 | 100–150 | `indepFun_iff_map_prod_eq_prod_map_map`, `ae_of_ae_map`, `ae_ae_of_ae_prod`, `Measure.prod` of probability measures |
| P2 `chaos_local` | chaosSeq on K depends only on the field near K; definition of F_M on `HField × Curve`; extension of φ by a cutoff (S4) | 150–250 | support of `atScale bulkBump` (NOT CHECKED), `ContinuousMap.exists_restrict_eq` or a smooth cutoff, `isVagueLimitOn_unique` |
| P3 `wedge_plane` | S3–S4 and S12: M_g = e^{γφ/2}F_M(W,A), ν_g = e^{γφ/2}F_ν(W,A) a.s. on Ω' | 200–300 | `n23_5_lenC` (open), `n23_5_chaos`, `n23_5_length_weyl`, `withDensity` algebra |
| P4 `measurable_limits` | x ↦ M, x ↦ ν, x ↦ ρ Borel (G8) | 150–250 | `measurable_content_image` (open), `Measure.measurable_of_measurable_coe`, limits of measurable functions |
| P5 `length_coord` | S5, S10: L is a homeomorphism; ρ; return to times and to ℂ | 200–300 | `MeasurableSet.image_of_continuousOn_injOn`, `ext_of_Ioc`, `tendsto_measure_Iic_atTop` (Measure/Interval.lean:57); G6, G10 |
| P6a `cut_content` | S6(i) | 150–250 | `content_change_of_chart` (hchart), `content_measure_unique`, holomorphy and injectivity of g_T (NOT CHECKED where in the library) |
| P6b `chaos_chart_rule` | S6(ii) and (iv), G3 | more than 300, guess 600–1200; split | the area version `ae_isVagueLimitOn_coordChange_free` (QuantumZipper/Proofs/LQG/CoordChangeAreaFree.lean:142) as a model; it is stated for `FieldSample`, not for our types |
| P6c `cut_length` | S6(iii), G4 | 200–300 | definitions of `bankLen`, `cutAt`, `deco` (NOT CHECKED) |
| P7 `stationary_law` | S6, the law step | 100–150 | `n23_zip`, `Measure.map_map` |
| P8 `const_dilation` | S7 | 150–250 | G5; `n23_5_chaos`/`n23_5_length_weyl` with φ≡c, or the chaosDens formula |
| P9 `finite_start` | S8 | 100 | `IsVagueLimitOn` clause 2, P7 |
| P10 `chaos_pos` | G7 | more than 300 (guess) | second moment from p-energy, Gaussian tail; none found |
| P11 assembly | S9, S11, S12 | 100–200 | `n23_ratio`, P1–P10 |

## 5. Gaps (named)

| Gap | What is missing | Where it is needed | Evidence |
|---|---|---|---|
| G1 | the chaos and the common length of a field on H as Borel functions of (W,A), and their relation to the plane objects | S4, S7, S12 | `chaosSeq` takes a `PlaneField` (N23_5.lean:29); `n23_5_lenD` gives existence only (N23_5_lenD.lean:16–18) |
| G2 | the coupling of the plane field and the wedge field on H | S3 | `n23_5_lenC` (N23_5_lenC.lean:16) is an open `sorry` and not on the given list; its φ is only `ContinuousOn H` |
| G3 | chart rule for the chaos over the content under conformal maps (text l.10811–10815, used at l.10920–10922) | S6(ii),(iv) | not among the given lemmas; `content_change_of_chart` covers the base measure only |
| G4 | `bankLen` in `AtLength` (N23_Zip.lean:26) equals the common length; the length moves with the cut; ρ is a function of `deco` | S6(iii),(iv) | definitions NOT CHECKED |
| G5 | the weight-4 wedge plus a constant has the same law up to dilation; the chord law is dilation invariant (text l.10923–10926) | S7 | nothing found: a search of the library for `thickField` found nothing |
| G6 | ν_W is finite on (0,t], diffuse, charges intervals, and has ν_W(0,1)=∞ | S5, S8, S10 | `IsCommonLength`/`HalfLength` give none of these explicitly (HalfLength read at N23_5_lengthDef.lean:43; IsCommonLength not read) |
| G7 | the chaos is positive on interior arcs a.s. (text l.10801–10804) | S11, C ≠ 0 | `n23_5_chaos` (N23_Root.lean:41–47) is silent on it |
| G8 | measurability of x ↦ M, ν, ρ, and of the content image | S2, S6, S9 | `measurable_content_image` (N23_Root.lean:219) is open and not given |
| G9 | uniqueness of a common length | S12 (the statement says "∀ ν") | `IsCommonLength` definition NOT CHECKED |
| G10 | a.e. chord is simple and inside H away from its ends (`OpenChord`, N23_5_lengthDef.lean:22) | S5, S6, S8 | no lemma found in the files read |

Text rows (no repair). l.10933–10934: "0<C<∞ almost surely" is asserted without a reason for C>0; positivity of M is
needed (G7). l.10923–10926: the constant addition is used, but the choice of the constant per interval and the use of
the shift for intervals not starting at 0 are not written out (done in S7). l.10927: the text restricts to intervals
inside (0,∞), while `n23_ratio` also needs a=0 and finiteness at 0; S8 closes this from the stationarity.
